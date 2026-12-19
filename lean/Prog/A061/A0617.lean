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
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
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
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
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
import Seq.Opaque.C011
import Seq.Opaque.C012
import Seq.Opaque.C013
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
# A061700: Generalized Bell numbers.

The programs for A061700, there is no canonical definition to state claims against.
-/

/-! ## A061700.P12333313191677365142

`A118764(floor(n/3)^(2*n))`
-/

namespace A061700.P12333313191677365142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118764 (⌊(n : ℚ) / 3⌋ ^ (2 * n)).toNat

end

end A061700.P12333313191677365142

/-! ## A061700.P12915358943201910966

`A063656(A247309(n)^11)`
-/

namespace A061700.P12915358943201910966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063656 (A247309 n ^ 11).toNat

end

end A061700.P12915358943201910966

/-!
# A061702: Triangle T(n,k) defined by Sum_{n >= 0,m >= 0} T(n,m)*x^m*y^n = 1 + y*(1 + 3*x - 4*x^2*y - 3*x^2*y^2 - 3*x^3*y^2 + 4*x^4*y^3)/((1 - y - 2*x*y - x*y^2 + x^3*y^3)*(1 - x*y)).

The programs for A061702, there is no canonical definition to state claims against.
-/

/-! ## A061702.P6431481398466939833

`A112351(n)-A269243(A112362(n+2))`
-/

namespace A061702.P6431481398466939833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112351 n - A269243 (A112362 (n + 2)).toNat

end

end A061702.P6431481398466939833

/-! ## A061702.P3462460341439451396

`A072649(A002260(n+1)^A035607(n))`
-/

namespace A061702.P3462460341439451396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072649 (SequenceMachineLib.roundAway ((A002260 (n + 1) : ℚ) ^ (A035607 n : ℤ))).toNat

end

end A061702.P3462460341439451396

/-!
# A061703: G.f.: 2*x*(2-2*x-3*x^2+2*x^3)/((1-3*x-x^2+x^3)*(1-x)).

The programs for A061703, there is no canonical definition to state claims against.
-/

/-! ## A061703.P18076078566767846412

`or(1, sqrt(A287168(n)))-1`
-/

namespace A061703.P18076078566767846412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (SequenceMachineLib.roundAway (Real.sqrt (A287168 n : ℝ))) - 1

end

end A061703.P18076078566767846412

/-! ## A061703.P15920635444220017665

`sqrt(A002828(n²)*A287168(n))`
-/

namespace A061703.P15920635444220017665
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A002828 (n ^ 2) * A287168 n : ℝ)

end

end A061703.P15920635444220017665

/-! ## A061703.P3423775154576886422

`sqrt(A011619(n²)*A287168(n))`
-/

namespace A061703.P3423775154576886422
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A011619 (n ^ 2) * A287168 n : ℝ)

end

end A061703.P3423775154576886422

/-! ## A061703.P809582803977841192

`sqrt(A287168(n)-A100225(2*n+1))`
-/

namespace A061703.P809582803977841192
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A287168 n - A100225 (2 * n + 1) : ℝ)

end

end A061703.P809582803977841192

/-! ## A061703.P1663757193200259382

`sqrt(A287168(n)%A075511(n))`
-/

namespace A061703.P1663757193200259382
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Int.tmod (A287168 n) (A075511 n) : ℝ)

end

end A061703.P1663757193200259382

/-!
# A061704: Number of cubes dividing n.

The programs for A061704, the canonical program `A061704.P8500927550358472593` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061704 has offset 1).

The definition of A061704 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A053150, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A061704.P8500927550358472593

`A000005(A053150(n+1))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A061704

/-- `A000005(A053150(n+1))` -/
def P8500927550358472593.Spec : Prop :=
  ∀ n, P8500927550358472593.a n = A061704 (n + 1)

theorem P8500927550358472593.correct : P8500927550358472593.Spec := by
  intro n
  simp only [A061704, Nat.add_sub_cancel]

end A061704

/-! ## A061704.P18400877138941871884

`∑{#}[n, 1-ceil((n+1)/(#+1)^3)+floor((n+1)/(#+1)^3)]`
-/

namespace A061704.P18400877138941871884
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (1 - ⌈(n + 1 : ℚ) / ((k + 1) ^ 3 : ℚ)⌉ + ⌊(n + 1 : ℚ) / ((k + 1) ^ 3 : ℚ)⌋)

end

end A061704.P18400877138941871884

namespace A061704

/-- `∑{#}[n, 1-ceil((n+1)/(#+1)^3)+floor((n+1)/(#+1)^3)]` -/
def P18400877138941871884.Spec : Prop :=
  ∀ n, P18400877138941871884.a n = A061704 (n + 1)

end A061704

/-! ## A061704.P10431725212275756665

`∏{e}[1+n, floor(#/3)+1]`
-/

namespace A061704.P10431725212275756665
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (⌊(Nat.factorization (f1 n) p : ℚ) / 3⌋ + 1)

end

end A061704.P10431725212275756665

namespace A061704

/-- `∏{e}[1+n, floor(#/3)+1]` -/
def P10431725212275756665.Spec : Prop :=
  ∀ n, P10431725212275756665.a n = A061704 (n + 1)

end A061704

/-! ## A061704.P7141695670036647954

`Δ[A013937(n)]`
-/

namespace A061704.P7141695670036647954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013937 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A061704.P7141695670036647954

namespace A061704

/-- `Δ[A013937(n)]` -/
def P7141695670036647954.Spec : Prop :=
  ∀ n, P7141695670036647954.a n = A061704 (n + 1)

end A061704

/-! ## A061704.P18035168518324019716

`∑{d}[n+1, A010057(#)]`
-/

namespace A061704.P18035168518324019716
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A010057 d

end

end A061704.P18035168518324019716

namespace A061704

/-- `∑{d}[n+1, A010057(#)]` -/
def P18035168518324019716.Spec : Prop :=
  ∀ n, P18035168518324019716.a n = A061704 (n + 1)

end A061704

/-! ## A061704.P17854939418522478587

`A046951(A000189(n+1))`
-/

namespace A061704.P17854939418522478587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046951 (A000189 (n + 1)).toNat

end

end A061704.P17854939418522478587

namespace A061704

/-- `A046951(A000189(n+1))` -/
def P17854939418522478587.Spec : Prop :=
  ∀ n, P17854939418522478587.a n = A061704 (n + 1)

end A061704

/-! ## A061704.P10201617353690267797

`A365488(A008834(n+1))`
-/

namespace A061704.P10201617353690267797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365488 (A008834 (n + 1)).toNat

end

end A061704.P10201617353690267797

namespace A061704

/-- `A365488(A008834(n+1))` -/
def P10201617353690267797.Spec : Prop :=
  ∀ n, P10201617353690267797.a n = A061704 (n + 1)

end A061704

/-! ## A061704.P16952397943459772759

`A013937(n+1)-A013937(n)`
-/

namespace A061704.P16952397943459772759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013937 (n + 1) - A013937 n

end

end A061704.P16952397943459772759

namespace A061704

/-- `A013937(n+1)-A013937(n)` -/
def P16952397943459772759.Spec : Prop :=
  ∀ n, P16952397943459772759.a n = A061704 (n + 1)

end A061704

/-! ## A061704.P14025073661004575568

`A000005(n+1)-A291208(n+1)`
-/

namespace A061704.P14025073661004575568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) - A291208 (n + 1)

end

end A061704.P14025073661004575568

namespace A061704

/-- `A000005(n+1)-A291208(n+1)` -/
def P14025073661004575568.Spec : Prop :=
  ∀ n, P14025073661004575568.a n = A061704 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14025073661004575568.correct : P14025073661004575568.Spec := by
  intro n
  simp only [A061704, Nat.add_sub_cancel, A061704.P14025073661004575568.a, A061704.P8500927550358472593.a, A000005, A000005.P16091521709108585461.a, A053150, A053150.P12506958821739849534.a, A291208, A291208.P1497823083848093531.a, A000188, A000188.P18128357374562736993.f1, A000188.P18128357374562736993.a, A000189, A000189.P4125001561914309349.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A050985, A050985.P12411912326700818488.f1, A050985.P12411912326700818488.a, A051731, A051731.P11318043630102858095.a, A053149, A053149.P4125189005957149122.a, A073185, A073185.P13146702220439815820.a, A210826, A210826.P14118798819261351682.f1, A210826.P14118798819261351682.a, A000007, A000007.P6599383543502402472.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A007948, A007948.P9205423498154585874.a, A048158, A048158.P1757030368331788429.a, A048798, A048798.P11871248388947828360.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A061704

/-! ## A061704.P7741910550061594877

`∑{d}[n+1, A078429(#)*A130054((n+1)/#)]`
-/

namespace A061704.P7741910550061594877
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A078429 d * A130054 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A061704.P7741910550061594877

namespace A061704

/-- `∑{d}[n+1, A078429(#)*A130054((n+1)/#)]` -/
def P7741910550061594877.Spec : Prop :=
  ∀ n, P7741910550061594877.a n = A061704 (n + 1)

end A061704

/-! ## A061704.P3412827637899298903

`∑{d}[n+1, A000005(#)*A210826((n+1)/#)]`
-/

namespace A061704.P3412827637899298903
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000005 d * A210826 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A061704.P3412827637899298903

namespace A061704

/-- `∑{d}[n+1, A000005(#)*A210826((n+1)/#)]` -/
def P3412827637899298903.Spec : Prop :=
  ∀ n, P3412827637899298903.a n = A061704 (n + 1)

end A061704

/-! ## A061704.P7478411543241205224

`∑{d}[n+1, A010052(#)*A307421((n+1)/#)]`
-/

namespace A061704.P7478411543241205224
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A010052 d * A307421 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A061704.P7478411543241205224

namespace A061704

/-- `∑{d}[n+1, A010052(#)*A307421((n+1)/#)]` -/
def P7478411543241205224.Spec : Prop :=
  ∀ n, P7478411543241205224.a n = A061704 (n + 1)

end A061704

/-! ## A061704.P14350547825629150782

`∑{d}[n+1, A034444(#)*A307420((n+1)/#)]`
-/

namespace A061704.P14350547825629150782
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A034444 d * A307420 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A061704.P14350547825629150782

namespace A061704

/-- `∑{d}[n+1, A034444(#)*A307420((n+1)/#)]` -/
def P14350547825629150782.Spec : Prop :=
  ∀ n, P14350547825629150782.a n = A061704 (n + 1)

end A061704

/-! ## A061704.P4346320501774593941

`∑{d}[n+1, A023900(#)*A327626((n+1)/#)]`
-/

namespace A061704.P4346320501774593941
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A023900 d * A327626 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A061704.P4346320501774593941

namespace A061704

/-- `∑{d}[n+1, A023900(#)*A327626((n+1)/#)]` -/
def P4346320501774593941.Spec : Prop :=
  ∀ n, P4346320501774593941.a n = A061704 (n + 1)

end A061704

/-! ## A061704.P7559238384402731178

`∑{d}[n+1, A046951(#)*A307424((n+1)/#)]`
-/

namespace A061704.P7559238384402731178
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A046951 d * A307424 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A061704.P7559238384402731178

namespace A061704

/-- `∑{d}[n+1, A046951(#)*A307424((n+1)/#)]` -/
def P7559238384402731178.Spec : Prop :=
  ∀ n, P7559238384402731178.a n = A061704 (n + 1)

end A061704

/-! ## A061704.P9710145462602570171

`∑{d}[n+1, A008966(#)*A370256((n+1)/#)]`
-/

namespace A061704.P9710145462602570171
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008966 d * A370256 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A061704.P9710145462602570171

namespace A061704

/-- `∑{d}[n+1, A008966(#)*A370256((n+1)/#)]` -/
def P9710145462602570171.Spec : Prop :=
  ∀ n, P9710145462602570171.a n = A061704 (n + 1)

end A061704

/-! ## A061704.P1080378252527205042

`∑{d}[n+1, A124315(#)*A307427((n+1)/#)]`
-/

namespace A061704.P1080378252527205042
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A124315 d * A307427 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A061704.P1080378252527205042

namespace A061704

/-- `∑{d}[n+1, A124315(#)*A307427((n+1)/#)]` -/
def P1080378252527205042.Spec : Prop :=
  ∀ n, P1080378252527205042.a n = A061704 (n + 1)

end A061704

/-! ## A061704.P12476666972906193672

`A370256((n+1)²)`
-/

namespace A061704.P12476666972906193672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370256 ((n + 1) ^ 2)

end

end A061704.P12476666972906193672

namespace A061704

/-- `A370256((n+1)²)` -/
def P12476666972906193672.Spec : Prop :=
  ∀ n, P12476666972906193672.a n = A061704 (n + 1)

end A061704

/-!
# A061705: Number of matchings in the wheel graph with n spokes.

The programs for A061705, the canonical program `A061705.P3696026627316332055` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061705 has offset 1).

The definition of A061705 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A061705.P12482785834834979867

`ogf((2+x-2x^2-2x^3)/(1-2x-x^2+2x^3+x^4))`
-/

namespace A061705.P12482785834834979867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 1, -2, -2] [1, -2, -1, 2, 1] n

end

end A061705.P12482785834834979867

namespace A061705

/-- `ogf((2+x-2x^2-2x^3)/(1-2x-x^2+2x^3+x^4))` -/
def P12482785834834979867.Spec : Prop :=
  ∀ n, P12482785834834979867.a n = A061705 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12482785834834979867.correct : P12482785834834979867.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A061705, Nat.add_sub_cancel, A061705.P12482785834834979867.a, A061705.P3696026627316332055.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A061705

/-! ## A061705.P6702497020423678823

`(n+1)*A000045(n+1)+A000032(n+1)`
-/

namespace A061705.P6702497020423678823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000045 (n + 1) + A000032 (n + 1)

end

end A061705.P6702497020423678823

namespace A061705

/-- `(n+1)*A000045(n+1)+A000032(n+1)` -/
def P6702497020423678823.Spec : Prop :=
  ∀ n, P6702497020423678823.a n = A061705 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6702497020423678823.correct : P6702497020423678823.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061705] [A061705.P6702497020423678823.a, A061705.P3696026627316332055.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A061705

/-! ## A061705.P17687592435061876512

`(n+2)*A000045(n+1)+2*A000045(n)`
-/

namespace A061705.P17687592435061876512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A000045 (n + 1) + 2 * A000045 n

end

end A061705.P17687592435061876512

namespace A061705

/-- `(n+2)*A000045(n+1)+2*A000045(n)` -/
def P17687592435061876512.Spec : Prop :=
  ∀ n, P17687592435061876512.a n = A061705 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17687592435061876512.correct : P17687592435061876512.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061705] [A061705.P17687592435061876512.a, A061705.P3696026627316332055.a] [A000045, A000045.P11838749114346432762.a]

end A061705

/-! ## A061705.P3696026627316332055

`2*a(n-1)+a(n-2)-2*a(n-3)-a(n-4)` with `a(0)=2, a(1)=5, a(2)=10, a(3)=19`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A061705

/-- `2*a(n-1)+a(n-2)-2*a(n-3)-a(n-4)` -/
def P3696026627316332055.Spec : Prop :=
  ∀ n, P3696026627316332055.a n = A061705 (n + 1)

theorem P3696026627316332055.correct : P3696026627316332055.Spec := by
  intro n
  simp only [A061705, Nat.add_sub_cancel]

end A061705

/-! ## A061705.P17298913436403431153

`A007574(n+1)+1+n`
-/

namespace A061705.P17298913436403431153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007574 (n + 1) + 1 + (n : ℤ)

end

end A061705.P17298913436403431153

namespace A061705

/-- `A007574(n+1)+1+n` -/
def P17298913436403431153.Spec : Prop :=
  ∀ n, P17298913436403431153.a n = A061705 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17298913436403431153.correct : P17298913436403431153.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061705] [A061705.P17298913436403431153.a, A061705.P3696026627316332055.a] [A007574, A007574.P1354935611169580180.a]

end A061705

/-! ## A061705.P1620523972756111164

`round(ϕ*(A000045(n)+a(n-1)))` with `a(0)=2`
-/

namespace A061705.P1620523972756111164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  SequenceMachineLib.roundAway (Real.goldenRatio * (A000045 n + a (n - 1) : ℝ))

end

end A061705.P1620523972756111164

namespace A061705

/-- `round(ϕ*(A000045(n)+a(n-1)))` -/
def P1620523972756111164.Spec : Prop :=
  ∀ n, P1620523972756111164.a n = A061705 (n + 1)

end A061705

/-! ## A061705.P17075770021206558777

`a(n-1)+A000032(n)+a(n-2)` with `a(0)=2, a(1)=5`
-/

namespace A061705.P17075770021206558777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 5] fun n a =>
  a (n - 1) + (A000032 n + a (n - 2))

end

end A061705.P17075770021206558777

namespace A061705

/-- `a(n-1)+A000032(n)+a(n-2)` -/
def P17075770021206558777.Spec : Prop :=
  ∀ n, P17075770021206558777.a n = A061705 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17075770021206558777.correct : P17075770021206558777.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061705] [A061705.P17075770021206558777.a, A061705.P3696026627316332055.a] [A000032, A000032.P8352177345629330861.a]

end A061705

/-! ## A061705.P10407140918999220323

`A178521(n)+A001060(n)`
-/

namespace A061705.P10407140918999220323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178521 n + A001060 n

end

end A061705.P10407140918999220323

namespace A061705

/-- `A178521(n)+A001060(n)` -/
def P10407140918999220323.Spec : Prop :=
  ∀ n, P10407140918999220323.a n = A061705 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10407140918999220323.correct : P10407140918999220323.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061705] [A061705.P10407140918999220323.a, A061705.P3696026627316332055.a] [A001060, A001060.P18002487221857472297.a, A178521, A178521.P16444799911443760293.a]

end A061705

/-! ## A061705.P17569657168626732279

`A354044(n)+A020695(n)`
-/

namespace A061705.P17569657168626732279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354044 n + A020695 n

end

end A061705.P17569657168626732279

namespace A061705

/-- `A354044(n)+A020695(n)` -/
def P17569657168626732279.Spec : Prop :=
  ∀ n, P17569657168626732279.a n = A061705 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17569657168626732279.correct : P17569657168626732279.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061705] [A061705.P17569657168626732279.a, A061705.P3696026627316332055.a] [A020695, A020695.P5292720263086745780.a, A354044, A354044.P4446602008659164790.a, A000045, A000045.P11838749114346432762.a]

end A061705

/-! ## A061705.P10154511685230320065

`A339610(n+1)+A099920(n)`
-/

namespace A061705.P10154511685230320065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339610 (n + 1) + A099920 n

end

end A061705.P10154511685230320065

namespace A061705

/-- `A339610(n+1)+A099920(n)` -/
def P10154511685230320065.Spec : Prop :=
  ∀ n, P10154511685230320065.a n = A061705 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10154511685230320065.correct : P10154511685230320065.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061705] [A061705.P10154511685230320065.a, A061705.P3696026627316332055.a] [A099920, A099920.P14828643535484264746.a, A339610, A339610.P1677190765183361293.a, A000045, A000045.P11838749114346432762.a]

end A061705

/-! ## A061705.P17058335857651149371

`A007502(n+2)+A000045(n)`
-/

namespace A061705.P17058335857651149371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007502 (n + 2) + A000045 n

end

end A061705.P17058335857651149371

namespace A061705

/-- `A007502(n+2)+A000045(n)` -/
def P17058335857651149371.Spec : Prop :=
  ∀ n, P17058335857651149371.a n = A061705 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17058335857651149371.correct : P17058335857651149371.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061705] [A061705.P17058335857651149371.a, A061705.P3696026627316332055.a] [A000045, A000045.P11838749114346432762.a, A007502, A007502.P10849111920373228728.a]

end A061705

/-! ## A061705.P9190722251829028131

`A029907(n+2)+A029907(n)`
-/

namespace A061705.P9190722251829028131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029907 (n + 2) + A029907 n

end

end A061705.P9190722251829028131

namespace A061705

/-- `A029907(n+2)+A029907(n)` -/
def P9190722251829028131.Spec : Prop :=
  ∀ n, P9190722251829028131.a n = A061705 (n + 1)

end A061705

/-! ## A061705.P2802915446441934508

`A088209(n)+A000045(n+2)`
-/

namespace A061705.P2802915446441934508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088209 n + A000045 (n + 2)

end

end A061705.P2802915446441934508

namespace A061705

/-- `A088209(n)+A000045(n+2)` -/
def P2802915446441934508.Spec : Prop :=
  ∀ n, P2802915446441934508.a n = A061705 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P2802915446441934508.correct : P2802915446441934508.Spec := by
  sequence_tactic Tactics.window7_closers_references [A061705] [A061705.P2802915446441934508.a, A061705.P3696026627316332055.a] [A000045, A000045.P11838749114346432762.a, A088209, A088209.P9219523387694266378.a, A000032, A000032.P8352177345629330861.a]

end A061705

/-! ## A061705.P8889072728291615325

`A264147(n+2)+A000285(n)`
-/

namespace A061705.P8889072728291615325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264147 (n + 2) + A000285 n

end

end A061705.P8889072728291615325

namespace A061705

/-- `A264147(n+2)+A000285(n)` -/
def P8889072728291615325.Spec : Prop :=
  ∀ n, P8889072728291615325.a n = A061705 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P8889072728291615325.correct : P8889072728291615325.Spec := by
  sequence_tactic Tactics.window7_closers_references [A061705] [A061705.P8889072728291615325.a, A061705.P3696026627316332055.a] [A000285, A000285.P4375140302630972773.a, A264147, A264147.P9936490276008260745.a, A000045, A000045.P11838749114346432762.a]

end A061705

/-! ## A061705.P4286233427320188362

`A023607(n)+A006355(n+3)`
-/

namespace A061705.P4286233427320188362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023607 n + A006355 (n + 3)

end

end A061705.P4286233427320188362

namespace A061705

/-- `A023607(n)+A006355(n+3)` -/
def P4286233427320188362.Spec : Prop :=
  ∀ n, P4286233427320188362.a n = A061705 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4286233427320188362.correct : P4286233427320188362.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061705] [A061705.P4286233427320188362.a, A061705.P3696026627316332055.a] [A006355, A006355.P1385237304681338080.a, A023607, A023607.P1034350130520621684.a, A000045, A000045.P11838749114346432762.a]

end A061705

/-! ## A061705.P6956719611809148474

`A055244(n+2)-A208354(n)`
-/

namespace A061705.P6956719611809148474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055244 (n + 2) - A208354 n

end

end A061705.P6956719611809148474

namespace A061705

/-- `A055244(n+2)-A208354(n)` -/
def P6956719611809148474.Spec : Prop :=
  ∀ n, P6956719611809148474.a n = A061705 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6956719611809148474.correct : P6956719611809148474.Spec := by
  sequence_tactic Tactics.window7_closers_references [A061705] [A061705.P6956719611809148474.a, A061705.P3696026627316332055.a] [A055244, A055244.P11683237438383247767.a, A208354, A208354.P5959759392319825009.a, A001611, A001611.P16593652898942925329.a, A000045, A000045.P11838749114346432762.a]

end A061705

/-! ## A061705.P10692832132360977065

`A212804(n+3)+A088209(n)`
-/

namespace A061705.P10692832132360977065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (n + 3) + A088209 n

end

end A061705.P10692832132360977065

namespace A061705

/-- `A212804(n+3)+A088209(n)` -/
def P10692832132360977065.Spec : Prop :=
  ∀ n, P10692832132360977065.a n = A061705 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10692832132360977065.correct : P10692832132360977065.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061705] [A061705.P10692832132360977065.a, A061705.P3696026627316332055.a] [A088209, A088209.P9219523387694266378.a, A212804, A212804.P11720252403142705008.a, A000032, A000032.P8352177345629330861.a]

end A061705

/-! ## A061705.P1486891197930858170

`A094588(n+2)-A212804(n)`
-/

namespace A061705.P1486891197930858170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094588 (n + 2) - A212804 n

end

end A061705.P1486891197930858170

namespace A061705

/-- `A094588(n+2)-A212804(n)` -/
def P1486891197930858170.Spec : Prop :=
  ∀ n, P1486891197930858170.a n = A061705 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1486891197930858170.correct : P1486891197930858170.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061705] [A061705.P1486891197930858170.a, A061705.P3696026627316332055.a] [A094588, A094588.P7499974636102139960.a, A212804, A212804.P11720252403142705008.a]

end A061705

/-! ## A061705.P10509871184351664035

`A136391(n+3)-A000032(n)`
-/

namespace A061705.P10509871184351664035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136391 (n + 3) - A000032 n

end

end A061705.P10509871184351664035

namespace A061705

/-- `A136391(n+3)-A000032(n)` -/
def P10509871184351664035.Spec : Prop :=
  ∀ n, P10509871184351664035.a n = A061705 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P10509871184351664035.correct : P10509871184351664035.Spec := by
  sequence_tactic Tactics.window7_closers_references [A061705] [A061705.P10509871184351664035.a, A061705.P3696026627316332055.a] [A000032, A000032.P8352177345629330861.a, A136391, A136391.P6289951131853305301.a, A000045, A000045.P11838749114346432762.a]

end A061705

/-! ## A061705.P481960658941940396

`A045925(n+1)+A000032(n+1)`
-/

namespace A061705.P481960658941940396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045925 (n + 1) + A000032 (n + 1)

end

end A061705.P481960658941940396

namespace A061705

/-- `A045925(n+1)+A000032(n+1)` -/
def P481960658941940396.Spec : Prop :=
  ∀ n, P481960658941940396.a n = A061705 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P481960658941940396.correct : P481960658941940396.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061705] [A061705.P481960658941940396.a, A061705.P3696026627316332055.a] [A000032, A000032.P8352177345629330861.a, A045925, A045925.P2609971174242523106.a, A000045, A000045.P11838749114346432762.a]

end A061705

/-!
# A061706: G.f.: x^2*(x-1)^8/(4*x^9+x^8-79*x^7+166*x^6-225*x^5+206*x^4-129*x^3+50*x^2-11*x+1).

The programs for A061706, there is no canonical definition to state claims against.
-/

/-! ## A061706.P11239803365362536649

`A011960(A149623(n))`
-/

namespace A061706.P11239803365362536649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011960 (A149623 n).toNat

end

end A061706.P11239803365362536649

/-! ## A061706.P16516563952074658930

`A008615(A149623(n)-1)`
-/

namespace A061706.P16516563952074658930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (A149623 n - 1).toNat

end

end A061706.P16516563952074658930

/-! ## A061706.P15308381091554776233

`A057356(A109085(n)+2)`
-/

namespace A061706.P15308381091554776233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057356 (A109085 n + 2).toNat

end

end A061706.P15308381091554776233

/-! ## A061706.P687332567255482887

`A057356(A346505(n))-A000332(n)`
-/

namespace A061706.P687332567255482887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057356 (A346505 n).toNat - A000332 n

end

end A061706.P687332567255482887

/-!
# A061707: Smallest number with exactly n^2 divisors.

The programs for A061707, there is no canonical definition to state claims against.
-/

/-! ## A061707.P18442992707517717225

`A005179((n+1)²)`
-/

namespace A061707.P18442992707517717225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005179 ((n + 1) ^ 2)

end

end A061707.P18442992707517717225

/-! ## A061707.P16332048784737126464

`A187678(A078435(n+1))`
-/

namespace A061707.P16332048784737126464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187678 (A078435 (n + 1)).toNat

end

end A061707.P16332048784737126464

/-! ## A061707.P10792406944422372228

`A081532(∑[A005898(n)])`
-/

namespace A061707.P10792406944422372228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005898 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081532 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A061707.P10792406944422372228

/-! ## A061707.P2905015538554579793

`A007416(A064787((n+1)²))`
-/

namespace A061707.P2905015538554579793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007416 (A064787 ((n + 1) ^ 2)).toNat

end

end A061707.P2905015538554579793

/-! ## A061707.P6469249825414076505

`sqrt(A130279((n+1)²))`
-/

namespace A061707.P6469249825414076505
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A130279 ((n + 1) ^ 2) : ℝ)

end

end A061707.P6469249825414076505

/-!
# A061708: Smallest number whose square has (2n - 1)^2 divisors.

The programs for A061708, there is no canonical definition to state claims against.
-/

/-! ## A061708.P15660316269762159151

`sqrt(A300357(n+1))`
-/

namespace A061708.P15660316269762159151
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A300357 (n + 1) : ℝ)

end

end A061708.P15660316269762159151

/-! ## A061708.P11175198554453696626

`sqrt(A061707(2*n+1))`
-/

namespace A061708.P11175198554453696626
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A061707 (2 * n + 1) : ℝ)

end

end A061708.P11175198554453696626

/-! ## A061708.P8930447244363926789

`round(sqrt(A061707(Δ[n²])+1))`
-/

namespace A061708.P8930447244363926789
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A061707 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1 : ℝ))

end

end A061708.P8930447244363926789

/-! ## A061708.P12335168157832070705

`A016017((n+1)²+n²)`
-/

namespace A061708.P12335168157832070705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016017 ((n + 1) ^ 2 + n ^ 2)

end

end A061708.P12335168157832070705

/-!
# A061709: Consider a (hollow) triangle with n cells on each edge, for a total of 3(n-1) cells if n>1, or 1 cell if n=1; a(n) is number of ways of labeling cells with 0's and 1's; triangle may be rotated and turned over.

The programs for A061709, the canonical program `A061709.P16073260104269199847` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061709 has offset 1).

The definition of A061709 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A061709.P12373940338993045141

`ogf((1-6x-12x^2+16x^3+64x^4)/(1-10x+8x^2+80x^3-128x^4))`
-/

namespace A061709.P12373940338993045141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -6, -12, 16, 64] [1, -10, 8, 80, -128] n

end

end A061709.P12373940338993045141

namespace A061709

/-- `ogf((1-6x-12x^2+16x^3+64x^4)/(1-10x+8x^2+80x^3-128x^4))` -/
def P12373940338993045141.Spec : Prop :=
  ∀ n, P12373940338993045141.a n = A061709 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12373940338993045141.correct : P12373940338993045141.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A061709, Nat.add_sub_cancel, A061709.P12373940338993045141.a, A061709.P16073260104269199847.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A061709

/-! ## A061709.P16073260104269199847

`10*a(n-1)-8*a(n-2)-80*a(n-3)+128*a(n-4)` with `a(0)=1, a(1)=4, a(2)=20, a(3)=104, a(4)=752`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A061709

/-- `10*a(n-1)-8*a(n-2)-80*a(n-3)+128*a(n-4)` -/
def P16073260104269199847.Spec : Prop :=
  ∀ n, P16073260104269199847.a n = A061709 (n + 1)

theorem P16073260104269199847.correct : P16073260104269199847.Spec := by
  intro n
  simp only [A061709, Nat.add_sub_cancel]

end A061709

/-!
# A061710: Number of maximal chains in the Bruhat order of S_n.

The programs for A061710, there is no canonical definition to state claims against.
-/

/-! ## A061710.P9324313535312204223

`A000203(A066643(a(n-1)+1))` with `a(0)=1, a(1)=1, a(2)=4`
-/

namespace A061710.P9324313535312204223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 4] fun n a =>
  A000203 (A066643 (a (n - 1) + 1).toNat).toNat

end

end A061710.P9324313535312204223

/-!
# A061711: a(n) = n^n * n!.

The programs for A061711, the canonical program `A061711.P6649346715984630592` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061711 has offset 0).

The definition of A061711 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^n*n!` (program `A061711.P6649346715984630592`, by `A061711.P6649346715984630592.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A061711.P6649346715984630592

`n^n*n!`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A061711

/-- `n^n*n!` -/
def P6649346715984630592.Spec : Prop :=
  ∀ n, (P6649346715984630592.a n : ℤ) = A061711 n

theorem P6649346715984630592.correct : P6649346715984630592.Spec := by
  intro n
  simp only [A061711]

end A061711

/-! ## A061711.P6262006877566375713

`n!/n^-n`
-/

namespace A061711.P6262006877566375713
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) / (n : ℚ) ^ (-(n : ℤ) : ℤ)

end

end A061711.P6262006877566375713

namespace A061711

/-- `n!/n^-n` -/
def P6262006877566375713.Spec : Prop :=
  ∀ n, P6262006877566375713.a n = (A061711 n : ℚ)

/-- Found by the tactic `unfold_norm_num`. -/
theorem P6262006877566375713.correct : P6262006877566375713.Spec := by
  intro n
  simp only [A061711, Nat.add_sub_cancel, A061711.P6262006877566375713.a, A061711.P6649346715984630592.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A061711

/-! ## A061711.P3321644345867778468

`n^n*∏[n+1]/(n+1)`
-/

namespace A061711.P3321644345867778468
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ n * (∏ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℚ) / (n + 1 : ℚ)

end

end A061711.P3321644345867778468

namespace A061711

/-- `n^n*∏[n+1]/(n+1)` -/
def P3321644345867778468.Spec : Prop :=
  ∀ n, P3321644345867778468.a n = (A061711 n : ℚ)

end A061711

/-! ## A061711.P4737693721302837703

`∏[C(n, a(n-1))]*n^n` with `a(0)=1`
-/

namespace A061711.P4737693721302837703
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.choose n (f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) * n ^ n

end

end A061711.P4737693721302837703

namespace A061711

/-- `∏[C(n, a(n-1))]*n^n` -/
def P4737693721302837703.Spec : Prop :=
  ∀ n, (P4737693721302837703.a n : ℤ) = A061711 n

end A061711

/-! ## A061711.P12828177225161116939

`abs((-1)^n*∏[floor(acot(n)-n)]*n^n)`
-/

namespace A061711.P12828177225161116939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (n : ℝ) - (n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(-1) ^ n * (∏ j ∈ Finset.range (n + 1), f1 j) * (n ^ n : ℤ)|

end

end A061711.P12828177225161116939

namespace A061711

/-- `abs((-1)^n*∏[floor(acot(n)-n)]*n^n)` -/
def P12828177225161116939.Spec : Prop :=
  ∀ n, P12828177225161116939.a n = A061711 n

end A061711

/-!
# A061712: Smallest prime with Hamming weight n (i.e., with exactly n 1's when written in binary).

The programs for A061712, there is no canonical definition to state claims against.
-/

/-! ## A061712.P7758174129661064739

`A211997(n+1)+A372685(n+2)-A211997(n+2)`
-/

namespace A061712.P7758174129661064739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211997 (n + 1) + (A372685 (n + 2) - A211997 (n + 2))

end

end A061712.P7758174129661064739

/-! ## A061712.P6801531756474958303

`A000040(A372517(1+n))`
-/

namespace A061712.P6801531756474958303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A372517 (1 + n)).toNat

end

end A061712.P6801531756474958303

/-! ## A061712.P11011195879116722478

`A006093(A372517(n+1))+1`
-/

namespace A061712.P11011195879116722478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (A372517 (n + 1)).toNat + 1

end

end A061712.P11011195879116722478

/-! ## A061712.P9613799582340808009

`A008578(A372517(n+1)+1)`
-/

namespace A061712.P9613799582340808009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A372517 (n + 1) + 1).toNat

end

end A061712.P9613799582340808009

/-! ## A061712.P1881473390617708360

`A182986(A372517(n+1)+1)`
-/

namespace A061712.P1881473390617708360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A372517 (n + 1) + 1).toNat

end

end A061712.P1881473390617708360

/-!
# A061713: Number of closed walks of length n on a 3 X 3 X 3 Rubik's Cube.

The programs for A061713, there is no canonical definition to state claims against.
-/

/-! ## A061713.P7104666359649984280

`abs(record[A187844(A002212(n))])`
-/

namespace A061713.P7104666359649984280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187844 (A002212 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)|

end

end A061713.P7104666359649984280

/-!
# A061714: Number of types of (n-1)-swap moves for traveling salesman problem. Number of circular permutations on elements 0,1,...,2n-1 where every two elements 2i,2i+1 and no two elements 2i-1,2i are adjacent.

The programs for A061714, the canonical program `A061714.P16193808572727617002` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061714 has offset 0).

The definition of A061714 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A061714.P15453432167954307945

`(-1)^n+∑{#}[n-1, (-1)^(n-1-#)*C(n, #+1)*#!*2^#]`
-/

namespace A061714.P15453432167954307945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((-1) ^ n : ℚ) + ∑ k ∈ Finset.range (f1 n + 1).toNat, (-1 : ℚ) ^ ((n : ℤ) - 1 - (k : ℤ) : ℤ) * (Nat.choose n (k + 1) : ℚ) * (Nat.factorial k : ℚ) * (2 ^ k : ℚ)

end

end A061714.P15453432167954307945

namespace A061714

/-- `(-1)^n+∑{#}[n-1, (-1)^(n-1-#)*C(n, #+1)*#!*2^#]` -/
def P15453432167954307945.Spec : Prop :=
  ∀ n, P15453432167954307945.a n = (A061714 n : ℚ)

end A061714

/-! ## A061714.P16193808572727617002

`(-1)^n+A120765(n)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A061714

/-- `(-1)^n+A120765(n)` -/
def P16193808572727617002.Spec : Prop :=
  ∀ n, P16193808572727617002.a n = A061714 n

theorem P16193808572727617002.correct : P16193808572727617002.Spec := by
  intro n
  simp only [A061714]

end A061714

/-! ## A061714.P11985592216303132861

`xor(1, A120765(n))`
-/

namespace A061714.P11985592216303132861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A120765 n)

end

end A061714.P11985592216303132861

namespace A061714

/-- `xor(1, A120765(n))` -/
def P11985592216303132861.Spec : Prop :=
  ∀ n, P11985592216303132861.a n = A061714 n

end A061714

/-! ## A061714.P17226755588559893284

`A000354(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A061714.P17226755588559893284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000354 (n - 1) - a (n - 1)

end

end A061714.P17226755588559893284

namespace A061714

/-- `A000354(n-1)-a(n-1)` -/
def P17226755588559893284.Spec : Prop :=
  ∀ n, P17226755588559893284.a n = A061714 n

end A061714

/-! ## A061714.P12207627418626125562

`A120765(n)+A033999(n)`
-/

namespace A061714.P12207627418626125562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120765 n + A033999 n

end

end A061714.P12207627418626125562

namespace A061714

/-- `A120765(n)+A033999(n)` -/
def P12207627418626125562.Spec : Prop :=
  ∀ n, P12207627418626125562.a n = A061714 n

/-- Found by the tactic `unfold_references`. -/
theorem P12207627418626125562.correct : P12207627418626125562.Spec := by
  intro n
  simp only [A061714, Nat.add_sub_cancel, A061714.P12207627418626125562.a, A061714.P16193808572727617002.a, A033999, A033999.P17703899380244199787.a, A120765, A120765.P388832571415371638.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A061714

/-! ## A061714.P7475933476141944569

`A120765(n)-A165326(3*n+2)`
-/

namespace A061714.P7475933476141944569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120765 n - A165326 (3 * n + 2)

end

end A061714.P7475933476141944569

namespace A061714

/-- `A120765(n)-A165326(3*n+2)` -/
def P7475933476141944569.Spec : Prop :=
  ∀ n, P7475933476141944569.a n = A061714 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7475933476141944569.correct : P7475933476141944569.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061714] [A061714.P7475933476141944569.a, A061714.P16193808572727617002.a] [A120765, A120765.P388832571415371638.a, A165326, A165326.P7177893560965415136.a]

end A061714

/-!
# A061715: Numbers which are sandwiched between two numbers having the same ordered canonical form.

The programs for A061715, there is no canonical definition to state claims against.
-/

/-! ## A061715.P3074112199526336366

`eq[A071364(A065164(n+1)), A071364(n+1)]`
-/

namespace A061715.P3074112199526336366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071364 (A065164 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071364 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061715.P3074112199526336366

/-! ## A061715.P1387165092995751762

`record[A175542(A074997(1+n))]`
-/

namespace A061715.P1387165092995751762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175542 (A074997 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A061715.P1387165092995751762

/-! ## A061715.P1608047672423237071

`record[A175542(A074998(n+1))]`
-/

namespace A061715.P1608047672423237071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175542 (A074998 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A061715.P1608047672423237071

/-! ## A061715.P14439584170434969379

`record[A175542(A280383(n+1))]`
-/

namespace A061715.P14439584170434969379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175542 (A280383 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A061715.P14439584170434969379

/-! ## A061715.P8644708897158802710

`record[A175542(A279767(n+1)+1)]`
-/

namespace A061715.P8644708897158802710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175542 (A279767 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A061715.P8644708897158802710

/-!
# A061716: Binary order of n-th prime.

The programs for A061716, the canonical program `A061716.P13140873367767329477` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061716 has offset 1).

The definition of A061716 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A061716.P8826802841655787105

`ceil(log2(A000040(n+1)))`
-/

namespace A061716.P8826802841655787105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A000040 (n + 1) : ℝ)⌉

end

end A061716.P8826802841655787105

namespace A061716

/-- `ceil(log2(A000040(n+1)))` -/
def P8826802841655787105.Spec : Prop :=
  ∀ n, P8826802841655787105.a n = A061716 (n + 1)

end A061716

/-! ## A061716.P13140873367767329477

`A029837(A000040(n+1))`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A061716

/-- `A029837(A000040(n+1))` -/
def P13140873367767329477.Spec : Prop :=
  ∀ n, P13140873367767329477.a n = A061716 (n + 1)

theorem P13140873367767329477.correct : P13140873367767329477.Spec := by
  intro n
  simp only [A061716, Nat.add_sub_cancel]

end A061716

/-! ## A061716.P572372201171163157

`fp[A007053(n)]`
-/

namespace A061716.P572372201171163157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007053 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A061716.P572372201171163157

namespace A061716

/-- `fp[A007053(n)]` -/
def P572372201171163157.Spec : Prop :=
  ∀ n, (P572372201171163157.a n : ℤ) = A061716 (n + 1)

end A061716

/-! ## A061716.P12295546412615156648

`fp[A060967(2*n)]`
-/

namespace A061716.P12295546412615156648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060967 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A061716.P12295546412615156648

namespace A061716

/-- `fp[A060967(2*n)]` -/
def P12295546412615156648.Spec : Prop :=
  ∀ n, (P12295546412615156648.a n : ℤ) = A061716 (n + 1)

end A061716

/-! ## A061716.P11974296400972102750

`round(log2(sqrt(A153480(n))))`
-/

namespace A061716.P11974296400972102750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.logb 2 (Real.sqrt (A153480 n : ℝ)))

end

end A061716.P11974296400972102750

namespace A061716

/-- `round(log2(sqrt(A153480(n))))` -/
def P11974296400972102750.Spec : Prop :=
  ∀ n, P11974296400972102750.a n = A061716 (n + 1)

end A061716

/-! ## A061716.P16662941368409021893

`ceil(log2(Δ[A007504(n)]))`
-/

namespace A061716.P16662941368409021893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (f1 (n + 1) - f1 n : ℝ)⌉

end

end A061716.P16662941368409021893

namespace A061716

/-- `ceil(log2(Δ[A007504(n)]))` -/
def P16662941368409021893.Spec : Prop :=
  ∀ n, P16662941368409021893.a n = A061716 (n + 1)

end A061716

/-! ## A061716.P11233107381761511017

`floor(log2(A037168(n+1)))`
-/

namespace A061716.P11233107381761511017
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A037168 (n + 1)).toNat

end

end A061716.P11233107381761511017

namespace A061716

/-- `floor(log2(A037168(n+1)))` -/
def P11233107381761511017.Spec : Prop :=
  ∀ n, (P11233107381761511017.a n : ℤ) = A061716 (n + 1)

end A061716

/-! ## A061716.P5779472748353318374

`floor(log2(A084421(n+1)))`
-/

namespace A061716.P5779472748353318374
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A084421 (n + 1)).toNat

end

end A061716.P5779472748353318374

namespace A061716

/-- `floor(log2(A084421(n+1)))` -/
def P5779472748353318374.Spec : Prop :=
  ∀ n, (P5779472748353318374.a n : ℤ) = A061716 (n + 1)

end A061716

/-! ## A061716.P9706391928104933946

`ceil(log2(sqrt(A001248(n+1))))`
-/

namespace A061716.P9706391928104933946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (Real.sqrt (A001248 (n + 1) : ℝ))⌉

end

end A061716.P9706391928104933946

namespace A061716

/-- `ceil(log2(sqrt(A001248(n+1))))` -/
def P9706391928104933946.Spec : Prop :=
  ∀ n, P9706391928104933946.a n = A061716 (n + 1)

end A061716

/-! ## A061716.P5930346996822213233

`floor(log2(A006093(n+1)))+1`
-/

namespace A061716.P5930346996822213233
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A006093 (n + 1)).toNat + 1

end

end A061716.P5930346996822213233

namespace A061716

/-- `floor(log2(A006093(n+1)))+1` -/
def P5930346996822213233.Spec : Prop :=
  ∀ n, (P5930346996822213233.a n : ℤ) = A061716 (n + 1)

end A061716

/-! ## A061716.P17180769378935693591

`floor(log2(A100484(n+1)-1))`
-/

namespace A061716.P17180769378935693591
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A100484 (n + 1) - 1).toNat

end

end A061716.P17180769378935693591

namespace A061716

/-- `floor(log2(A100484(n+1)-1))` -/
def P17180769378935693591.Spec : Prop :=
  ∀ n, (P17180769378935693591.a n : ℤ) = A061716 (n + 1)

end A061716

/-! ## A061716.P17889080585504060762

`ceil(log2(A008864(n+1)-1))`
-/

namespace A061716.P17889080585504060762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A008864 (n + 1) - 1 : ℝ)⌉

end

end A061716.P17889080585504060762

namespace A061716

/-- `ceil(log2(A008864(n+1)-1))` -/
def P17889080585504060762.Spec : Prop :=
  ∀ n, P17889080585504060762.a n = A061716 (n + 1)

end A061716

/-! ## A061716.P11106391361805302327

`ceil(log2(A040976(n+1)+2))`
-/

namespace A061716.P11106391361805302327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A040976 (n + 1) + 2 : ℝ)⌉

end

end A061716.P11106391361805302327

namespace A061716

/-- `ceil(log2(A040976(n+1)+2))` -/
def P11106391361805302327.Spec : Prop :=
  ∀ n, P11106391361805302327.a n = A061716 (n + 1)

end A061716

/-! ## A061716.P11702807927240112447

`floor(log2(A072055(n+1)-2))`
-/

namespace A061716.P11702807927240112447
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A072055 (n + 1) - 2).toNat

end

end A061716.P11702807927240112447

namespace A061716

/-- `floor(log2(A072055(n+1)-2))` -/
def P11702807927240112447.Spec : Prop :=
  ∀ n, (P11702807927240112447.a n : ℤ) = A061716 (n + 1)

end A061716

/-! ## A061716.P5560511528400961910

`ceil(log2(A345531(n+1)-1))`
-/

namespace A061716.P5560511528400961910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A345531 (n + 1) - 1 : ℝ)⌉

end

end A061716.P5560511528400961910

namespace A061716

/-- `ceil(log2(A345531(n+1)-1))` -/
def P5560511528400961910.Spec : Prop :=
  ∀ n, P5560511528400961910.a n = A061716 (n + 1)

end A061716

/-! ## A061716.P392291352245405773

`min(A035100(n+1), n+1)`
-/

namespace A061716.P392291352245405773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A035100 (n + 1)) (n + 1 : ℤ)

end

end A061716.P392291352245405773

namespace A061716

/-- `min(A035100(n+1), n+1)` -/
def P392291352245405773.Spec : Prop :=
  ∀ n, P392291352245405773.a n = A061716 (n + 1)

end A061716

/-! ## A061716.P16537637757643908526

`A098388(n+1)+A057427(n)`
-/

namespace A061716.P16537637757643908526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098388 (n + 1) + A057427 n

end

end A061716.P16537637757643908526

namespace A061716

/-- `A098388(n+1)+A057427(n)` -/
def P16537637757643908526.Spec : Prop :=
  ∀ n, P16537637757643908526.a n = A061716 (n + 1)

end A061716

/-! ## A061716.P6888848603504797996

`A035100(n+1)-A000007(n)`
-/

namespace A061716.P6888848603504797996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035100 (n + 1) - A000007 n

end

end A061716.P6888848603504797996

namespace A061716

/-- `A035100(n+1)-A000007(n)` -/
def P6888848603504797996.Spec : Prop :=
  ∀ n, P6888848603504797996.a n = A061716 (n + 1)

end A061716

/-! ## A061716.P4066016134677000224

`A098388(n+1)-A057428(n)`
-/

namespace A061716.P4066016134677000224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098388 (n + 1) - A057428 n

end

end A061716.P4066016134677000224

namespace A061716

/-- `A098388(n+1)-A057428(n)` -/
def P4066016134677000224.Spec : Prop :=
  ∀ n, P4066016134677000224.a n = A061716 (n + 1)

end A061716

/-! ## A061716.P10420912374861708079

`A035100(n+1)/A054977(n)`
-/

namespace A061716.P10420912374861708079
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A035100 (n + 1) : ℚ) / (A054977 n : ℚ)

end

end A061716.P10420912374861708079

namespace A061716

/-- `A035100(n+1)/A054977(n)` -/
def P10420912374861708079.Spec : Prop :=
  ∀ n, P10420912374861708079.a n = (A061716 (n + 1) : ℚ)

end A061716

/-! ## A061716.P13269649192956996917

`ceil(log2(p?[xor(2, n)]))`
-/

namespace A061716.P13269649192956996917
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℝ)⌉

end

end A061716.P13269649192956996917

namespace A061716

/-- `ceil(log2(p?[xor(2, n)]))` -/
def P13269649192956996917.Spec : Prop :=
  ∀ n, P13269649192956996917.a n = A061716 (n + 1)

end A061716

/-!
# A061717: Binary order of n^n.

The programs for A061717, the canonical program `A061717.P5958032997698956367` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061717 has offset 1).

The definition of A061717 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A061717.P14018790305478243597

`ceil((1+n)*log2(1+n))`
-/

namespace A061717.P14018790305478243597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(1 + n : ℝ) * Real.logb 2 (1 + n : ℝ)⌉

end

end A061717.P14018790305478243597

namespace A061717

/-- `ceil((1+n)*log2(1+n))` -/
def P14018790305478243597.Spec : Prop :=
  ∀ n, P14018790305478243597.a n = A061717 (n + 1)

end A061717

/-! ## A061717.P8843161887868430659

`floor((n+1)*(acot(n+1)+log2(n+1)))`
-/

namespace A061717.P8843161887868430659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * (SequenceMachineLib.acot (n + 1 : ℝ) + Real.logb 2 (n + 1 : ℝ))⌋

end

end A061717.P8843161887868430659

namespace A061717

/-- `floor((n+1)*(acot(n+1)+log2(n+1)))` -/
def P8843161887868430659.Spec : Prop :=
  ∀ n, P8843161887868430659.a n = A061717 (n + 1)

end A061717

/-! ## A061717.P5958032997698956367

`A326299(1+n)+A043545(n)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A061717

/-- `A326299(1+n)+A043545(n)` -/
def P5958032997698956367.Spec : Prop :=
  ∀ n, P5958032997698956367.a n = A061717 (n + 1)

theorem P5958032997698956367.correct : P5958032997698956367.Spec := by
  intro n
  simp only [A061717, Nat.add_sub_cancel]

end A061717

/-! ## A061717.P3634683780460309806

`A259368(n+1)-A036987(n)`
-/

namespace A061717.P3634683780460309806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259368 (n + 1) - A036987 n

end

end A061717.P3634683780460309806

namespace A061717

/-- `A259368(n+1)-A036987(n)` -/
def P3634683780460309806.Spec : Prop :=
  ∀ n, P3634683780460309806.a n = A061717 (n + 1)

end A061717

/-! ## A061717.P4704010388322083435

`A326299(n+1)+A000035(A020500(n+1))`
-/

namespace A061717.P4704010388322083435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326299 (n + 1) + A000035 (A020500 (n + 1)).toNat

end

end A061717.P4704010388322083435

namespace A061717

/-- `A326299(n+1)+A000035(A020500(n+1))` -/
def P4704010388322083435.Spec : Prop :=
  ∀ n, P4704010388322083435.a n = A061717 (n + 1)

end A061717

/-! ## A061717.P9817657670031814296

`A326299(n+1)+A000124(n)%A000265(n+1)`
-/

namespace A061717.P9817657670031814296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326299 (n + 1) + Int.tmod (A000124 n) (A000265 (n + 1))

end

end A061717.P9817657670031814296

namespace A061717

/-- `A326299(n+1)+A000124(n)%A000265(n+1)` -/
def P9817657670031814296.Spec : Prop :=
  ∀ n, P9817657670031814296.a n = A061717 (n + 1)

end A061717

/-! ## A061717.P17345243205266439609

`A029837(n+1)+A326299(n+1)-A000523(n+1)`
-/

namespace A061717.P17345243205266439609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (n + 1) + (A326299 (n + 1) - A000523 (n + 1))

end

end A061717.P17345243205266439609

namespace A061717

/-- `A029837(n+1)+A326299(n+1)-A000523(n+1)` -/
def P17345243205266439609.Spec : Prop :=
  ∀ n, P17345243205266439609.a n = A061717 (n + 1)

end A061717

/-! ## A061717.P9701690136031765573

`fp[fp[(n+1)*log2(n+1)]]`
-/

namespace A061717.P9701690136031765573
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) * Real.logb 2 (n + 1 : ℝ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A061717.P9701690136031765573

namespace A061717

/-- `fp[fp[(n+1)*log2(n+1)]]` -/
def P9701690136031765573.Spec : Prop :=
  ∀ n, (P9701690136031765573.a n : ℤ) = A061717 (n + 1)

end A061717

/-! ## A061717.P4484728917316093711

`A259368(n+1)-and(1, A001405(n))`
-/

namespace A061717.P4484728917316093711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259368 (n + 1) - Int.land 1 (A001405 n)

end

end A061717.P4484728917316093711

namespace A061717

/-- `A259368(n+1)-and(1, A001405(n))` -/
def P4484728917316093711.Spec : Prop :=
  ∀ n, P4484728917316093711.a n = A061717 (n + 1)

end A061717

/-! ## A061717.P7727294336080409808

`A259368(n+1)-∏{p}[n+1, A111660(A227003(#))]`
-/

namespace A061717.P7727294336080409808
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259368 (n + 1) - ∏ p ∈ Nat.primeFactors (f1 n), A111660 (A227003 p).toNat

end

end A061717.P7727294336080409808

namespace A061717

/-- `A259368(n+1)-∏{p}[n+1, A111660(A227003(#))]` -/
def P7727294336080409808.Spec : Prop :=
  ∀ n, P7727294336080409808.a n = A061717 (n + 1)

end A061717

/-!
# A061718: a(n) = (n*(n+1)/2)^n.

The programs for A061718, the canonical program `A061718.P1445868504580976372` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061718 has offset 1).

The definition of A061718 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((n+1)*(n+2)/2)^(n+1)` (program `A061718.P15953172046501625065`, by `A061718.P15953172046501625065.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A061718.P15953172046501625065

`((n+1)*(n+2)/2)^(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A061718.P15953172046501625065
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) * (n + 2) : ℚ) / 2) ^ (n + 1)

end

end A061718.P15953172046501625065

namespace A061718

/-- `((n+1)*(n+2)/2)^(n+1)` -/
def P15953172046501625065.Spec : Prop :=
  ∀ n, P15953172046501625065.a n = (A061718 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15953172046501625065.correct : P15953172046501625065.Spec := by
  intro n
  simp only [A061718, Nat.add_sub_cancel, A061718.P15953172046501625065.a, A061718.P1445868504580976372.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A061718

/-! ## A061718.P16481980668874665947

`record[(∑[n]-char[1])^n]`
-/

namespace A061718.P16481980668874665947
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - ((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℤ)) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A061718.P16481980668874665947

namespace A061718

/-- `record[(∑[n]-char[1])^n]` -/
def P16481980668874665947.Spec : Prop :=
  ∀ n, P16481980668874665947.a n = A061718 (n + 1)

end A061718

/-! ## A061718.P3570588981532362

`∑[n+1]^runs[row(n)]`
-/

namespace A061718.P3570588981532362
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ (SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n)

end

end A061718.P3570588981532362

namespace A061718

/-- `∑[n+1]^runs[row(n)]` -/
def P3570588981532362.Spec : Prop :=
  ∀ n, (P3570588981532362.a n : ℤ) = A061718 (n + 1)

end A061718

/-! ## A061718.P4314777161104526604

`Δ[and(∑[∑[n]^n], -1)]`
-/

namespace A061718.P4314777161104526604
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f3 j) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) (-1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A061718.P4314777161104526604

namespace A061718

/-- `Δ[and(∑[∑[n]^n], -1)]` -/
def P4314777161104526604.Spec : Prop :=
  ∀ n, P4314777161104526604.a n = A061718 (n + 1)

end A061718

/-! ## A061718.P1445868504580976372

`C(2+n, 2)^(1+n)`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A061718

/-- `C(2+n, 2)^(1+n)` -/
def P1445868504580976372.Spec : Prop :=
  ∀ n, (P1445868504580976372.a n : ℤ) = A061718 (n + 1)

theorem P1445868504580976372.correct : P1445868504580976372.Spec := by
  intro n
  simp only [A061718, Nat.add_sub_cancel]

end A061718

/-!
# A061719: a(n) = Product_{k=0...n} (k!^3).

The programs for A061719, the canonical program `A061719.P17348919647334143380` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061719 has offset 0).

The definition of A061719 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A061719.P17348919647334143380

`A000178(n)^3`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A061719

/-- `A000178(n)^3` -/
def P17348919647334143380.Spec : Prop :=
  ∀ n, P17348919647334143380.a n = A061719 n

theorem P17348919647334143380.correct : P17348919647334143380.Spec := by
  intro n
  simp only [A061719]

end A061719

/-! ## A061719.P11388973541602224877

`∏[n!^3]`
-/

namespace A061719.P11388973541602224877
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A061719.P11388973541602224877

namespace A061719

/-- `∏[n!^3]` -/
def P11388973541602224877.Spec : Prop :=
  ∀ n, (P11388973541602224877.a n : ℤ) = A061719 n

end A061719

/-! ## A061719.P8286100112560788991

`8^∑[log2(n!)]`
-/

namespace A061719.P8286100112560788991
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.factorial n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (8 : ℝ) ^ (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A061719.P8286100112560788991

namespace A061719

/-- `8^∑[log2(n!)]` -/
def P8286100112560788991.Spec : Prop :=
  ∀ n, P8286100112560788991.a n = (A061719 n : ℝ)

end A061719

/-! ## A061719.P4386087562614677028

`exp(∑[log(n!)])^3`
-/

namespace A061719.P4386087562614677028
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (Nat.factorial n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp (∑ j ∈ Finset.range (n + 1), f1 j) ^ 3

end

end A061719.P4386087562614677028

namespace A061719

/-- `exp(∑[log(n!)])^3` -/
def P4386087562614677028.Spec : Prop :=
  ∀ n, P4386087562614677028.a n = (A061719 n : ℝ)

end A061719

/-! ## A061719.P16097426105071481585

`∏[n!²*n!]`
-/

namespace A061719.P16097426105071481585
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n ^ 2 * Nat.factorial n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A061719.P16097426105071481585

namespace A061719

/-- `∏[n!²*n!]` -/
def P16097426105071481585.Spec : Prop :=
  ∀ n, (P16097426105071481585.a n : ℤ) = A061719 n

end A061719

/-!
# A061720: First differences of sequence of primorials.

The programs for A061720, the canonical program `A061720.P15207056722546151889` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061720 has offset 0).

The definition of A061720 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A061720.P15207056722546151889

`A002110(n+1)-A002110(n)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A061720

/-- `A002110(n+1)-A002110(n)` -/
def P15207056722546151889.Spec : Prop :=
  ∀ n, P15207056722546151889.a n = A061720 n

theorem P15207056722546151889.correct : P15207056722546151889.Spec := by
  intro n
  simp only [A061720]

end A061720

/-! ## A061720.P7011763028952412557

`A002110(n)*A006093(n+1)`
-/

namespace A061720.P7011763028952412557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 n * A006093 (n + 1)

end

end A061720.P7011763028952412557

namespace A061720

/-- `A002110(n)*A006093(n+1)` -/
def P7011763028952412557.Spec : Prop :=
  ∀ n, P7011763028952412557.a n = A061720 n

end A061720

/-! ## A061720.P7715461885777502945

`Δ[∏[eq[n, ∏{d}[n, #]]]]`
-/

namespace A061720.P7715461885777502945
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f5 n), d

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f3 j = f4 j) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A061720.P7715461885777502945

namespace A061720

/-- `Δ[∏[eq[n, ∏{d}[n, #]]]]` -/
def P7715461885777502945.Spec : Prop :=
  ∀ n, P7715461885777502945.a n = A061720 n

end A061720

/-! ## A061720.P17318683356976816527

`Δ[∏[lt[∏{d}[n, #], n+1]]]`
-/

namespace A061720.P17318683356976816527
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f4 n), d

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f3 j < f5 j) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A061720.P17318683356976816527

namespace A061720

/-- `Δ[∏[lt[∏{d}[n, #], n+1]]]` -/
def P17318683356976816527.Spec : Prop :=
  ∀ n, P17318683356976816527.a n = A061720 n

end A061720

/-! ## A061720.P13440817827941844692

`Δ[record[∑{p}[n, #]]*a(n-1)]` with `a(0)=1`
-/

namespace A061720.P13440817827941844692
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), p

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A061720.P13440817827941844692

namespace A061720

/-- `Δ[record[∑{p}[n, #]]*a(n-1)]` -/
def P13440817827941844692.Spec : Prop :=
  ∀ n, P13440817827941844692.a n = A061720 n

end A061720

/-! ## A061720.P7226683984242487678

`Δ[∏[record[(n+1)*∏{p}[n+1, #/(n+1)]]]]`
-/

namespace A061720.P7226683984242487678
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * (∏ p ∈ Nat.primeFactors (f4 n), (p : ℚ) / (n + 1 : ℚ))

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A061720.P7226683984242487678

namespace A061720

/-- `Δ[∏[record[(n+1)*∏{p}[n+1, #/(n+1)]]]]` -/
def P7226683984242487678.Spec : Prop :=
  ∀ n, P7226683984242487678.a n = (A061720 n : ℚ)

end A061720

/-! ## A061720.P10041897160027334512

`Δ[A002110(n)]`
-/

namespace A061720.P10041897160027334512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A061720.P10041897160027334512

namespace A061720

/-- `Δ[A002110(n)]` -/
def P10041897160027334512.Spec : Prop :=
  ∀ n, P10041897160027334512.a n = A061720 n

/-- Found by the tactic `unfold`. -/
theorem P10041897160027334512.correct : P10041897160027334512.Spec := by
  intro n
  simp only [A061720, Nat.add_sub_cancel, A061720.P10041897160027334512.f1, A061720.P10041897160027334512.a, A061720.P15207056722546151889.a, SequenceMachineLib.memo_apply]

end A061720

/-! ## A061720.P12997550779730531896

`Δ[A006862(n)]`
-/

namespace A061720.P12997550779730531896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006862 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A061720.P12997550779730531896

namespace A061720

/-- `Δ[A006862(n)]` -/
def P12997550779730531896.Spec : Prop :=
  ∀ n, P12997550779730531896.a n = A061720 n

/-- Found by the tactic `unfold_references`. -/
theorem P12997550779730531896.correct : P12997550779730531896.Spec := by
  intro n
  simp only [A061720, Nat.add_sub_cancel, A061720.P12997550779730531896.f1, A061720.P12997550779730531896.a, A061720.P15207056722546151889.a, A002110, A002110.P13704446489392701398.a, A006862, A006862.P2963727191997132236.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A061720

/-! ## A061720.P11934588203302186101

`Δ[A096334(∑[n])]`
-/

namespace A061720.P11934588203302186101
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096334 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A061720.P11934588203302186101

namespace A061720

/-- `Δ[A096334(∑[n])]` -/
def P11934588203302186101.Spec : Prop :=
  ∀ n, P11934588203302186101.a n = A061720 n

end A061720

/-! ## A061720.P16490691249609179014

`Δ[A121281(∑[n])]`
-/

namespace A061720.P16490691249609179014
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121281 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A061720.P16490691249609179014

namespace A061720

/-- `Δ[A121281(∑[n])]` -/
def P16490691249609179014.Spec : Prop :=
  ∀ n, P16490691249609179014.a n = A061720 n

end A061720

/-!
# A061722: a(n) = 10*n^2 + 7.

The programs for A061722, the canonical program `A061722.P13309740242087995941` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061722 has offset 0).

The definition of A061722 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10*n²+7` (program `A061722.P13309740242087995941`, by `A061722.P13309740242087995941.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A061722.P13309740242087995941

`10*n²+7`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A061722

/-- `10*n²+7` -/
def P13309740242087995941.Spec : Prop :=
  ∀ n, (P13309740242087995941.a n : ℤ) = A061722 n

theorem P13309740242087995941.correct : P13309740242087995941.Spec := by
  intro n
  simp only [A061722]

end A061722

/-! ## A061722.P3768043498786885615

`ogf((7-4x+17x^2)/(1-3x+3x^2-x^3))`
-/

namespace A061722.P3768043498786885615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, -4, 17] [1, -3, 3, -1] n

end

end A061722.P3768043498786885615

namespace A061722

/-- `ogf((7-4x+17x^2)/(1-3x+3x^2-x^3))` -/
def P3768043498786885615.Spec : Prop :=
  ∀ n, P3768043498786885615.a n = A061722 n

/-- Found by the tactic `generating_function`. -/
theorem P3768043498786885615.correct : P3768043498786885615.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A061722, Nat.add_sub_cancel, A061722.P3768043498786885615.a, A061722.P13309740242087995941.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A061722

/-! ## A061722.P7458609258208801673

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=7, a(1)=17, a(2)=47`
-/

namespace A061722.P7458609258208801673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7, 17, 47] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A061722.P7458609258208801673

namespace A061722

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P7458609258208801673.Spec : Prop :=
  ∀ n, P7458609258208801673.a n = A061722 n

/-- Found by the tactic `recursion_induction`. -/
theorem P7458609258208801673.correct : P7458609258208801673.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A061722, Nat.add_sub_cancel, A061722.P7458609258208801673.a, A061722.P13309740242087995941.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A061722, Nat.add_sub_cancel, A061722.P7458609258208801673.a, A061722.P13309740242087995941.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A061722

/-! ## A061722.P13682278247331949238

`ceil(10*(n²-cos(4)))`
-/

namespace A061722.P13682278247331949238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈10 * ((n ^ 2 : ℝ) - Real.cos (4 : ℝ))⌉

end

end A061722.P13682278247331949238

namespace A061722

/-- `ceil(10*(n²-cos(4)))` -/
def P13682278247331949238.Spec : Prop :=
  ∀ n, P13682278247331949238.a n = A061722 n

end A061722

/-! ## A061722.P15428883135770155868

`floor(10*(n²-sin(4)))`
-/

namespace A061722.P15428883135770155868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊10 * ((n ^ 2 : ℝ) - Real.sin (4 : ℝ))⌋

end

end A061722.P15428883135770155868

namespace A061722

/-- `floor(10*(n²-sin(4)))` -/
def P15428883135770155868.Spec : Prop :=
  ∀ n, P15428883135770155868.a n = A061722 n

end A061722

/-! ## A061722.P7968518213316594704

`∑[20+a(n-1)]` with `a(0)=7, a(1)=10`
-/

namespace A061722.P7968518213316594704
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [7, 10] fun n f1 =>
  20 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061722.P7968518213316594704

namespace A061722

/-- `∑[20+a(n-1)]` -/
def P7968518213316594704.Spec : Prop :=
  ∀ n, (P7968518213316594704.a n : ℤ) = A061722 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7968518213316594704.correct : P7968518213316594704.Spec := by
  sequence_tactic Tactics.keepers_merged [A061722] [A061722.P7968518213316594704.f1, A061722.P7968518213316594704.a, A061722.P13309740242087995941.a] []

end A061722

/-! ## A061722.P7918364782047361772

`17-∑[a(n-1)-20]` with `a(0)=10`
-/

namespace A061722.P7918364782047361772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [10] fun n f1 =>
  f1 (n - 1) - 20

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  17 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061722.P7918364782047361772

namespace A061722

/-- `17-∑[a(n-1)-20]` -/
def P7918364782047361772.Spec : Prop :=
  ∀ n, P7918364782047361772.a n = A061722 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7918364782047361772.correct : P7918364782047361772.Spec := by
  sequence_tactic Tactics.keepers_merged [A061722] [A061722.P7918364782047361772.f1, A061722.P7918364782047361772.a, A061722.P13309740242087995941.a] []

end A061722

/-! ## A061722.P10023253402990918230

`or(1, A005901(n)+5)`
-/

namespace A061722.P10023253402990918230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A005901 n + 5)

end

end A061722.P10023253402990918230

namespace A061722

/-- `or(1, A005901(n)+5)` -/
def P10023253402990918230.Spec : Prop :=
  ∀ n, P10023253402990918230.a n = A061722 n

end A061722

/-! ## A061722.P13581151114243562825

`xor(1, A033583(n)+6)`
-/

namespace A061722.P13581151114243562825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A033583 n + 6)

end

end A061722.P13581151114243562825

namespace A061722

/-- `xor(1, A033583(n)+6)` -/
def P13581151114243562825.Spec : Prop :=
  ∀ n, P13581151114243562825.a n = A061722 n

end A061722

/-! ## A061722.P5519781400681871269

`sqrt(A017354(n²))`
-/

namespace A061722.P5519781400681871269
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A017354 (n ^ 2) : ℝ)

end

end A061722.P5519781400681871269

namespace A061722

/-- `sqrt(A017354(n²))` -/
def P5519781400681871269.Spec : Prop :=
  ∀ n, P5519781400681871269.a n = (A061722 n : ℝ)

end A061722

/-! ## A061722.P8211727031653419600

`sqrt(sqrt(A017356(n²)))`
-/

namespace A061722.P8211727031653419600
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Real.sqrt (A017356 (n ^ 2) : ℝ))

end

end A061722.P8211727031653419600

namespace A061722

/-- `sqrt(sqrt(A017356(n²)))` -/
def P8211727031653419600.Spec : Prop :=
  ∀ n, P8211727031653419600.a n = (A061722 n : ℝ)

end A061722

/-! ## A061722.P14026732629128893337

`sqrt(sqrt(sqrt(A017360(n²))))`
-/

namespace A061722.P14026732629128893337
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Real.sqrt (Real.sqrt (A017360 (n ^ 2) : ℝ)))

end

end A061722.P14026732629128893337

namespace A061722

/-- `sqrt(sqrt(sqrt(A017360(n²))))` -/
def P14026732629128893337.Spec : Prop :=
  ∀ n, P14026732629128893337.a n = (A061722 n : ℝ)

end A061722

/-! ## A061722.P5956565789639720535

`A017353(n²)`
-/

namespace A061722.P5956565789639720535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017353 (n ^ 2)

end

end A061722.P5956565789639720535

namespace A061722

/-- `A017353(n²)` -/
def P5956565789639720535.Spec : Prop :=
  ∀ n, P5956565789639720535.a n = A061722 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P5956565789639720535.correct : P5956565789639720535.Spec := by
  sequence_tactic Tactics.offset_window_closers [A061722] [A061722.P5956565789639720535.a, A061722.P13309740242087995941.a] []

end A061722

/-! ## A061722.P5754688443314664392

`A160912(n²+2)`
-/

namespace A061722.P5754688443314664392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160912 (n ^ 2 + 2)

end

end A061722.P5754688443314664392

namespace A061722

/-- `A160912(n²+2)` -/
def P5754688443314664392.Spec : Prop :=
  ∀ n, P5754688443314664392.a n = A061722 n

end A061722

/-! ## A061722.P5903292996728914014

`or(1, A008592(n²)+6)`
-/

namespace A061722.P5903292996728914014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A008592 (n ^ 2) + 6)

end

end A061722.P5903292996728914014

namespace A061722

/-- `or(1, A008592(n²)+6)` -/
def P5903292996728914014.Spec : Prop :=
  ∀ n, P5903292996728914014.a n = A061722 n

end A061722

/-! ## A061722.P1375391003377439763

`abs(3-A008592(n²+1))`
-/

namespace A061722.P1375391003377439763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |3 - A008592 (n ^ 2 + 1)|

end

end A061722.P1375391003377439763

namespace A061722

/-- `abs(3-A008592(n²+1))` -/
def P1375391003377439763.Spec : Prop :=
  ∀ n, P1375391003377439763.a n = A061722 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1375391003377439763.correct : P1375391003377439763.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061722] [A061722.P1375391003377439763.a, A061722.P13309740242087995941.a] [A008592, A008592.P4981059802862696142.a]

end A061722

/-!
# A061723: Floor of arithmetic-geometric mean of n and 2*n - 1.

The programs for A061723, there is no canonical definition to state claims against.
-/

/-! ## A061723.P12772541380753292707

`A259361(∑[A315538(A057353(n))])`
-/

namespace A061723.P12772541380753292707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A315538 (A057353 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A061723.P12772541380753292707

/-! ## A061723.P8521540239376591762

`A000196(∑[A001951(3*(n+1))]-A001951(5*n+3))`
-/

namespace A061723.P8521540239376591762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001951 (3 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (∑ j ∈ Finset.range (n + 1), f1 j - A001951 (5 * n + 3)).toNat

end

end A061723.P8521540239376591762

/-! ## A061723.P10156575957093260972

`A095861(A038709(n)+A005899(n))`
-/

namespace A061723.P10156575957093260972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095861 (A038709 n + A005899 n).toNat

end

end A061723.P10156575957093260972

/-!
# A061725: a(n) = p^2 + 2 where p is the n-th prime.

The programs for A061725, the canonical program `A061725.P7248628641150990420` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061725 has offset 1).

The definition of A061725 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A061725.P7248628641150990420

`A000040(n+1)²+2`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A061725

/-- `A000040(n+1)²+2` -/
def P7248628641150990420.Spec : Prop :=
  ∀ n, P7248628641150990420.a n = A061725 (n + 1)

theorem P7248628641150990420.correct : P7248628641150990420.Spec := by
  intro n
  simp only [A061725, Nat.add_sub_cancel]

end A061725

/-! ## A061725.P6984794783184823606

`A066872(1+n)+1`
-/

namespace A061725.P6984794783184823606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066872 (1 + n) + 1

end

end A061725.P6984794783184823606

namespace A061725

/-- `A066872(1+n)+1` -/
def P6984794783184823606.Spec : Prop :=
  ∀ n, P6984794783184823606.a n = A061725 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6984794783184823606.correct : P6984794783184823606.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061725] [A061725.P6984794783184823606.a, A061725.P7248628641150990420.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A066872, A066872.P16166098773502812344.a]

end A061725

/-! ## A061725.P231264768895016875

`A001248(1+n)+2`
-/

namespace A061725.P231264768895016875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (1 + n) + 2

end

end A061725.P231264768895016875

namespace A061725

/-- `A001248(1+n)+2` -/
def P231264768895016875.Spec : Prop :=
  ∀ n, P231264768895016875.a n = A061725 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P231264768895016875.correct : P231264768895016875.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061725] [A061725.P231264768895016875.a, A061725.P7248628641150990420.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a]

end A061725

/-! ## A061725.P11796708790361236330

`A084920(1+n)+3`
-/

namespace A061725.P11796708790361236330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084920 (1 + n) + 3

end

end A061725.P11796708790361236330

namespace A061725

/-- `A084920(1+n)+3` -/
def P11796708790361236330.Spec : Prop :=
  ∀ n, P11796708790361236330.a n = A061725 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11796708790361236330.correct : P11796708790361236330.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061725] [A061725.P11796708790361236330.a, A061725.P7248628641150990420.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A084920, A084920.P13392903182497119137.a]

end A061725

/-! ## A061725.P11219481882060283341

`A287922(n+1)-2`
-/

namespace A061725.P11219481882060283341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287922 (n + 1) - 2

end

end A061725.P11219481882060283341

namespace A061725

/-- `A287922(n+1)-2` -/
def P11219481882060283341.Spec : Prop :=
  ∀ n, P11219481882060283341.a n = A061725 (n + 1)

end A061725

/-! ## A061725.P13792583876111648040

`A049001(n+1)+4`
-/

namespace A061725.P13792583876111648040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049001 (n + 1) + 4

end

end A061725.P13792583876111648040

namespace A061725

/-- `A049001(n+1)+4` -/
def P13792583876111648040.Spec : Prop :=
  ∀ n, P13792583876111648040.a n = A061725 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13792583876111648040.correct : P13792583876111648040.Spec := by
  intro n
  simp only [A061725, Nat.add_sub_cancel, A061725.P13792583876111648040.a, A061725.P7248628641150990420.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A049001, A049001.P8777299766092042792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A061725

/-! ## A061725.P5774614997999517199

`A182200(n+1)+5`
-/

namespace A061725.P5774614997999517199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182200 (n + 1) + 5

end

end A061725.P5774614997999517199

namespace A061725

/-- `A182200(n+1)+5` -/
def P5774614997999517199.Spec : Prop :=
  ∀ n, P5774614997999517199.a n = A061725 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5774614997999517199.correct : P5774614997999517199.Spec := by
  intro n
  simp only [A061725, Nat.add_sub_cancel, A061725.P5774614997999517199.a, A061725.P7248628641150990420.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A182200, A182200.P11759421930425352337.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A061725

/-! ## A061725.P14961983137285252002

`A166010(n+1)+6`
-/

namespace A061725.P14961983137285252002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166010 (n + 1) + 6

end

end A061725.P14961983137285252002

namespace A061725

/-- `A166010(n+1)+6` -/
def P14961983137285252002.Spec : Prop :=
  ∀ n, P14961983137285252002.a n = A061725 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14961983137285252002.correct : P14961983137285252002.Spec := by
  intro n
  simp only [A061725, Nat.add_sub_cancel, A061725.P14961983137285252002.a, A061725.P7248628641150990420.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A166010, A166010.P2375559703123786713.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A061725

/-! ## A061725.P9225768995182229308

`A153480(n)/2+4`
-/

namespace A061725.P9225768995182229308
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153480 n : ℚ) / 2 + 4

end

end A061725.P9225768995182229308

namespace A061725

/-- `A153480(n)/2+4` -/
def P9225768995182229308.Spec : Prop :=
  ∀ n, P9225768995182229308.a n = (A061725 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P9225768995182229308.correct : P9225768995182229308.Spec := by
  intro n
  simp only [A061725, Nat.add_sub_cancel, A061725.P9225768995182229308.a, A061725.P7248628641150990420.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A153480, A153480.P7601742437354690742.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A061725

/-! ## A061725.P6650028197349611714

`Δ[A007504(n)]²+2`
-/

namespace A061725.P6650028197349611714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2 + 2

end

end A061725.P6650028197349611714

namespace A061725

/-- `Δ[A007504(n)]²+2` -/
def P6650028197349611714.Spec : Prop :=
  ∀ n, P6650028197349611714.a n = A061725 (n + 1)

end A061725

/-! ## A061725.P12566170888046982497

`Δ[A008348(n)]²+2`
-/

namespace A061725.P12566170888046982497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008348 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2 + 2

end

end A061725.P12566170888046982497

namespace A061725

/-- `Δ[A008348(n)]²+2` -/
def P12566170888046982497.Spec : Prop :=
  ∀ n, P12566170888046982497.a n = A061725 (n + 1)

end A061725

/-! ## A061725.P10107749735167699828

`Δ[A022837(n)]²+2`
-/

namespace A061725.P10107749735167699828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022837 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2 + 2

end

end A061725.P10107749735167699828

namespace A061725

/-- `Δ[A022837(n)]²+2` -/
def P10107749735167699828.Spec : Prop :=
  ∀ n, P10107749735167699828.a n = A061725 (n + 1)

end A061725

/-! ## A061725.P7450740892713033792

`Δ[A064365(n)]²+2`
-/

namespace A061725.P7450740892713033792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064365 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2 + 2

end

end A061725.P7450740892713033792

namespace A061725

/-- `Δ[A064365(n)]²+2` -/
def P7450740892713033792.Spec : Prop :=
  ∀ n, P7450740892713033792.a n = A061725 (n + 1)

end A061725

/-! ## A061725.P458465117217258771

`Δ[A117128(n)]²+2`
-/

namespace A061725.P458465117217258771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117128 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2 + 2

end

end A061725.P458465117217258771

namespace A061725

/-- `Δ[A117128(n)]²+2` -/
def P458465117217258771.Spec : Prop :=
  ∀ n, P458465117217258771.a n = A061725 (n + 1)

end A061725

/-! ## A061725.P8422785562444308125

`Δ[A309222(n)]²+2`
-/

namespace A061725.P8422785562444308125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309222 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2 + 2

end

end A061725.P8422785562444308125

namespace A061725

/-- `Δ[A309222(n)]²+2` -/
def P8422785562444308125.Spec : Prop :=
  ∀ n, P8422785562444308125.a n = A061725 (n + 1)

end A061725

/-! ## A061725.P428514843875772947

`A079704(n+1)/2+2`
-/

namespace A061725.P428514843875772947
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A079704 (n + 1) : ℚ) / 2 + 2

end

end A061725.P428514843875772947

namespace A061725

/-- `A079704(n+1)/2+2` -/
def P428514843875772947.Spec : Prop :=
  ∀ n, P428514843875772947.a n = (A061725 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P428514843875772947.correct : P428514843875772947.Spec := by
  intro n
  simp only [A061725, Nat.add_sub_cancel, A061725.P428514843875772947.a, A061725.P7248628641150990420.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A079704, A079704.P2518524558801344655.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A061725

/-! ## A061725.P12444354789191901697

`A079705(n+1)/3+2`
-/

namespace A061725.P12444354789191901697
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A079705 (n + 1) : ℚ) / 3 + 2

end

end A061725.P12444354789191901697

namespace A061725

/-- `A079705(n+1)/3+2` -/
def P12444354789191901697.Spec : Prop :=
  ∀ n, P12444354789191901697.a n = (A061725 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12444354789191901697.correct : P12444354789191901697.Spec := by
  intro n
  simp only [A061725, Nat.add_sub_cancel, A061725.P12444354789191901697.a, A061725.P7248628641150990420.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A079705, A079705.P5346247359754052354.a, A001248, A001248.P16278241061688229202.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A061725

/-! ## A061725.P13368857707458053276

`A069262(n+1)/4+2`
-/

namespace A061725.P13368857707458053276
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A069262 (n + 1) : ℚ) / 4 + 2

end

end A061725.P13368857707458053276

namespace A061725

/-- `A069262(n+1)/4+2` -/
def P13368857707458053276.Spec : Prop :=
  ∀ n, P13368857707458053276.a n = (A061725 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P13368857707458053276.correct : P13368857707458053276.Spec := by
  intro n
  simp only [A061725, Nat.add_sub_cancel, A061725.P13368857707458053276.a, A061725.P7248628641150990420.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A069262, A069262.P1637468412186767431.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A061725

/-! ## A061725.P6677118898178086655

`(A179262(n+1)+5)/2`
-/

namespace A061725.P6677118898178086655
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A179262 (n + 1) + 5 : ℚ) / 2

end

end A061725.P6677118898178086655

namespace A061725

/-- `(A179262(n+1)+5)/2` -/
def P6677118898178086655.Spec : Prop :=
  ∀ n, P6677118898178086655.a n = (A061725 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P6677118898178086655.correct : P6677118898178086655.Spec := by
  intro n
  simp only [A061725, Nat.add_sub_cancel, A061725.P6677118898178086655.a, A061725.P7248628641150990420.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A179262, A179262.P11823652442846910111.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A061725

/-! ## A061725.P9602164311087833762

`A182174(n+1)+n+3`
-/

namespace A061725.P9602164311087833762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182174 (n + 1) + (n + 3 : ℤ)

end

end A061725.P9602164311087833762

namespace A061725

/-- `A182174(n+1)+n+3` -/
def P9602164311087833762.Spec : Prop :=
  ∀ n, P9602164311087833762.a n = A061725 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9602164311087833762.correct : P9602164311087833762.Spec := by
  intro n
  simp only [A061725, Nat.add_sub_cancel, A061725.P9602164311087833762.a, A061725.P7248628641150990420.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A182174, A182174.P16448291357391898493.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A061725

/-!
# A061726: If n-th triangular number (A000217(n)) is odd, multiply it by 4; if even, multiply it by 5.

The programs for A061726, the canonical program `A061726.P16219598535850699380` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061726 has offset 1).

The definition of A061726 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A061726.P16219598535850699380

`ogf((4+18x^2-8x^3+18x^4+4x^6)/(1-3x+6x^2-10x^3+12x^4-12x^5+10x^6-6x^7+3x^8-x^9))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A061726

/-- `ogf((4+18x^2-8x^3+18x^4+4x^6)/(1-3x+6x^2-10x^3+12x^4-12x^5+10x^6-6x^7+3x^8-x^9))` -/
def P16219598535850699380.Spec : Prop :=
  ∀ n, P16219598535850699380.a n = A061726 (n + 1)

theorem P16219598535850699380.correct : P16219598535850699380.Spec := by
  intro n
  simp only [A061726, Nat.add_sub_cancel]

end A061726

/-! ## A061726.P9246901060818929905

`(gcd(2, ∑[n+1])+3)*∑[n+1]`
-/

namespace A061726.P9246901060818929905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 (∑ j ∈ Finset.range (n + 1), f1 j) + 3) * (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A061726.P9246901060818929905

namespace A061726

/-- `(gcd(2, ∑[n+1])+3)*∑[n+1]` -/
def P9246901060818929905.Spec : Prop :=
  ∀ n, (P9246901060818929905.a n : ℤ) = A061726 (n + 1)

end A061726

/-! ## A061726.P2767049360262072386

`(5-∑[n+1]%2)*∑[n+1]`
-/

namespace A061726.P2767049360262072386
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 - (((∑ j ∈ Finset.range (n + 1), f1 j) % 2 : ℕ) : ℤ)) * ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A061726.P2767049360262072386

namespace A061726

/-- `(5-∑[n+1]%2)*∑[n+1]` -/
def P2767049360262072386.Spec : Prop :=
  ∀ n, P2767049360262072386.a n = A061726 (n + 1)

end A061726

/-! ## A061726.P9119880401152891598

`(5-char[A042948(n)])*∑[n+1]`
-/

namespace A061726.P9119880401152891598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042948 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)) * ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A061726.P9119880401152891598

namespace A061726

/-- `(5-char[A042948(n)])*∑[n+1]` -/
def P9119880401152891598.Spec : Prop :=
  ∀ n, P9119880401152891598.a n = A061726 (n + 1)

end A061726

/-! ## A061726.P12679540158853566856

`(Δ[A047237(n+1)]+3)*∑[n+1]`
-/

namespace A061726.P12679540158853566856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047237 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n + 3) * ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A061726.P12679540158853566856

namespace A061726

/-- `(Δ[A047237(n+1)]+3)*∑[n+1]` -/
def P12679540158853566856.Spec : Prop :=
  ∀ n, P12679540158853566856.a n = A061726 (n + 1)

end A061726

/-! ## A061726.P14793951591701726525

`(Δ[A004524(n)]+4)*∑[n+1]`
-/

namespace A061726.P14793951591701726525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n + 4) * ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A061726.P14793951591701726525

namespace A061726

/-- `(Δ[A004524(n)]+4)*∑[n+1]` -/
def P14793951591701726525.Spec : Prop :=
  ∀ n, P14793951591701726525.a n = A061726 (n + 1)

end A061726

/-! ## A061726.P11306841233346202908

`A028896(n+1)-lcm(2, ∑[n+1])`
-/

namespace A061726.P11306841233346202908
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028896 (n + 1) - (Nat.lcm 2 (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ)

end

end A061726.P11306841233346202908

namespace A061726

/-- `A028896(n+1)-lcm(2, ∑[n+1])` -/
def P11306841233346202908.Spec : Prop :=
  ∀ n, P11306841233346202908.a n = A061726 (n + 1)

end A061726

/-! ## A061726.P2893004877283371789

`A000217(n+1)+A257942(n)+A002378(n+1)`
-/

namespace A061726.P2893004877283371789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) + (A257942 n + A002378 (n + 1))

end

end A061726.P2893004877283371789

namespace A061726

/-- `A000217(n+1)+A257942(n)+A002378(n+1)` -/
def P2893004877283371789.Spec : Prop :=
  ∀ n, P2893004877283371789.a n = A061726 (n + 1)

end A061726

/-! ## A061726.P11951860037581562732

`A061727(2*(n+1))`
-/

namespace A061726.P11951860037581562732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061727 (2 * (n + 1))

end

end A061726.P11951860037581562732

namespace A061726

/-- `A061727(2*(n+1))` -/
def P11951860037581562732.Spec : Prop :=
  ∀ n, P11951860037581562732.a n = A061726 (n + 1)

end A061726

/-! ## A061726.P8194850689156845462

`2*A184418(∑[n+1])`
-/

namespace A061726.P8194850689156845462
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A184418 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A061726.P8194850689156845462

namespace A061726

/-- `2*A184418(∑[n+1])` -/
def P8194850689156845462.Spec : Prop :=
  ∀ n, P8194850689156845462.a n = A061726 (n + 1)

end A061726

/-!
# A061727: A000217 interleaved with A061726.

The programs for A061727, there is no canonical definition to state claims against.
-/

/-! ## A061727.P361388225511672138

`A008805(n)*A181935(Δ[n^4])`
-/

namespace A061727.P361388225511672138
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008805 n * A181935 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A061727.P361388225511672138

/-!
# A061728: Start with (a, b) = (2, 4). The next pair (a', b') is ((b + 1) mod 10, (a + 1) mod 10) where (a, b) is the previous pair.

The programs for A061728, the canonical program `A061728.P1652190232924709544` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061728 has offset 1).

The definition of A061728 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A061728.P1652190232924709544

`(2*floor((n+1)/4)+floor(3*(n+1)%4/2)+1)%10`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A061728

/-- `(2*floor((n+1)/4)+floor(3*(n+1)%4/2)+1)%10` -/
def P1652190232924709544.Spec : Prop :=
  ∀ n, P1652190232924709544.a n = A061728 (n + 1)

theorem P1652190232924709544.correct : P1652190232924709544.Spec := by
  intro n
  simp only [A061728, Nat.add_sub_cancel]

end A061728

/-!
# A061729: Start with 0; to get next term reverse digits and add 1 to each digit (9's get replaced by 10's).

The programs for A061729, there is no canonical definition to state claims against.
-/

/-! ## A061729.P17725089663578471858

`∩[A164836(n+1), A292439(n+1)]`
-/

namespace A061729.P17725089663578471858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164836 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292439 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A061729.P17725089663578471858

/-! ## A061729.P5965910725362682189

`eq[A019430(A070565(n)), A151950(n)]`
-/

namespace A061729.P5965910725362682189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019430 (A070565 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151950 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061729.P5965910725362682189

/-! ## A061729.P16171035937592910428

`eq[A062157(A054899(n)), A151950(n)]`
-/

namespace A061729.P16171035937592910428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 (A054899 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151950 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061729.P16171035937592910428

/-! ## A061729.P15759431935363518302

`eq[A062157(A059995(n)), A151950(n)]`
-/

namespace A061729.P15759431935363518302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 (A059995 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151950 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061729.P15759431935363518302

/-! ## A061729.P2659401615472060306

`eq[A062157(A066568(n)), A151950(n)]`
-/

namespace A061729.P2659401615472060306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 (A066568 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151950 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061729.P2659401615472060306

/-!
# A061742: a(n) is the square of the product of first n primes.

The programs for A061742, the canonical program `A061742.P8748788255353752073` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061742 has offset 0).

The definition of A061742 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A061742.P8748788255353752073

`A000040(n)²*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A061742

/-- `A000040(n)²*a(n-1)` -/
def P8748788255353752073.Spec : Prop :=
  ∀ n, P8748788255353752073.a n = A061742 n

theorem P8748788255353752073.correct : P8748788255353752073.Spec := by
  intro n
  simp only [A061742]

end A061742

/-! ## A061742.P8710453384343311772

`∏[eq[n, ∏{d}[n, #]]]²`
-/

namespace A061742.P8710453384343311772
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f4 n), d

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A061742.P8710453384343311772

namespace A061742

/-- `∏[eq[n, ∏{d}[n, #]]]²` -/
def P8710453384343311772.Spec : Prop :=
  ∀ n, (P8710453384343311772.a n : ℤ) = A061742 n

end A061742

/-! ## A061742.P5976758151131981623

`∏[eq[n, ∏{d}[n, #]]]^2`
-/

namespace A061742.P5976758151131981623
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f4 n), d

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A061742.P5976758151131981623

namespace A061742

/-- `∏[eq[n, ∏{d}[n, #]]]^2` -/
def P5976758151131981623.Spec : Prop :=
  ∀ n, (P5976758151131981623.a n : ℤ) = A061742 n

end A061742

/-! ## A061742.P9055290778224318416

`∏[∏{d}[record[∑{p}[n, #]], #]²]`
-/

namespace A061742.P9055290778224318416
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f4 n), p

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ d ∈ Nat.divisors (f2 n), d) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A061742.P9055290778224318416

namespace A061742

/-- `∏[∏{d}[record[∑{p}[n, #]], #]²]` -/
def P9055290778224318416.Spec : Prop :=
  ∀ n, (P9055290778224318416.a n : ℤ) = A061742 n

end A061742

/-! ## A061742.P1446394002552006686

`∏[lt[∑{d}[n, #-1], n]²]`
-/

namespace A061742.P1446394002552006686
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), ((d : ℤ) - 1)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f4 j : ℤ)) n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A061742.P1446394002552006686

namespace A061742

/-- `∏[lt[∑{d}[n, #-1], n]²]` -/
def P1446394002552006686.Spec : Prop :=
  ∀ n, (P1446394002552006686.a n : ℤ) = A061742 n

end A061742

/-!
# A061743: Numbers k such that k! is divisible by (k+1)^2.

The programs for A061743, the canonical program `A061743.P7478007087588602543` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061743 has offset 1).

The definition of A061743 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A264828, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A061743.P7478007087588602543

`A264828(n+4)-1`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A061743

/-- `A264828(n+4)-1` -/
def P7478007087588602543.Spec : Prop :=
  ∀ n, P7478007087588602543.a n = A061743 (n + 1)

theorem P7478007087588602543.correct : P7478007087588602543.Spec := by
  intro n
  simp only [A061743, Nat.add_sub_cancel]

end A061743

/-! ## A061743.P1202207120679759997

`A061837(1+n)+1`
-/

namespace A061743.P1202207120679759997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061837 (1 + n) + 1

end

end A061743.P1202207120679759997

namespace A061743

/-- `A061837(1+n)+1` -/
def P1202207120679759997.Spec : Prop :=
  ∀ n, P1202207120679759997.a n = A061743 (n + 1)

end A061743

/-! ## A061743.P5996509679303937350

`lt[2, A319700(n+1)]`
-/

namespace A061743.P5996509679303937350
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319700 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A061743.P5996509679303937350

namespace A061743

/-- `lt[2, A319700(n+1)]` -/
def P5996509679303937350.Spec : Prop :=
  ∀ n, (P5996509679303937350.a n : ℤ) = A061743 (n + 1)

end A061743

/-! ## A061743.P4604613461008069322

`lt[3, A319699(n+1)]`
-/

namespace A061743.P4604613461008069322
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319699 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A061743.P4604613461008069322

namespace A061743

/-- `lt[3, A319699(n+1)]` -/
def P4604613461008069322.Spec : Prop :=
  ∀ n, (P4604613461008069322.a n : ℤ) = A061743 (n + 1)

end A061743

/-! ## A061743.P4126027299856315021

`lt[4, A319703(n+1)]`
-/

namespace A061743.P4126027299856315021
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319703 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A061743.P4126027299856315021

namespace A061743

/-- `lt[4, A319703(n+1)]` -/
def P4126027299856315021.Spec : Prop :=
  ∀ n, (P4126027299856315021.a n : ℤ) = A061743 (n + 1)

end A061743

/-! ## A061743.P12086391830294582824

`lt[7, A319347(n+1)]`
-/

namespace A061743.P12086391830294582824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319347 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A061743.P12086391830294582824

namespace A061743

/-- `lt[7, A319347(n+1)]` -/
def P12086391830294582824.Spec : Prop :=
  ∀ n, (P12086391830294582824.a n : ℤ) = A061743 (n + 1)

end A061743

/-! ## A061743.P17911992925824579932

`lt[2, A296955(n+1)-2]`
-/

namespace A061743.P17911992925824579932
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296955 (n + 1) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A061743.P17911992925824579932

namespace A061743

/-- `lt[2, A296955(n+1)-2]` -/
def P17911992925824579932.Spec : Prop :=
  ∀ n, (P17911992925824579932.a n : ℤ) = A061743 (n + 1)

end A061743

/-! ## A061743.P1185934403345248641

`lt[2*A006530(n+1)+3, n]`
-/

namespace A061743.P1185934403345248641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006530 (n + 1) + 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A061743.P1185934403345248641

namespace A061743

/-- `lt[2*A006530(n+1)+3, n]` -/
def P1185934403345248641.Spec : Prop :=
  ∀ n, (P1185934403345248641.a n : ℤ) = A061743 (n + 1)

end A061743

/-! ## A061743.P1893248572567893656

`lt[2, (n-2)/A006530(n+2)]+1`
-/

namespace A061743.P1893248572567893656
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 2 : ℚ) / (A006530 (n + 2) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n + 1

end

end A061743.P1893248572567893656

namespace A061743

/-- `lt[2, (n-2)/A006530(n+2)]+1` -/
def P1893248572567893656.Spec : Prop :=
  ∀ n, (P1893248572567893656.a n : ℤ) = A061743 (n + 1)

end A061743

/-! ## A061743.P6128130444724568983

`lt[1, A072480(A072480(n+1))]`
-/

namespace A061743.P6128130444724568983
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072480 (A072480 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A061743.P6128130444724568983

namespace A061743

/-- `lt[1, A072480(A072480(n+1))]` -/
def P6128130444724568983.Spec : Prop :=
  ∀ n, (P6128130444724568983.a n : ℤ) = A061743 (n + 1)

end A061743

/-! ## A061743.P13131005574015843609

`lt[A155085(A006530(n+1))+2, n]`
-/

namespace A061743.P13131005574015843609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155085 (A006530 (n + 1)).toNat + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A061743.P13131005574015843609

namespace A061743

/-- `lt[A155085(A006530(n+1))+2, n]` -/
def P13131005574015843609.Spec : Prop :=
  ∀ n, (P13131005574015843609.a n : ℤ) = A061743 (n + 1)

end A061743

/-! ## A061743.P17428379034123098983

`lt[A001414(n+1)+A006530(n+1), n]`
-/

namespace A061743.P17428379034123098983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (n + 1) + A006530 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A061743.P17428379034123098983

namespace A061743

/-- `lt[A001414(n+1)+A006530(n+1), n]` -/
def P17428379034123098983.Spec : Prop :=
  ∀ n, (P17428379034123098983.a n : ℤ) = A061743 (n + 1)

end A061743

/-! ## A061743.P4622829813947751333

`A254671(2+n)`
-/

namespace A061743.P4622829813947751333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254671 (2 + n)

end

end A061743.P4622829813947751333

namespace A061743

/-- `A254671(2+n)` -/
def P4622829813947751333.Spec : Prop :=
  ∀ n, P4622829813947751333.a n = A061743 (n + 1)

end A061743

/-! ## A061743.P54594485231603721

`A009188(2+n)-1`
-/

namespace A061743.P54594485231603721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009188 (2 + n) - 1

end

end A061743.P54594485231603721

namespace A061743

/-- `A009188(2+n)-1` -/
def P54594485231603721.Spec : Prop :=
  ∀ n, P54594485231603721.a n = A061743 (n + 1)

end A061743

/-! ## A061743.P1897845989816740630

`lt[2, A307828(n+1)]`
-/

namespace A061743.P1897845989816740630
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307828 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A061743.P1897845989816740630

namespace A061743

/-- `lt[2, A307828(n+1)]` -/
def P1897845989816740630.Spec : Prop :=
  ∀ n, (P1897845989816740630.a n : ℤ) = A061743 (n + 1)

end A061743

/-! ## A061743.P9582644826787485570

`A020725(A061837(n+1))`
-/

namespace A061743.P9582644826787485570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A061837 (n + 1)).toNat

end

end A061743.P9582644826787485570

namespace A061743

/-- `A020725(A061837(n+1))` -/
def P9582644826787485570.Spec : Prop :=
  ∀ n, P9582644826787485570.a n = A061743 (n + 1)

end A061743

/-! ## A061743.P18398429222457814866

`lt[A006530(n+1)+2, A049474(A049474(n))]`
-/

namespace A061743.P18398429222457814866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049474 (A049474 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A061743.P18398429222457814866

namespace A061743

/-- `lt[A006530(n+1)+2, A049474(A049474(n))]` -/
def P18398429222457814866.Spec : Prop :=
  ∀ n, (P18398429222457814866.a n : ℤ) = A061743 (n + 1)

end A061743

/-! ## A061743.P17868128908998644120

`eq[1, A301316(1+n)]`
-/

namespace A061743.P17868128908998644120
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301316 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061743.P17868128908998644120

namespace A061743

/-- `eq[1, A301316(1+n)]` -/
def P17868128908998644120.Spec : Prop :=
  ∀ n, (P17868128908998644120.a n : ℤ) = A061743 (n + 1)

end A061743

/-! ## A061743.P4274057468489611598

`lt[2, A011776(n+1)]`
-/

namespace A061743.P4274057468489611598
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A061743.P4274057468489611598

namespace A061743

/-- `lt[2, A011776(n+1)]` -/
def P4274057468489611598.Spec : Prop :=
  ∀ n, (P4274057468489611598.a n : ℤ) = A061743 (n + 1)

end A061743

/-! ## A061743.P1894834282353861557

`lt[11, A297792(n+1)]`
-/

namespace A061743.P1894834282353861557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297792 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A061743.P1894834282353861557

namespace A061743

/-- `lt[11, A297792(n+1)]` -/
def P1894834282353861557.Spec : Prop :=
  ∀ n, (P1894834282353861557.a n : ℤ) = A061743 (n + 1)

end A061743

/-!
# A061744: a(n) = (2^A000959(n)) - 1.

The programs for A061744, there is no canonical definition to state claims against.
-/

/-! ## A061744.P12493702534985230616

`2^A000959(n+1)-1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A061744.P12493702534985230616
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A000959 (n + 1) : ℤ) - 1

end

end A061744.P12493702534985230616

/-! ## A061744.P7382417021762316650

`2^sqrt(A032598(1+n))-1`
-/

namespace A061744.P7382417021762316650
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 : ℝ) ^ (Real.sqrt (A032598 (1 + n) : ℝ)) - 1

end

end A061744.P7382417021762316650

/-! ## A061744.P12236279585171642985

`2^A255545(∑[n+1])-1`
-/

namespace A061744.P12236279585171642985
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A255545 (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) - 1

end

end A061744.P12236279585171642985

/-! ## A061744.P9609623714641905317

`2^(A139269(1+n)/2)-1`
-/

namespace A061744.P9609623714641905317
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 : ℝ) ^ ((A139269 (1 + n) : ℚ) / 2 : ℝ) - 1

end

end A061744.P9609623714641905317

/-! ## A061744.P15630064666361377169

`record[∑[2^n]*A145649(n+1)]`
-/

namespace A061744.P15630064666361377169
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) * A145649 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A061744.P15630064666361377169

/-! ## A061744.P4402551178642766623

`A000225(A000959(n+1))`
-/

namespace A061744.P4402551178642766623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (A000959 (n + 1)).toNat

end

end A061744.P4402551178642766623

/-! ## A061744.P13203732087371554765

`A243071(A032605(n+1))`
-/

namespace A061744.P13203732087371554765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243071 (A032605 (n + 1)).toNat

end

end A061744.P13203732087371554765

/-! ## A061744.P6531213334181117607

`A387325(A139269(n+1))`
-/

namespace A061744.P6531213334181117607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387325 (A139269 (n + 1)).toNat

end

end A061744.P6531213334181117607

/-! ## A061744.P18054412194817135160

`A282413(A000959(n+1)-1)`
-/

namespace A061744.P18054412194817135160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282413 (A000959 (n + 1) - 1).toNat

end

end A061744.P18054412194817135160

/-!
# A061746: a(0) = 1; a(n) is obtained by incrementing each digit of a(n-1) by 7.

The programs for A061746, there is no canonical definition to state claims against.
-/

/-! ## A061746.P17157308490120243624

`A061522(gcd(7*n, (2*n)²))+1`
-/

namespace A061746.P17157308490120243624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061522 (Nat.gcd (7 * n) ((2 * n) ^ 2)) + 1

end

end A061746.P17157308490120243624

/-! ## A061746.P14406089839063620785

`A061522(A024640(n))+1`
-/

namespace A061746.P14406089839063620785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061522 (A024640 n).toNat + 1

end

end A061746.P14406089839063620785

/-! ## A061746.P3103017917475250480

`A061522(A024641(n))+1`
-/

namespace A061746.P3103017917475250480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061522 (A024641 n).toNat + 1

end

end A061746.P3103017917475250480

/-!
# A061747: a(0) = 0; a(n) is obtained by incrementing each digit of a(n-1) by 8.

The programs for A061747, there is no canonical definition to state claims against.
-/

/-! ## A061747.P1193272402511462125

`A061748(n)-1`
-/

namespace A061747.P1193272402511462125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061748 n - 1

end

end A061747.P1193272402511462125

/-! ## A061747.P18023096312901944005

`xor(1, A061748(A061511(n)))`
-/

namespace A061747.P18023096312901944005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A061748 (A061511 n).toNat)

end

end A061747.P18023096312901944005

/-! ## A061747.P8815368000236626545

`xor(1, A061748(A062399(n)))`
-/

namespace A061747.P8815368000236626545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A061748 (A062399 n).toNat)

end

end A061747.P8815368000236626545

/-! ## A061747.P4444415951772545273

`xor(1, A061748(A158699(n)))`
-/

namespace A061747.P4444415951772545273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A061748 (A158699 n).toNat)

end

end A061747.P4444415951772545273

/-! ## A061747.P16712697424250403324

`xor(abs(A033999(n)), A061748(n))`
-/

namespace A061747.P16712697424250403324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor |A033999 n| (A061748 n)

end

end A061747.P16712697424250403324

/-!
# A061748: a(0) = 1; a(n) is obtained by incrementing each digit of a(n-1) by 8.

The programs for A061748, there is no canonical definition to state claims against.
-/

/-! ## A061748.P10366470445192443107

`A061747(n)+1`
-/

namespace A061748.P10366470445192443107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061747 n + 1

end

end A061748.P10366470445192443107

/-! ## A061748.P16476739351170488065

`or(1, A061747(A061511(n)))`
-/

namespace A061748.P16476739351170488065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A061747 (A061511 n).toNat)

end

end A061748.P16476739351170488065

/-! ## A061748.P983655895392182436

`xor(1, A061747(A062399(n)))`
-/

namespace A061748.P983655895392182436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A061747 (A062399 n).toNat)

end

end A061748.P983655895392182436

/-! ## A061748.P2851965954032076848

`or(A033999(n)², A061747(n))`
-/

namespace A061748.P2851965954032076848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A033999 n ^ 2) (A061747 n)

end

end A061748.P2851965954032076848

/-! ## A061748.P752311872787411912

`xor(A065357(n)², A061747(n))`
-/

namespace A061748.P752311872787411912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A065357 n ^ 2) (A061747 n)

end

end A061748.P752311872787411912

/-!
# A061750: a(0) = 0; a(n) is obtained by incrementing each digit of a(n-1) by 9.

The programs for A061750, there is no canonical definition to state claims against.
-/

/-! ## A061750.P6552737282319439066

`Δ[A061749(n)]%A061749(n)`
-/

namespace A061750.P6552737282319439066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061749 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A061749 n)

end

end A061750.P6552737282319439066

/-! ## A061750.P8380879181005293853

`A061749(A061805(n+1))%A061749(n)`
-/

namespace A061750.P8380879181005293853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A061749 (A061805 (n + 1)).toNat) (A061749 n)

end

end A061750.P8380879181005293853

/-!
# A061751: Numbers k such that k! is divisible by (k+1)^3.

The programs for A061751, the canonical program `A061751.P7120508296049574696` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061751 has offset 1).

The definition of A061751 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A061751.P3417877869796108118

`A061838(1+n)+2`
-/

namespace A061751.P3417877869796108118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061838 (1 + n) + 2

end

end A061751.P3417877869796108118

namespace A061751

/-- `A061838(1+n)+2` -/
def P3417877869796108118.Spec : Prop :=
  ∀ n, P3417877869796108118.a n = A061751 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3417877869796108118.correct : P3417877869796108118.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061751] [A061751.P3417877869796108118.a, A061751.P7120508296049574696.a] [A061838, A061838.P10774640469110141203.a, A271345, A271345.P10207795648301136136.f1, A271345.P10207795648301136136.f2, A271345.P10207795648301136136.a, A301317, A301317.P11984798882409133037.a]

end A061751

/-! ## A061751.P7120508296049574696

`A271345(2+n)-1`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A061751

/-- `A271345(2+n)-1` -/
def P7120508296049574696.Spec : Prop :=
  ∀ n, P7120508296049574696.a n = A061751 (n + 1)

theorem P7120508296049574696.correct : P7120508296049574696.Spec := by
  intro n
  simp only [A061751, Nat.add_sub_cancel]

end A061751

/-! ## A061751.P11162225352327043846

`∑[abs(Δ[A271345(n+1)])]`
-/

namespace A061751.P11162225352327043846
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271345 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061751.P11162225352327043846

namespace A061751

/-- `∑[abs(Δ[A271345(n+1)])]` -/
def P11162225352327043846.Spec : Prop :=
  ∀ n, P11162225352327043846.a n = A061751 (n + 1)

end A061751

/-! ## A061751.P1417077878560614056

`∑[A055648(Δ[A271345(n+1)])]`
-/

namespace A061751.P1417077878560614056
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271345 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055648 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061751.P1417077878560614056

namespace A061751

/-- `∑[A055648(Δ[A271345(n+1)])]` -/
def P1417077878560614056.Spec : Prop :=
  ∀ n, P1417077878560614056.a n = A061751 (n + 1)

end A061751

/-! ## A061751.P5204198403273147068

`∑[A057846(Δ[A271345(n+1)])]`
-/

namespace A061751.P5204198403273147068
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271345 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057846 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061751.P5204198403273147068

namespace A061751

/-- `∑[A057846(Δ[A271345(n+1)])]` -/
def P5204198403273147068.Spec : Prop :=
  ∀ n, P5204198403273147068.a n = A061751 (n + 1)

end A061751

/-! ## A061751.P385781042678396364

`∑[A080197(Δ[A271345(n+1)])]`
-/

namespace A061751.P385781042678396364
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271345 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080197 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061751.P385781042678396364

namespace A061751

/-- `∑[A080197(Δ[A271345(n+1)])]` -/
def P385781042678396364.Spec : Prop :=
  ∀ n, P385781042678396364.a n = A061751 (n + 1)

end A061751

/-! ## A061751.P974349558366377695

`∑[A146288(Δ[A271345(n+1)])]+2`
-/

namespace A061751.P974349558366377695
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271345 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146288 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A061751.P974349558366377695

namespace A061751

/-- `∑[A146288(Δ[A271345(n+1)])]+2` -/
def P974349558366377695.Spec : Prop :=
  ∀ n, P974349558366377695.a n = A061751 (n + 1)

end A061751

/-! ## A061751.P4107332596052940947

`∑[A333219(Δ[A271345(n+1)])]+2`
-/

namespace A061751.P4107332596052940947
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271345 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333219 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A061751.P4107332596052940947

namespace A061751

/-- `∑[A333219(Δ[A271345(n+1)])]+2` -/
def P4107332596052940947.Spec : Prop :=
  ∀ n, P4107332596052940947.a n = A061751 (n + 1)

end A061751

/-! ## A061751.P16811750784687495631

`A009056(A061838(n+1))`
-/

namespace A061751.P16811750784687495631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009056 (A061838 (n + 1)).toNat

end

end A061751.P16811750784687495631

namespace A061751

/-- `A009056(A061838(n+1))` -/
def P16811750784687495631.Spec : Prop :=
  ∀ n, P16811750784687495631.a n = A061751 (n + 1)

end A061751

/-! ## A061751.P4393913307475745863

`eq[1, A301317(1+n)]`
-/

namespace A061751.P4393913307475745863
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301317 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061751.P4393913307475745863

namespace A061751

/-- `eq[1, A301317(1+n)]` -/
def P4393913307475745863.Spec : Prop :=
  ∀ n, (P4393913307475745863.a n : ℤ) = A061751 (n + 1)

end A061751

/-! ## A061751.P14831033873300274374

`lt[3, A011776(1+n)]`
-/

namespace A061751.P14831033873300274374
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A061751.P14831033873300274374

namespace A061751

/-- `lt[3, A011776(1+n)]` -/
def P14831033873300274374.Spec : Prop :=
  ∀ n, (P14831033873300274374.a n : ℤ) = A061751 (n + 1)

end A061751

/-! ## A061751.P11991037621630161527

`lt[A301317(n+1), n]`
-/

namespace A061751.P11991037621630161527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301317 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A061751.P11991037621630161527

namespace A061751

/-- `lt[A301317(n+1), n]` -/
def P11991037621630161527.Spec : Prop :=
  ∀ n, (P11991037621630161527.a n : ℤ) = A061751 (n + 1)

end A061751

/-! ## A061751.P1067354019497099572

`eq[1, A008461(A011776(n+1)+2)]`
-/

namespace A061751.P1067354019497099572
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008461 (A011776 (n + 1) + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061751.P1067354019497099572

namespace A061751

/-- `eq[1, A008461(A011776(n+1)+2)]` -/
def P1067354019497099572.Spec : Prop :=
  ∀ n, (P1067354019497099572.a n : ℤ) = A061751 (n + 1)

end A061751

/-! ## A061751.P16705092358049785204

`eq[1, A112667(2*A011776(n+1))]`
-/

namespace A061751.P16705092358049785204
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112667 (2 * A011776 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061751.P16705092358049785204

namespace A061751

/-- `eq[1, A112667(2*A011776(n+1))]` -/
def P16705092358049785204.Spec : Prop :=
  ∀ n, (P16705092358049785204.a n : ℤ) = A061751 (n + 1)

end A061751

/-! ## A061751.P16736646784865180474

`eq[A000038(n), A226797(A011776(n+1)+2)]`
-/

namespace A061751.P16736646784865180474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226797 (A011776 (n + 1) + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061751.P16736646784865180474

namespace A061751

/-- `eq[A000038(n), A226797(A011776(n+1)+2)]` -/
def P16736646784865180474.Spec : Prop :=
  ∀ n, (P16736646784865180474.a n : ℤ) = A061751 (n + 1)

end A061751

/-! ## A061751.P17631200847737366196

`eq[A000007(n), A045534(2*A011776(n+1))]`
-/

namespace A061751.P17631200847737366196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045534 (2 * A011776 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061751.P17631200847737366196

namespace A061751

/-- `eq[A000007(n), A045534(2*A011776(n+1))]` -/
def P17631200847737366196.Spec : Prop :=
  ∀ n, (P17631200847737366196.a n : ℤ) = A061751 (n + 1)

end A061751

/-! ## A061751.P16118746354087221561

`eq[A000038(n), A045534(2*A011776(n+1))]`
-/

namespace A061751.P16118746354087221561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045534 (2 * A011776 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061751.P16118746354087221561

namespace A061751

/-- `eq[A000038(n), A045534(2*A011776(n+1))]` -/
def P16118746354087221561.Spec : Prop :=
  ∀ n, (P16118746354087221561.a n : ℤ) = A061751 (n + 1)

end A061751

/-! ## A061751.P6497062287865939582

`A023443(A271345(n+2))`
-/

namespace A061751.P6497062287865939582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A271345 (n + 2)).toNat

end

end A061751.P6497062287865939582

namespace A061751

/-- `A023443(A271345(n+2))` -/
def P6497062287865939582.Spec : Prop :=
  ∀ n, P6497062287865939582.a n = A061751 (n + 1)

end A061751

/-!
# A061752: Positive integers k such that k! is divisible by (k+1)^4.

The programs for A061752, there is no canonical definition to state claims against.
-/

/-! ## A061752.P8424578706492082867

`lt[4, A011776(1+n)]`
-/

namespace A061752.P8424578706492082867
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A061752.P8424578706492082867

/-! ## A061752.P16784955099776377929

`lt[4, A011776(A028310(n))]-1`
-/

namespace A061752.P16784955099776377929
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ) - 1

end

end A061752.P16784955099776377929

/-! ## A061752.P14287205464148717006

`eq[1, A008461(A011776(1+n)+1)]`
-/

namespace A061752.P14287205464148717006
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008461 (A011776 (1 + n) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061752.P14287205464148717006

/-! ## A061752.P12843011083265539702

`eq[1, A112667(A011776(n+1)+2)]`
-/

namespace A061752.P12843011083265539702
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112667 (A011776 (n + 1) + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061752.P12843011083265539702

/-! ## A061752.P15933073854012672476

`eq[1, A130543(A011776(n+1)-1)]`
-/

namespace A061752.P15933073854012672476
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130543 (A011776 (n + 1) - 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061752.P15933073854012672476

/-! ## A061752.P15654203865656527550

`eq[round(2/A011776(n+1)), A000007(n)]`
-/

namespace A061752.P15654203865656527550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (2 / (A011776 (n + 1) : ℚ))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061752.P15654203865656527550

/-! ## A061752.P16013082923066766739

`eq[n, A047513(round(2/A011776(n+1))+1)+n]`
-/

namespace A061752.P16013082923066766739
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047513 (SequenceMachineLib.roundAway (2 / (A011776 (n + 1) : ℚ)) + 1).toNat + (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061752.P16013082923066766739

/-! ## A061752.P10221076400931778158

`eq[A000038(n), A226797(A011776(n+1)+1)]`
-/

namespace A061752.P10221076400931778158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226797 (A011776 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061752.P10221076400931778158

/-! ## A061752.P10965723325878097173

`lt[A310905(A002034(n+1)), A087711(n)]`
-/

namespace A061752.P10965723325878097173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A310905 (A002034 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087711 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A061752.P10965723325878097173

/-! ## A061752.P702536959145346391

`lt[A059999(n+1), A060067(n+1)]`
-/

namespace A061752.P702536959145346391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059999 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060067 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A061752.P702536959145346391

/-!
# A061753: Positive integers k such that k! is divisible by (k+1)^5.

The programs for A061753, there is no canonical definition to state claims against.
-/

/-! ## A061753.P7605200403494349190

`lt[5, A011776(1+n)]`
-/

namespace A061753.P7605200403494349190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A061753.P7605200403494349190

/-! ## A061753.P8523091904732525782

`eq[1, A008461(A011776(n+1))]`
-/

namespace A061753.P8523091904732525782
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008461 (A011776 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061753.P8523091904732525782

/-! ## A061753.P5507808890935816241

`lt[5, A011776(A028310(n))]-1`
-/

namespace A061753.P5507808890935816241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ) - 1

end

end A061753.P5507808890935816241

/-! ## A061753.P5523513490358285557

`eq[1, A112667(A011776(n+1)+1)]`
-/

namespace A061753.P5523513490358285557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112667 (A011776 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061753.P5523513490358285557

/-! ## A061753.P4542332717881926122

`eq[A000038(n), A226797(A011776(n+1))]`
-/

namespace A061753.P4542332717881926122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226797 (A011776 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061753.P4542332717881926122

/-! ## A061753.P17623472161649708379

`eq[A000007(n), A045534(A011776(n+1)+2)]`
-/

namespace A061753.P17623472161649708379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045534 (A011776 (n + 1) + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061753.P17623472161649708379

/-! ## A061753.P17024920613151547796

`eq[A000038(n), A045534(A011776(n+1)+2)]`
-/

namespace A061753.P17024920613151547796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045534 (A011776 (n + 1) + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061753.P17024920613151547796

/-! ## A061753.P7970604040847190294

`eq[A226797(A011776(n+1))², A226797(n+1)]`
-/

namespace A061753.P7970604040847190294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226797 (A011776 (n + 1)).toNat ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226797 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061753.P7970604040847190294

/-! ## A061753.P12232871436842260386

`eq[1, A301317(A011776(n+1)²)]`
-/

namespace A061753.P12232871436842260386
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301317 (A011776 (n + 1) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061753.P12232871436842260386

/-! ## A061753.P986770515587507155

`eq[A248771(n+1)%(n+1), A000007(n)]`
-/

namespace A061753.P986770515587507155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A248771 (n + 1)) (n + 1 : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061753.P986770515587507155

/-!
# A061754: Numbers k such that k! is divisible by (k+1)^6.

The programs for A061754, there is no canonical definition to state claims against.
-/

/-! ## A061754.P1034105792104841815

`lt[6, A011776(1+n)]`
-/

namespace A061754.P1034105792104841815
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A061754.P1034105792104841815

/-! ## A061754.P11641433865006920394

`lt[6, A011776(A028310(n))]-1`
-/

namespace A061754.P11641433865006920394
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ) - 1

end

end A061754.P11641433865006920394

/-! ## A061754.P481923051035192102

`lt[A324519(A002034(n+1)), n]`
-/

namespace A061754.P481923051035192102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324519 (A002034 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A061754.P481923051035192102

/-! ## A061754.P9552714707092219714

`lt[sqrt(3)*A093896(n+1), A065033(n)²]`
-/

namespace A061754.P9552714707092219714
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (3 : ℝ) * (A093896 (n + 1) : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A061754.P9552714707092219714

/-! ## A061754.P6886157911306912694

`eq[A054977(n), A112667(A011776(n+1))]`
-/

namespace A061754.P6886157911306912694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112667 (A011776 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061754.P6886157911306912694

/-! ## A061754.P13044966575439070299

`eq[A057427(n), A112667(A011776(n+1))]`
-/

namespace A061754.P13044966575439070299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112667 (A011776 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061754.P13044966575439070299

/-! ## A061754.P4968264291660644647

`eq[A060576(n), A112667(A011776(n+1))]`
-/

namespace A061754.P4968264291660644647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060576 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112667 (A011776 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061754.P4968264291660644647

/-! ## A061754.P5513890693680391775

`eq[A112667(A011776(n+1)), A130543(n)]`
-/

namespace A061754.P5513890693680391775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112667 (A011776 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130543 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061754.P5513890693680391775

/-! ## A061754.P2734004052989114408

`eq[A112667(A011776(n+1)), A141044(n)]`
-/

namespace A061754.P2734004052989114408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112667 (A011776 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141044 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061754.P2734004052989114408

/-! ## A061754.P16039208442946775360

`eq[A112667(A011776(n+1)), A157928(n)]`
-/

namespace A061754.P16039208442946775360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112667 (A011776 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157928 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061754.P16039208442946775360

/-! ## A061754.P8109848947138191706

`eq[A000007(n), A045534(A011776(n+1)+1)]`
-/

namespace A061754.P8109848947138191706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045534 (A011776 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061754.P8109848947138191706

/-! ## A061754.P4672291561788006914

`eq[A000038(n), A045534(A011776(n+1)+1)]`
-/

namespace A061754.P4672291561788006914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045534 (A011776 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061754.P4672291561788006914

/-! ## A061754.P4764736432986645359

`eq[A112667(A011776(n+1)), A308626(n+1)]`
-/

namespace A061754.P4764736432986645359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112667 (A011776 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308626 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061754.P4764736432986645359

/-! ## A061754.P15071990384928166241

`eq[A248774(n+1)%(n+1), A000007(n)]`
-/

namespace A061754.P15071990384928166241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A248774 (n + 1)) (n + 1 : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061754.P15071990384928166241

/-!
# A061755: Positive integers k such that k! is divisible by (k+1)^7.

The programs for A061755, there is no canonical definition to state claims against.
-/

/-! ## A061755.P10343675956190377422

`lt[7, A011776(1+n)]`
-/

namespace A061755.P10343675956190377422
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A061755.P10343675956190377422

/-! ## A061755.P186076674594771832

`lt[7, A011776(A028310(n))]-1`
-/

namespace A061755.P186076674594771832
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ) - 1

end

end A061755.P186076674594771832

/-! ## A061755.P14885317110845599465

`eq[1, A053828(ceil(8/A011776(n+1)))]`
-/

namespace A061755.P14885317110845599465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053828 ⌈8 / (A011776 (n + 1) : ℚ)⌉.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061755.P14885317110845599465

/-! ## A061755.P9513300880359228015

`lt[2*A093896(n+1), A065033(n)²]`
-/

namespace A061755.P9513300880359228015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A093896 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A061755.P9513300880359228015

/-! ## A061755.P9879977335427722767

`eq[A000007(n), A045534(A011776(n+1))]`
-/

namespace A061755.P9879977335427722767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045534 (A011776 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061755.P9879977335427722767

/-! ## A061755.P13093912084868632063

`eq[A000038(n), A045534(A011776(n+1))]`
-/

namespace A061755.P13093912084868632063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045534 (A011776 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061755.P13093912084868632063

/-! ## A061755.P2413802857952077971

`eq[A045534(n)², A045534(A011776(n+1))]`
-/

namespace A061755.P2413802857952077971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045534 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045534 (A011776 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061755.P2413802857952077971

/-! ## A061755.P8302778048246120882

`eq[A045534(A011776(n+1))+1, A057427(n)]`
-/

namespace A061755.P8302778048246120882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045534 (A011776 (n + 1)).toNat + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061755.P8302778048246120882

/-! ## A061755.P8742523397943642440

`eq[A028310(n)-n, A045534(A011776(n+1))]`
-/

namespace A061755.P8742523397943642440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n - (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045534 (A011776 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061755.P8742523397943642440

/-! ## A061755.P7239328698403743237

`lt[A093896(2*(n+1))/A065033(n+1), A065033(n+1)]`
-/

namespace A061755.P7239328698403743237
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A093896 (2 * (n + 1)) : ℚ) / (A065033 (n + 1) : ℚ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n

end

end A061755.P7239328698403743237

/-! ## A061755.P12868740657026036302

`eq[0, A248777(n+1)%A317108(n+1)]`
-/

namespace A061755.P12868740657026036302
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A248777 (n + 1)) (A317108 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061755.P12868740657026036302

/-!
# A061756: Positive integers k such that k! is divisible by (k+1)^8.

The programs for A061756, there is no canonical definition to state claims against.
-/

/-! ## A061756.P6793437705386747226

`lt[8, A011776(1+n)]`
-/

namespace A061756.P6793437705386747226
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A061756.P6793437705386747226

/-! ## A061756.P4354834054587013900

`lt[8, A011776(A028310(n))]-1`
-/

namespace A061756.P4354834054587013900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ) - 1

end

end A061756.P4354834054587013900

/-! ## A061756.P2208675670036423805

`eq[1, A053828(ceil(9/A011776(n+1)))]`
-/

namespace A061756.P2208675670036423805
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053828 ⌈9 / (A011776 (n + 1) : ℚ)⌉.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061756.P2208675670036423805

/-! ## A061756.P9245779791766922798

`eq[round(4/A011776(n+1)), A000007(n)]`
-/

namespace A061756.P9245779791766922798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (4 / (A011776 (n + 1) : ℚ))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061756.P9245779791766922798

/-! ## A061756.P11736575617168578156

`eq[1, A213549(round(4/A011776(n+1))+1)]`
-/

namespace A061756.P11736575617168578156
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213549 (SequenceMachineLib.roundAway (4 / (A011776 (n + 1) : ℚ)) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061756.P11736575617168578156

/-! ## A061756.P9331945367857979932

`eq[A000038(n), A045534(A011776(n+1)-1)]`
-/

namespace A061756.P9331945367857979932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045534 (A011776 (n + 1) - 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061756.P9331945367857979932

/-!
# A061757: Positive integers k such that k! is divisible by (k+1)^9.

The programs for A061757, there is no canonical definition to state claims against.
-/

/-! ## A061757.P8911079938997415660

`lt[9, A011776(1+n)]`
-/

namespace A061757.P8911079938997415660
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A061757.P8911079938997415660

/-! ## A061757.P7831646600986235444

`lt[9, A011776(A028310(n))]-1`
-/

namespace A061757.P7831646600986235444
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ) - 1

end

end A061757.P7831646600986235444

/-! ## A061757.P5583856184122730186

`eq[1, A053828(ceil(10/A011776(n+1)))]`
-/

namespace A061757.P5583856184122730186
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053828 ⌈10 / (A011776 (n + 1) : ℚ)⌉.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061757.P5583856184122730186

/-! ## A061757.P4245890162975310401

`eq[1, A128455(ceil(10/A011776(n+1)))]`
-/

namespace A061757.P4245890162975310401
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128455 ⌈10 / (A011776 (n + 1) : ℚ)⌉.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061757.P4245890162975310401

/-! ## A061757.P7880828610390637768

`eq[1, A277543(C(9, A011776(n+1))+1)]`
-/

namespace A061757.P7880828610390637768
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277543 (Nat.choose 9 (A011776 (n + 1)).toNat + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061757.P7880828610390637768

/-! ## A061757.P10621569364815383955

`eq[A036058(3*n+2), A036058(A011776(n+1))]`
-/

namespace A061757.P10621569364815383955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036058 (3 * n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036058 (A011776 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061757.P10621569364815383955

/-! ## A061757.P9886975248149633056

`lt[A060061(A005843(n+2)), A060067(n+1)]`
-/

namespace A061757.P9886975248149633056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060061 (A005843 (n + 2)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060067 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A061757.P9886975248149633056

/-!
# A061758: Positive integers k such that k! is divisible by (k+1)^10.

The programs for A061758, there is no canonical definition to state claims against.
-/

/-! ## A061758.P8552025074382462687

`lt[10, A011776(n+1)]`
-/

namespace A061758.P8552025074382462687
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A061758.P8552025074382462687

/-! ## A061758.P12130456113189829128

`lt[10, A011776(A028310(n))]-1`
-/

namespace A061758.P12130456113189829128
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ) - 1

end

end A061758.P12130456113189829128

/-! ## A061758.P1698676198780990782

`eq[3, A040008(floor(10/A011776(n+1)))]`
-/

namespace A061758.P1698676198780990782
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040008 ⌊10 / (A011776 (n + 1) : ℚ)⌋.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061758.P1698676198780990782

/-! ## A061758.P16755070100648186901

`eq[1, A000005(round(5/A011776(n+1))+1)]`
-/

namespace A061758.P16755070100648186901
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway (5 / (A011776 (n + 1) : ℚ)) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061758.P16755070100648186901

/-! ## A061758.P8478128222539207685

`eq[2, A000040(round(5/A011776(n+1))+1)]`
-/

namespace A061758.P8478128222539207685
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.roundAway (5 / (A011776 (n + 1) : ℚ)) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A061758.P8478128222539207685

/-! ## A061758.P1780725089400387457

`eq[1, A260218(n+1)^A014658(A011776(n+1))]`
-/

namespace A061758.P1780725089400387457
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A260218 (n + 1) : ℚ) ^ (A014658 (A011776 (n + 1)).toNat : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) = f2 j) n

end

end A061758.P1780725089400387457

/-! ## A061758.P11882578174438840455

`lt[A060062(n), A060067(n+1)]`
-/

namespace A061758.P11882578174438840455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060062 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060067 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A061758.P11882578174438840455

/-! ## A061758.P1766360825801122989

`lt[A060060(n), sqrt(A060067(n+1))]`
-/

namespace A061758.P1766360825801122989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060060 n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A060067 (n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A061758.P1766360825801122989

/-!
# A061759: Numbers k such that k! is divisible by (k+1)^11.

The programs for A061759, there is no canonical definition to state claims against.
-/

/-! ## A061759.P9844783728213635130

`lt[11, A011776(1+n)]`
-/

namespace A061759.P9844783728213635130
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A061759.P9844783728213635130

/-! ## A061759.P10008773493704370097

`lt[11, A011776(A028310(n))]-1`
-/

namespace A061759.P10008773493704370097
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ) - 1

end

end A061759.P10008773493704370097

/-! ## A061759.P984833119143502418

`eq[A126852(n+4), A126852(A011776(n+1))]`
-/

namespace A061759.P984833119143502418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126852 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126852 (A011776 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061759.P984833119143502418

/-! ## A061759.P423635474228066548

`lt[A090624(2*(n+1)), (n+1)/12]`
-/

namespace A061759.P423635474228066548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090624 (2 * (n + 1))

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 12

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A061759.P423635474228066548

/-! ## A061759.P13959877363023629213

`lt[A223733(n+4), A083032(A143773(n+1))]`
-/

namespace A061759.P13959877363023629213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223733 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083032 (A143773 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A061759.P13959877363023629213

/-!
# A061760: Least multiple of n that is greater than n, not equal to a power of 10 times n and contains all the digits of n.

The programs for A061760, there is no canonical definition to state claims against.
-/

/-! ## A061760.P1995249537320684000

`(n+1)*A226219(A135295(A135295(n+1)))`
-/

namespace A061760.P1995249537320684000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A226219 (A135295 (A135295 (n + 1)).toNat).toNat

end

end A061760.P1995249537320684000

/-!
# A061761: a(n) = 2^n + 2*n - 1.

The programs for A061761, the canonical program `A061761.P16955976905781525061` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061761 has offset 0).

The definition of A061761 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^n+2*n-1` (program `A061761.P16955976905781525061`, by `A061761.P16955976905781525061.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A061761.P16955976905781525061

`2^n+2*n-1`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A061761

/-- `2^n+2*n-1` -/
def P16955976905781525061.Spec : Prop :=
  ∀ n, P16955976905781525061.a n = A061761 n

theorem P16955976905781525061.correct : P16955976905781525061.Spec := by
  intro n
  simp only [A061761]

end A061761

/-! ## A061761.P3359219764759144328

`ogf((3x-5x^2)/(1-4x+5x^2-2x^3))`
-/

namespace A061761.P3359219764759144328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, -5] [1, -4, 5, -2] n

end

end A061761.P3359219764759144328

namespace A061761

/-- `ogf((3x-5x^2)/(1-4x+5x^2-2x^3))` -/
def P3359219764759144328.Spec : Prop :=
  ∀ n, P3359219764759144328.a n = A061761 n

/-- Found by the tactic `generating_function`. -/
theorem P3359219764759144328.correct : P3359219764759144328.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A061761, Nat.add_sub_cancel, A061761.P3359219764759144328.a, A061761.P16955976905781525061.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A061761

/-! ## A061761.P838890601108469574

`∑[ogf((3x-5x^2)/(1-3x+2x^2))]`
-/

namespace A061761.P838890601108469574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, -5] [1, -3, 2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061761.P838890601108469574

namespace A061761

/-- `∑[ogf((3x-5x^2)/(1-3x+2x^2))]` -/
def P838890601108469574.Spec : Prop :=
  ∀ n, P838890601108469574.a n = A061761 n

/-- Found by the tactic `keepers_merged`. -/
theorem P838890601108469574.correct : P838890601108469574.Spec := by
  sequence_tactic Tactics.keepers_merged [A061761] [A061761.P838890601108469574.f1, A061761.P838890601108469574.a, A061761.P16955976905781525061.a] []

end A061761

/-! ## A061761.P17003170993777276871

`abs(xor(1-2*n, 2^n))`
-/

namespace A061761.P17003170993777276871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (1 - (2 * n : ℤ)) (2 ^ n : ℤ)|

end

end A061761.P17003170993777276871

namespace A061761

/-- `abs(xor(1-2*n, 2^n))` -/
def P17003170993777276871.Spec : Prop :=
  ∀ n, P17003170993777276871.a n = A061761 n

end A061761

/-! ## A061761.P14121207544862790839

`-xor(1-2*n, 2^n)`
-/

namespace A061761.P14121207544862790839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (1 - (2 * n : ℤ)) (2 ^ n : ℤ)

end

end A061761.P14121207544862790839

namespace A061761

/-- `-xor(1-2*n, 2^n)` -/
def P14121207544862790839.Spec : Prop :=
  ∀ n, P14121207544862790839.a n = A061761 n

end A061761

/-! ## A061761.P8016045137219749304

`abs(or(n, 2^n)+n-1)`
-/

namespace A061761.P8016045137219749304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(Nat.lor n (2 ^ n) : ℤ) + ((n : ℤ) - 1)|

end

end A061761.P8016045137219749304

namespace A061761

/-- `abs(or(n, 2^n)+n-1)` -/
def P8016045137219749304.Spec : Prop :=
  ∀ n, P8016045137219749304.a n = A061761 n

end A061761

/-! ## A061761.P11646093854373561936

`xor(abs(n-1+n), 2^n)`
-/

namespace A061761.P11646093854373561936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor |(n : ℤ) - 1 + (n : ℤ)| (2 ^ n : ℤ)

end

end A061761.P11646093854373561936

namespace A061761

/-- `xor(abs(n-1+n), 2^n)` -/
def P11646093854373561936.Spec : Prop :=
  ∀ n, P11646093854373561936.a n = A061761 n

end A061761

/-! ## A061761.P3236708292052794526

`∑[2*(a(n-1)-1)]` with `a(0)=0, a(1)=3`
-/

namespace A061761.P3236708292052794526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n f1 =>
  2 * (f1 (n - 1) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061761.P3236708292052794526

namespace A061761

/-- `∑[2*(a(n-1)-1)]` -/
def P3236708292052794526.Spec : Prop :=
  ∀ n, P3236708292052794526.a n = A061761 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3236708292052794526.correct : P3236708292052794526.Spec := by
  sequence_tactic Tactics.keepers_merged [A061761] [A061761.P3236708292052794526.f1, A061761.P3236708292052794526.a, A061761.P16955976905781525061.a] []

end A061761

/-! ## A061761.P5258634862292177293

`2*(a(n-1)-n)+5` with `a(0)=0`
-/

namespace A061761.P5258634862292177293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 * (a (n - 1) - (n : ℤ)) + 5

end

end A061761.P5258634862292177293

namespace A061761

/-- `2*(a(n-1)-n)+5` -/
def P5258634862292177293.Spec : Prop :=
  ∀ n, P5258634862292177293.a n = A061761 n

/-- Found by the tactic `recursion_induction`. -/
theorem P5258634862292177293.correct : P5258634862292177293.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A061761, Nat.add_sub_cancel, A061761.P5258634862292177293.a, A061761.P16955976905781525061.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A061761, Nat.add_sub_cancel, A061761.P5258634862292177293.a, A061761.P16955976905781525061.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A061761

/-! ## A061761.P16139817246101794517

`5-2*(n-a(n-1))` with `a(0)=0`
-/

namespace A061761.P16139817246101794517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  5 - 2 * ((n : ℤ) - a (n - 1))

end

end A061761.P16139817246101794517

namespace A061761

/-- `5-2*(n-a(n-1))` -/
def P16139817246101794517.Spec : Prop :=
  ∀ n, P16139817246101794517.a n = A061761 n

/-- Found by the tactic `recursion_induction`. -/
theorem P16139817246101794517.correct : P16139817246101794517.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A061761, Nat.add_sub_cancel, A061761.P16139817246101794517.a, A061761.P16955976905781525061.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A061761, Nat.add_sub_cancel, A061761.P16139817246101794517.a, A061761.P16955976905781525061.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A061761

/-! ## A061761.P17431438936176056304

`a(n-1)+2^(n-1)+2` with `a(0)=0`
-/

namespace A061761.P17431438936176056304
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + 2

end

end A061761.P17431438936176056304

namespace A061761

/-- `a(n-1)+2^(n-1)+2` -/
def P17431438936176056304.Spec : Prop :=
  ∀ n, P17431438936176056304.a n = (A061761 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P17431438936176056304.correct : P17431438936176056304.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A061761, Nat.add_sub_cancel, A061761.P17431438936176056304.a, A061761.P16955976905781525061.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A061761, Nat.add_sub_cancel, A061761.P17431438936176056304.a, A061761.P16955976905781525061.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A061761

/-! ## A061761.P11500804471892924564

`∑{#}[n-1, 2^(n-1-#)+2]`
-/

namespace A061761.P11500804471892924564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((2 : ℚ) ^ ((n : ℤ) - 1 - (k : ℤ) : ℤ) + 2)

end

end A061761.P11500804471892924564

namespace A061761

/-- `∑{#}[n-1, 2^(n-1-#)+2]` -/
def P11500804471892924564.Spec : Prop :=
  ∀ n, P11500804471892924564.a n = (A061761 n : ℚ)

end A061761

/-! ## A061761.P8296606428775969767

`∑[floor(a(n-1)+a(n-1)-2)]` with `a(0)=0, a(1)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A061761.P8296606428775969767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061761.P8296606428775969767

namespace A061761

/-- `∑[floor(a(n-1)+a(n-1)-2)]` -/
def P8296606428775969767.Spec : Prop :=
  ∀ n, P8296606428775969767.a n = A061761 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8296606428775969767.correct : P8296606428775969767.Spec := by
  sequence_tactic Tactics.keepers_merged [A061761] [A061761.P8296606428775969767.f1, A061761.P8296606428775969767.a, A061761.P16955976905781525061.a] []

end A061761

/-! ## A061761.P12303059149964870022

`∑[floor(a(n-1)-(2-a(n-1)))]` with `a(0)=0, a(1)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A061761.P12303059149964870022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n f1 =>
  f1 (n - 1) - (2 - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061761.P12303059149964870022

namespace A061761

/-- `∑[floor(a(n-1)-(2-a(n-1)))]` -/
def P12303059149964870022.Spec : Prop :=
  ∀ n, P12303059149964870022.a n = A061761 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12303059149964870022.correct : P12303059149964870022.Spec := by
  sequence_tactic Tactics.keepers_merged [A061761] [A061761.P12303059149964870022.f1, A061761.P12303059149964870022.a, A061761.P16955976905781525061.a] []

end A061761

/-! ## A061761.P15393212067863391968

`record[A016724(n)-2]`
-/

namespace A061761.P15393212067863391968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016724 n - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A061761.P15393212067863391968

namespace A061761

/-- `record[A016724(n)-2]` -/
def P15393212067863391968.Spec : Prop :=
  ∀ n, P15393212067863391968.a n = A061761 n

end A061761

/-! ## A061761.P4217433897360585945

`record[A137206(n)+n]`
-/

namespace A061761.P4217433897360585945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137206 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A061761.P4217433897360585945

namespace A061761

/-- `record[A137206(n)+n]` -/
def P4217433897360585945.Spec : Prop :=
  ∀ n, P4217433897360585945.a n = A061761 n

end A061761

/-! ## A061761.P15833266800100859948

`record[A077957(n+1)+n]`
-/

namespace A061761.P15833266800100859948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077957 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A061761.P15833266800100859948

namespace A061761

/-- `record[A077957(n+1)+n]` -/
def P15833266800100859948.Spec : Prop :=
  ∀ n, P15833266800100859948.a n = A061761 n

end A061761

/-! ## A061761.P1337485379861700646

`record[A052552(n)-2+n]`
-/

namespace A061761.P1337485379861700646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052552 n - 2 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A061761.P1337485379861700646

namespace A061761

/-- `record[A052552(n)-2+n]` -/
def P1337485379861700646.Spec : Prop :=
  ∀ n, P1337485379861700646.a n = A061761 n

end A061761

/-! ## A061761.P6212623293006721049

`and(A057428(n), A081494(n+1))`
-/

namespace A061761.P6212623293006721049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A057428 n) (A081494 (n + 1))

end

end A061761.P6212623293006721049

namespace A061761

/-- `and(A057428(n), A081494(n+1))` -/
def P6212623293006721049.Spec : Prop :=
  ∀ n, P6212623293006721049.a n = A061761 n

end A061761

/-! ## A061761.P15076670289532963203

`Δ[A005803(n)+n²]`
-/

namespace A061761.P15076670289532963203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005803 n + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A061761.P15076670289532963203

namespace A061761

/-- `Δ[A005803(n)+n²]` -/
def P15076670289532963203.Spec : Prop :=
  ∀ n, P15076670289532963203.a n = A061761 n

/-- Found by the tactic `unfold_references`. -/
theorem P15076670289532963203.correct : P15076670289532963203.Spec := by
  intro n
  simp only [A061761, Nat.add_sub_cancel, A061761.P15076670289532963203.f1, A061761.P15076670289532963203.a, A061761.P16955976905781525061.a, A005803, A005803.P14873078838690914956.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A061761

/-!
# A061762: a(n) = (sum of digits of n) + (product of digits of n).

The programs for A061762, the canonical program `A061762.P2226516995009236848` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061762 has offset 0).

The definition of A061762 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007954, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A061762.P2226516995009236848

`A007953(n)+A007954(n)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A061762

/-- `A007953(n)+A007954(n)` -/
def P2226516995009236848.Spec : Prop :=
  ∀ n, P2226516995009236848.a n = A061762 n

theorem P2226516995009236848.correct : P2226516995009236848.Spec := by
  intro n
  simp only [A061762]

end A061762

/-! ## A061762.P10009531603575169686

`∏{digits}[n, #]+∑{digits}[n, #]`
-/

namespace A061762.P10009531603575169686
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).prod + ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x).sum

end

end A061762.P10009531603575169686

namespace A061762

/-- `∏{digits}[n, #]+∑{digits}[n, #]` -/
def P10009531603575169686.Spec : Prop :=
  ∀ n, (P10009531603575169686.a n : ℤ) = A061762 n

end A061762

/-! ## A061762.P10313428614390165475

`∏{digits}[n, #]+log(∏{digits}[n, exp(#)])`
-/

namespace A061762.P10313428614390165475
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).prod : ℕ) : ℝ) + Real.log ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => Real.exp (x : ℝ)).prod

end

end A061762.P10313428614390165475

namespace A061762

/-- `∏{digits}[n, #]+log(∏{digits}[n, exp(#)])` -/
def P10313428614390165475.Spec : Prop :=
  ∀ n, P10313428614390165475.a n = (A061762 n : ℝ)

end A061762

/-! ## A061762.P11150106709792924830

`∏{digits}[n, #]+log2(∏{digits}[n, 2^#])`
-/

namespace A061762.P11150106709792924830
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).prod : ℕ) : ℝ) + Real.logb 2 ((((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => 2 ^ x).prod : ℕ) : ℝ)

end

end A061762.P11150106709792924830

namespace A061762

/-- `∏{digits}[n, #]+log2(∏{digits}[n, 2^#])` -/
def P11150106709792924830.Spec : Prop :=
  ∀ n, P11150106709792924830.a n = (A061762 n : ℝ)

end A061762

/-! ## A061762.P11406663128151597385

`∏{digits}[n, #]+val(∏{digits}[n, 2^#], 2)`
-/

namespace A061762.P11406663128151597385
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).prod + SequenceMachineLib.valuation ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => 2 ^ x).prod 2

end

end A061762.P11406663128151597385

namespace A061762

/-- `∏{digits}[n, #]+val(∏{digits}[n, 2^#], 2)` -/
def P11406663128151597385.Spec : Prop :=
  ∀ n, (P11406663128151597385.a n : ℤ) = A061762 n

end A061762

/-! ## A061762.P1276922843323089252

`n-A249121(n)`
-/

namespace A061762.P1276922843323089252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A249121 n

end

end A061762.P1276922843323089252

namespace A061762

/-- `n-A249121(n)` -/
def P1276922843323089252.Spec : Prop :=
  ∀ n, P1276922843323089252.a n = A061762 n

/-- Found by the tactic `unfold_references`. -/
theorem P1276922843323089252.correct : P1276922843323089252.Spec := by
  intro n
  simp only [A061762, Nat.add_sub_cancel, A061762.P1276922843323089252.a, A061762.P2226516995009236848.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A007954, A007954.P17322577641810457605.a, A249121, A249121.P5600374421228380133.a, A187844, A187844.P2226367484960758357.f1, A187844.P2226367484960758357.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A061762

/-! ## A061762.P1303332454577131881

`∏{digits}[n, #]+sqrt(A118881(n))`
-/

namespace A061762.P1303332454577131881
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).prod : ℕ) : ℝ) + Real.sqrt (A118881 n : ℝ)

end

end A061762.P1303332454577131881

namespace A061762

/-- `∏{digits}[n, #]+sqrt(A118881(n))` -/
def P1303332454577131881.Spec : Prop :=
  ∀ n, P1303332454577131881.a n = (A061762 n : ℝ)

end A061762

/-! ## A061762.P13718423253331380971

`∏{digits}[n, #]+log2(A329562(n))`
-/

namespace A061762.P13718423253331380971
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).prod : ℕ) : ℝ) + Real.logb 2 (A329562 n : ℝ)

end

end A061762.P13718423253331380971

namespace A061762

/-- `∏{digits}[n, #]+log2(A329562(n))` -/
def P13718423253331380971.Spec : Prop :=
  ∀ n, P13718423253331380971.a n = (A061762 n : ℝ)

end A061762

/-! ## A061762.P4644821772979504139

`A062028(n)-A070565(n)`
-/

namespace A061762.P4644821772979504139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062028 n - A070565 n

end

end A061762.P4644821772979504139

namespace A061762

/-- `A062028(n)-A070565(n)` -/
def P4644821772979504139.Spec : Prop :=
  ∀ n, P4644821772979504139.a n = A061762 n

end A061762

/-! ## A061762.P1240082743331362581

`A169805(n)-A062329(n)`
-/

namespace A061762.P1240082743331362581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169805 n - A062329 n

end

end A061762.P1240082743331362581

namespace A061762

/-- `A169805(n)-A062329(n)` -/
def P1240082743331362581.Spec : Prop :=
  ∀ n, P1240082743331362581.a n = A061762 n

end A061762

/-! ## A061762.P7885148283444913863

`A230099(n)-A066568(n)`
-/

namespace A061762.P7885148283444913863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230099 n - A066568 n

end

end A061762.P7885148283444913863

namespace A061762

/-- `A230099(n)-A066568(n)` -/
def P7885148283444913863.Spec : Prop :=
  ∀ n, P7885148283444913863.a n = A061762 n

end A061762

/-! ## A061762.P4192295582981693458

`A007954(n)+sqrt(A118881(n))`
-/

namespace A061762.P4192295582981693458
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A007954 n : ℝ) + Real.sqrt (A118881 n : ℝ)

end

end A061762.P4192295582981693458

namespace A061762

/-- `A007954(n)+sqrt(A118881(n))` -/
def P4192295582981693458.Spec : Prop :=
  ∀ n, P4192295582981693458.a n = (A061762 n : ℝ)

end A061762

/-! ## A061762.P16807597112097010134

`A007954(n)+log2(A329562(n))`
-/

namespace A061762.P16807597112097010134
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A007954 n : ℝ) + Real.logb 2 (A329562 n : ℝ)

end

end A061762.P16807597112097010134

namespace A061762

/-- `A007954(n)+log2(A329562(n))` -/
def P16807597112097010134.Spec : Prop :=
  ∀ n, P16807597112097010134.a n = (A061762 n : ℝ)

end A061762

/-! ## A061762.P8596422876956294945

`A062329(n)+2*A007954(n)`
-/

namespace A061762.P8596422876956294945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062329 n + 2 * A007954 n

end

end A061762.P8596422876956294945

namespace A061762

/-- `A062329(n)+2*A007954(n)` -/
def P8596422876956294945.Spec : Prop :=
  ∀ n, P8596422876956294945.a n = A061762 n

end A061762

/-! ## A061762.P6066176550596069242

`2*A007953(n)-A062329(n)`
-/

namespace A061762.P6066176550596069242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007953 n - A062329 n

end

end A061762.P6066176550596069242

namespace A061762

/-- `2*A007953(n)-A062329(n)` -/
def P6066176550596069242.Spec : Prop :=
  ∀ n, P6066176550596069242.a n = A061762 n

end A061762

/-! ## A061762.P1759866486604932076

`A007954(n)+A169805(n)/2`
-/

namespace A061762.P1759866486604932076
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007954 n : ℚ) + (A169805 n : ℚ) / 2

end

end A061762.P1759866486604932076

namespace A061762

/-- `A007954(n)+A169805(n)/2` -/
def P1759866486604932076.Spec : Prop :=
  ∀ n, P1759866486604932076.a n = (A061762 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1759866486604932076.correct : P1759866486604932076.Spec := by
  intro n
  simp only [A061762, Nat.add_sub_cancel, A061762.P1759866486604932076.a, A061762.P2226516995009236848.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A007954, A007954.P17322577641810457605.a, A169805, A169805.P17977796700678006772.a, A187844, A187844.P2226367484960758357.f1, A187844.P2226367484960758357.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A061762

/-! ## A061762.P855896739628347581

`A007954(n)+A062028(n)-n`
-/

namespace A061762.P855896739628347581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007954 n + (A062028 n - (n : ℤ))

end

end A061762.P855896739628347581

namespace A061762

/-- `A007954(n)+A062028(n)-n` -/
def P855896739628347581.Spec : Prop :=
  ∀ n, P855896739628347581.a n = A061762 n

/-- Found by the tactic `unfold_references`. -/
theorem P855896739628347581.correct : P855896739628347581.Spec := by
  intro n
  simp only [A061762, Nat.add_sub_cancel, A061762.P855896739628347581.a, A061762.P2226516995009236848.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A007954, A007954.P17322577641810457605.a, A062028, A062028.P8420805724104474199.a, A187844, A187844.P2226367484960758357.f1, A187844.P2226367484960758357.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A061762

/-! ## A061762.P3199457275933727724

`A007954(n)+n-A066568(n)`
-/

namespace A061762.P3199457275933727724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007954 n + ((n : ℤ) - A066568 n)

end

end A061762.P3199457275933727724

namespace A061762

/-- `A007954(n)+n-A066568(n)` -/
def P3199457275933727724.Spec : Prop :=
  ∀ n, P3199457275933727724.a n = A061762 n

/-- Found by the tactic `unfold_references`. -/
theorem P3199457275933727724.correct : P3199457275933727724.Spec := by
  intro n
  simp only [A061762, Nat.add_sub_cancel, A061762.P3199457275933727724.a, A061762.P2226516995009236848.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A007954, A007954.P17322577641810457605.a, A066568, A066568.P9469533663660008085.a, A187844, A187844.P2226367484960758357.f1, A187844.P2226367484960758357.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A061762

/-! ## A061762.P10588850761242259677

`A007953(n)+n-A070565(n)`
-/

namespace A061762.P10588850761242259677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n + ((n : ℤ) - A070565 n)

end

end A061762.P10588850761242259677

namespace A061762

/-- `A007953(n)+n-A070565(n)` -/
def P10588850761242259677.Spec : Prop :=
  ∀ n, P10588850761242259677.a n = A061762 n

end A061762

/-! ## A061762.P15738465784250597043

`A007953(n)+A230099(n)-n`
-/

namespace A061762.P15738465784250597043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n + (A230099 n - (n : ℤ))

end

end A061762.P15738465784250597043

namespace A061762

/-- `A007953(n)+A230099(n)-n` -/
def P15738465784250597043.Spec : Prop :=
  ∀ n, P15738465784250597043.a n = A061762 n

end A061762

/-!
# A061763: Numbers k such that k is divisible by A061762(k) and the product of digits of k (A007954(k)) is not zero.

The programs for A061763, the canonical program `A061763.P17211553431124948696` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061763 has offset 1).

The definition of A061763 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A061763.P17211553431124948696

`∩[A038366(n+1), A052382(n+1)]`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A061763

/-- `∩[A038366(n+1), A052382(n+1)]` -/
def P17211553431124948696.Spec : Prop :=
  ∀ n, (P17211553431124948696.a n : ℤ) = A061763 (n + 1)

theorem P17211553431124948696.correct : P17211553431124948696.Spec := by
  intro n
  simp only [A061763, Nat.add_sub_cancel]

end A061763

/-! ## A061763.P16611479055074712400

`record[A004719(A038366(2+n))]`
-/

namespace A061763.P16611479055074712400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004719 (A038366 (2 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A061763.P16611479055074712400

namespace A061763

/-- `record[A004719(A038366(2+n))]` -/
def P16611479055074712400.Spec : Prop :=
  ∀ n, P16611479055074712400.a n = A061763 (n + 1)

end A061763

/-! ## A061763.P6072801782815667683

`filter[A038366(n+1), A168046(#)]`
-/

namespace A061763.P6072801782815667683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038366 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168046 (f1 j).toNat = 1) n)

end

end A061763.P6072801782815667683

namespace A061763

/-- `filter[A038366(n+1), A168046(#)]` -/
def P6072801782815667683.Spec : Prop :=
  ∀ n, P6072801782815667683.a n = A061763 (n + 1)

end A061763

/-! ## A061763.P17625838360183393569

`lt[lcm(n, A061762(n)), A230099(n)]`
-/

namespace A061763.P17625838360183393569
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (A061762 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230099 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A061763.P17625838360183393569

namespace A061763

/-- `lt[lcm(n, A061762(n)), A230099(n)]` -/
def P17625838360183393569.Spec : Prop :=
  ∀ n, (P17625838360183393569.a n : ℤ) = A061763 (n + 1)

end A061763

/-! ## A061763.P2128233302747424937

`lt[n%A061762(A028310(n)), A168046(n)]`
-/

namespace A061763.P2128233302747424937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A061762 (A028310 n).toNat)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168046 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A061763.P2128233302747424937

namespace A061763

/-- `lt[n%A061762(A028310(n)), A168046(n)]` -/
def P2128233302747424937.Spec : Prop :=
  ∀ n, (P2128233302747424937.a n : ℤ) = A061763 (n + 1)

end A061763

/-!
# A061764: Positive integers k such that k! is divisible by (k+1)^12.

The programs for A061764, there is no canonical definition to state claims against.
-/

/-! ## A061764.P11927560862089903489

`lt[12, A011776(n+1)]`
-/

namespace A061764.P11927560862089903489
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A061764.P11927560862089903489

/-! ## A061764.P6441473328838840815

`lt[A002034(n+1)-1, n/13]`
-/

namespace A061764.P6441473328838840815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (n + 1) - 1

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 13

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A061764.P6441473328838840815

/-! ## A061764.P11722779251458215947

`lt[12, A011776(A028310(n))]-1`
-/

namespace A061764.P11722779251458215947
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ) - 1

end

end A061764.P11722779251458215947

/-! ## A061764.P1943377560105397457

`eq[round(6/A011776(n+1)), A000007(n)]`
-/

namespace A061764.P1943377560105397457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (6 / (A011776 (n + 1) : ℚ))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061764.P1943377560105397457

/-! ## A061764.P9650550574656664884

`eq[A005151(3*n+4), A005151(A011776(n+1))]`
-/

namespace A061764.P9650550574656664884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005151 (3 * n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005151 (A011776 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061764.P9650550574656664884

/-!
# A061765: a(n) = usigma(sigma(n)), where usigma(n) is the sum of unitary divisors of n (A034448) and sigma(n) is the sum of the divisors (A000203).

The programs for A061765, the canonical program `A061765.P1670125670375018520` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061765 has offset 1).

The definition of A061765 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A034448(A000203(n+1))` (program `A061765.P1670125670375018520`, by `A061765.P1670125670375018520.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A061765.P1670125670375018520

`A034448(A000203(n+1))`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A061765

/-- `A034448(A000203(n+1))` -/
def P1670125670375018520.Spec : Prop :=
  ∀ n, P1670125670375018520.a n = A061765 (n + 1)

theorem P1670125670375018520.correct : P1670125670375018520.Spec := by
  intro n
  simp only [A061765, Nat.add_sub_cancel]

end A061765

/-! ## A061765.P12958268715936366509

`A034460(∑{d}[n+1, #])+∑{d}[n+1, #]`
-/

namespace A061765.P12958268715936366509
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034460 (∑ d ∈ Nat.divisors (f1 n), d) + ((∑ d ∈ Nat.divisors (f2 n), d : ℕ) : ℤ)

end

end A061765.P12958268715936366509

namespace A061765

/-- `A034460(∑{d}[n+1, #])+∑{d}[n+1, #]` -/
def P12958268715936366509.Spec : Prop :=
  ∀ n, P12958268715936366509.a n = A061765 (n + 1)

end A061765

/-! ## A061765.P12182906219537179203

`A051027(n+1)-A048146(∑{d}[n+1, #])`
-/

namespace A061765.P12182906219537179203
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051027 (n + 1) - A048146 (∑ d ∈ Nat.divisors (f1 n), d)

end

end A061765.P12182906219537179203

namespace A061765

/-- `A051027(n+1)-A048146(∑{d}[n+1, #])` -/
def P12182906219537179203.Spec : Prop :=
  ∀ n, P12182906219537179203.a n = A061765 (n + 1)

end A061765

/-! ## A061765.P10761641493254394269

`A051027(n+1)-A048146(A000203(n+1))`
-/

namespace A061765.P10761641493254394269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051027 (n + 1) - A048146 (A000203 (n + 1)).toNat

end

end A061765.P10761641493254394269

namespace A061765

/-- `A051027(n+1)-A048146(A000203(n+1))` -/
def P10761641493254394269.Spec : Prop :=
  ∀ n, P10761641493254394269.a n = A061765 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10761641493254394269.correct : P10761641493254394269.Spec := by
  intro n
  simp only [A061765, Nat.add_sub_cancel, A061765.P10761641493254394269.a, A061765.P1670125670375018520.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A048146, A048146.P9985884013456677192.a, A051027, A051027.P5984083100296461897.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A384050, A384050.P7808103291810137926.a, A000010, A000010.P4673923239450215316.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A061765

/-! ## A061765.P10783470784402520384

`A051027(n+1)-A048146(A088580(n+1)-1)`
-/

namespace A061765.P10783470784402520384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051027 (n + 1) - A048146 (A088580 (n + 1) - 1).toNat

end

end A061765.P10783470784402520384

namespace A061765

/-- `A051027(n+1)-A048146(A088580(n+1)-1)` -/
def P10783470784402520384.Spec : Prop :=
  ∀ n, P10783470784402520384.a n = A061765 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10783470784402520384.correct : P10783470784402520384.Spec := by
  intro n
  simp only [A061765, Nat.add_sub_cancel, A061765.P10783470784402520384.a, A061765.P1670125670375018520.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A048146, A048146.P9985884013456677192.a, A051027, A051027.P5984083100296461897.a, A088580, A088580.P3089093194242277422.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A384050, A384050.P7808103291810137926.a, A000010, A000010.P4673923239450215316.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A061765

/-! ## A061765.P6947997263948805151

`A051027(n+1)-A048146(A001065(n+1)+1+n)`
-/

namespace A061765.P6947997263948805151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051027 (n + 1) - A048146 (A001065 (n + 1) + 1 + (n : ℤ)).toNat

end

end A061765.P6947997263948805151

namespace A061765

/-- `A051027(n+1)-A048146(A001065(n+1)+1+n)` -/
def P6947997263948805151.Spec : Prop :=
  ∀ n, P6947997263948805151.a n = A061765 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6947997263948805151.correct : P6947997263948805151.Spec := by
  intro n
  simp only [A061765, Nat.add_sub_cancel, A061765.P6947997263948805151.a, A061765.P1670125670375018520.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001065, A001065.P4097147489331274860.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A048146, A048146.P9985884013456677192.a, A051027, A051027.P5984083100296461897.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A384050, A384050.P7808103291810137926.a, A000010, A000010.P4673923239450215316.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A061765

/-! ## A061765.P9225994858676089469

`A193337(n+1)+A193336(n+1)-A048146(∑{d}[n+1, #])`
-/

namespace A061765.P9225994858676089469
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193337 (n + 1) + A193336 (n + 1) - A048146 (∑ d ∈ Nat.divisors (f1 n), d)

end

end A061765.P9225994858676089469

namespace A061765

/-- `A193337(n+1)+A193336(n+1)-A048146(∑{d}[n+1, #])` -/
def P9225994858676089469.Spec : Prop :=
  ∀ n, P9225994858676089469.a n = A061765 (n + 1)

end A061765

/-! ## A061765.P3514674911090183320

`A051027(n+1)-A048146(A048146(n+1)+A034448(n+1))`
-/

namespace A061765.P3514674911090183320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051027 (n + 1) - A048146 (A048146 (n + 1) + A034448 (n + 1)).toNat

end

end A061765.P3514674911090183320

namespace A061765

/-- `A051027(n+1)-A048146(A048146(n+1)+A034448(n+1))` -/
def P3514674911090183320.Spec : Prop :=
  ∀ n, P3514674911090183320.a n = A061765 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3514674911090183320.correct : P3514674911090183320.Spec := by
  intro n
  simp only [A061765, Nat.add_sub_cancel, A061765.P3514674911090183320.a, A061765.P1670125670375018520.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A048146, A048146.P9985884013456677192.a, A051027, A051027.P5984083100296461897.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A384050, A384050.P7808103291810137926.a, A000010, A000010.P4673923239450215316.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A061765

/-! ## A061765.P500200937323377462

`A051027(n+1)-A048146(A070039(n+1)+A070038(n+1))`
-/

namespace A061765.P500200937323377462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051027 (n + 1) - A048146 (A070039 (n + 1) + A070038 (n + 1)).toNat

end

end A061765.P500200937323377462

namespace A061765

/-- `A051027(n+1)-A048146(A070039(n+1)+A070038(n+1))` -/
def P500200937323377462.Spec : Prop :=
  ∀ n, P500200937323377462.a n = A061765 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P500200937323377462.correct : P500200937323377462.Spec := by
  sequence_tactic Tactics.window7_closers_references [A061765] [A061765.P500200937323377462.a, A061765.P1670125670375018520.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A048146, A048146.P9985884013456677192.a, A051027, A051027.P5984083100296461897.a, A070038, A070038.P10485026428736281518.a, A070039, A070039.P4114878800283860445.a, A060866, A060866.P6702575079618569107.a, A079667, A079667.P14511190976572101937.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A037213, A037213.P7544062464691828526.a, A038548, A038548.P12593795823109361725.a, A357259, A357259.P10940546597892317752.f1, A357259.P10940546597892317752.a, A384050, A384050.P7808103291810137926.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A000196, A000196.P15434771586934192083.a, A010052, A010052.P917763524850441347.f1, A010052.P917763524850441347.a, A055231, A055231.P8962300905713718501.a, A056924, A056924.P8846060015044098494.a, A057521, A057521.P7284310941140114823.a]

end A061765

/-! ## A061765.P10873304268816427222

`A051027(n+1)-A048146(A117004(n+1)+A079667(n+1))`
-/

namespace A061765.P10873304268816427222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051027 (n + 1) - A048146 (A117004 (n + 1) + A079667 (n + 1)).toNat

end

end A061765.P10873304268816427222

namespace A061765

/-- `A051027(n+1)-A048146(A117004(n+1)+A079667(n+1))` -/
def P10873304268816427222.Spec : Prop :=
  ∀ n, P10873304268816427222.a n = A061765 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10873304268816427222.correct : P10873304268816427222.Spec := by
  intro n
  simp only [A061765, Nat.add_sub_cancel, A061765.P10873304268816427222.a, A061765.P1670125670375018520.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A048146, A048146.P9985884013456677192.a, A051027, A051027.P5984083100296461897.a, A079667, A079667.P14511190976572101937.a, A117004, A117004.P4665019715661931704.a, A038548, A038548.P12593795823109361725.a, A254503, A254503.P16877197465467938331.a, A357259, A357259.P10940546597892317752.f1, A357259.P10940546597892317752.a, A000005, A000005.P16091521709108585461.a, A002618, A002618.P8397693677428532773.a, A056924, A056924.P8846060015044098494.a, A384050, A384050.P7808103291810137926.a, A000010, A000010.P4673923239450215316.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A061765

/-! ## A061765.P15259813520284321168

`A193337(n+1)+A193336(n+1)-A048146(A088580(n+1)-1)`
-/

namespace A061765.P15259813520284321168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193337 (n + 1) + A193336 (n + 1) - A048146 (A088580 (n + 1) - 1).toNat

end

end A061765.P15259813520284321168

namespace A061765

/-- `A193337(n+1)+A193336(n+1)-A048146(A088580(n+1)-1)` -/
def P15259813520284321168.Spec : Prop :=
  ∀ n, P15259813520284321168.a n = A061765 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15259813520284321168.correct : P15259813520284321168.Spec := by
  intro n
  simp only [A061765, Nat.add_sub_cancel, A061765.P15259813520284321168.a, A061765.P1670125670375018520.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A048146, A048146.P9985884013456677192.a, A088580, A088580.P3089093194242277422.a, A193336, A193336.P7441199582202554829.a, A193337, A193337.P10860167010947937724.a, A000593, A000593.P10331878810394225172.f1, A000593.P10331878810394225172.a, A146076, A146076.P5513778411624192836.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A384050, A384050.P7808103291810137926.a, A000010, A000010.P4673923239450215316.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A061765

/-! ## A061765.P15965716343953332098

`A193337(n+1)+A193336(n+1)-A048146(A245092(2*n+1))`
-/

namespace A061765.P15965716343953332098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193337 (n + 1) + A193336 (n + 1) - A048146 (A245092 (2 * n + 1)).toNat

end

end A061765.P15965716343953332098

namespace A061765

/-- `A193337(n+1)+A193336(n+1)-A048146(A245092(2*n+1))` -/
def P15965716343953332098.Spec : Prop :=
  ∀ n, P15965716343953332098.a n = A061765 (n + 1)

end A061765

/-! ## A061765.P7277777906014414061

`A193337(n+1)+A193336(n+1)-A048146(A001065(n+1)+1+n)`
-/

namespace A061765.P7277777906014414061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193337 (n + 1) + A193336 (n + 1) - A048146 (A001065 (n + 1) + 1 + (n : ℤ)).toNat

end

end A061765.P7277777906014414061

namespace A061765

/-- `A193337(n+1)+A193336(n+1)-A048146(A001065(n+1)+1+n)` -/
def P7277777906014414061.Spec : Prop :=
  ∀ n, P7277777906014414061.a n = A061765 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7277777906014414061.correct : P7277777906014414061.Spec := by
  intro n
  simp only [A061765, Nat.add_sub_cancel, A061765.P7277777906014414061.a, A061765.P1670125670375018520.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001065, A001065.P4097147489331274860.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A048146, A048146.P9985884013456677192.a, A193336, A193336.P7441199582202554829.a, A193337, A193337.P10860167010947937724.a, A000593, A000593.P10331878810394225172.f1, A000593.P10331878810394225172.a, A146076, A146076.P5513778411624192836.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A384050, A384050.P7808103291810137926.a, A000010, A000010.P4673923239450215316.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A061765

/-! ## A061765.P7040484288150322525

`A034448(∑{d}[1+n, #])`
-/

namespace A061765.P7040484288150322525
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034448 (∑ d ∈ Nat.divisors (f1 n), d)

end

end A061765.P7040484288150322525

namespace A061765

/-- `A034448(∑{d}[1+n, #])` -/
def P7040484288150322525.Spec : Prop :=
  ∀ n, P7040484288150322525.a n = A061765 (n + 1)

end A061765

/-! ## A061765.P14316495774990199371

`∑{d}[∑{d}[n+1, #], A254503(#)]`
-/

namespace A061765.P14316495774990199371
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A254503 d

end

end A061765.P14316495774990199371

namespace A061765

/-- `∑{d}[∑{d}[n+1, #], A254503(#)]` -/
def P14316495774990199371.Spec : Prop :=
  ∀ n, P14316495774990199371.a n = A061765 (n + 1)

end A061765

/-!
# A061766: a(1) = 4; a(n) = smallest composite number of the form k*a(n-1) + 1.

The programs for A061766, there is no canonical definition to state claims against.
-/

/-! ## A061766.P1244300650932077651

`A061767(a(n-1))` with `a(0)=4`
-/

namespace A061766.P1244300650932077651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A061767 (a (n - 1)).toNat

end

end A061766.P1244300650932077651

/-! ## A061766.P6825830605610767261

`record[A061767(a(A081805(n+1)))]` with `a(0)=4`
-/

namespace A061766.P6825830605610767261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f1 =>
  A061767 (f1 (A081805 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A061766.P6825830605610767261

/-! ## A061766.P5942432636320129688

`A002260(C(A080735(n+4), 2))`
-/

namespace A061766.P5942432636320129688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (Nat.choose (A080735 (n + 4)).toNat 2)

end

end A061766.P5942432636320129688

/-! ## A061766.P13214287493390341443

`A080735(n+4)-A330098(A025612(n+1))`
-/

namespace A061766.P13214287493390341443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080735 (n + 4) - A330098 (A025612 (n + 1)).toNat

end

end A061766.P13214287493390341443

/-! ## A061766.P2963125008720682261

`A080735(n+4)-A132199(A126646(n+2))`
-/

namespace A061766.P2963125008720682261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080735 (n + 4) - A132199 (A126646 (n + 2)).toNat

end

end A061766.P2963125008720682261

/-!
# A061767: a(n) = smallest composite number of the form k*n + 1.

The programs for A061767, there is no canonical definition to state claims against.
-/

/-! ## A061767.P5852590567531838449

`A113484(A187829(n+1))`
-/

namespace A061767.P5852590567531838449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113484 (A187829 (n + 1)).toNat

end

end A061767.P5852590567531838449

/-! ## A061767.P5403201596135717108

`A028240(n)!*A113484(n+1)`
-/

namespace A061767.P5403201596135717108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A028240 n).toNat : ℤ) * A113484 (n + 1)

end

end A061767.P5403201596135717108

/-! ## A061767.P9621470793951493009

`A113484(A077168(n))`
-/

namespace A061767.P9621470793951493009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113484 (A077168 n).toNat

end

end A061767.P9621470793951493009

/-!
# A061768: k is the least number such that k! is divisible by (k+1)^n.

The programs for A061768, there is no canonical definition to state claims against.
-/

/-! ## A061768.P5787911638597188624

`fp[A071637(n+1)]+1`
-/

namespace A061768.P5787911638597188624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071637 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A061768.P5787911638597188624

/-! ## A061768.P6887875627047250845

`fp[A011776(n+1)-1]`
-/

namespace A061768.P6887875627047250845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A061768.P6887875627047250845

/-! ## A061768.P17369228272196084848

`A092427(1+n)-1`
-/

namespace A061768.P17369228272196084848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092427 (1 + n) - 1

end

end A061768.P17369228272196084848

/-! ## A061768.P4067692618208274846

`Δ[∑[A092427(n)]-n]`
-/

namespace A061768.P4067692618208274846
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092427 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A061768.P4067692618208274846

/-! ## A061768.P5821742326196644673

`A023443(A092427(n+1))`
-/

namespace A061768.P5821742326196644673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A092427 (n + 1)).toNat

end

end A061768.P5821742326196644673

/-!
# A061769: The least number k = a(n) > a(n-1) for which k!/(k+1)^m for increasing m's.

The programs for A061769, there is no canonical definition to state claims against.
-/

/-! ## A061769.P11302945010872063359

`A011778(n+1)-1`
-/

namespace A061769.P11302945010872063359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011778 (n + 1) - 1

end

end A061769.P11302945010872063359

/-! ## A061769.P2872361999539337461

`A061768(A011776(a(n-1)+1))` with `a(0)=1`
-/

namespace A061769.P2872361999539337461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A061768 (A011776 (a (n - 1) + 1).toNat).toNat

end

end A061769.P2872361999539337461

/-! ## A061769.P15114105775534058127

`A127229(n+5)%A011778(n+1)`
-/

namespace A061769.P15114105775534058127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A127229 (n + 5)) (A011778 (n + 1))

end

end A061769.P15114105775534058127

/-! ## A061769.P1112279951503016056

`A023443(A011778(n+1))`
-/

namespace A061769.P1112279951503016056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A011778 (n + 1)).toNat

end

end A061769.P1112279951503016056

/-! ## A061769.P6074232674777593274

`A092427(A061770(n))-1`
-/

namespace A061769.P6074232674777593274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092427 (A061770 n).toNat - 1

end

end A061769.P6074232674777593274

/-!
# A061770: Numbers m = a(n) > a(n-1) such that there exists a smallest integer k > 1 such that k!/(k+1)^m is an integer.

The programs for A061770, there is no canonical definition to state claims against.
-/

/-! ## A061770.P14035869491897529751

`record[A011776(n+1)-C(2, n)]`
-/

namespace A061770.P14035869491897529751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (n + 1) - (Nat.choose 2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A061770.P14035869491897529751

/-! ## A061770.P13268545048758784081

`record[A011776(n+1)-A000007(n)]`
-/

namespace A061770.P13268545048758784081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (n + 1) - A000007 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A061770.P13268545048758784081

/-! ## A061770.P1818366483056853470

`record[A011776(n+1)-A010054(n)]`
-/

namespace A061770.P1818366483056853470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (n + 1) - A010054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A061770.P1818366483056853470

/-! ## A061770.P6896348285287815648

`record[A011776(n+1)-A198954(n)]`
-/

namespace A061770.P6896348285287815648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (n + 1) - A198954 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A061770.P6896348285287815648

/-! ## A061770.P14918037210320101118

`record[A011776(n+1)%A000041(n)]`
-/

namespace A061770.P14918037210320101118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A011776 (n + 1)) (A000041 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A061770.P14918037210320101118

/-!
# A061771: Primes p(k) such that p(k+1) - p(k) = 2^m for some m (smaller of a pair of consecutive primes which differ by a power of 2).

The programs for A061771, the canonical program `A061771.P16400527777204732721` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061771 has offset 1).

The definition of A061771 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3724 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A061771.P16400527777204732721

`A000040(1+eq[1, A100375(n+1)])`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A061771

/-- `A000040(1+eq[1, A100375(n+1)])` -/
def P16400527777204732721.Spec : Prop :=
  ∀ n, P16400527777204732721.a n = A061771 (n + 1)

theorem P16400527777204732721.correct : P16400527777204732721.Spec := by
  intro n
  simp only [A061771, Nat.add_sub_cancel]

end A061771

/-! ## A061771.P16265508576219675164

`eq[A000265(A013632(n)), A003415(n)]`
-/

namespace A061771.P16265508576219675164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A013632 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061771.P16265508576219675164

namespace A061771

/-- `eq[A000265(A013632(n)), A003415(n)]` -/
def P16265508576219675164.Spec : Prop :=
  ∀ n, (P16265508576219675164.a n : ℤ) = A061771 (n + 1)

end A061771

/-! ## A061771.P15193781661602167589

`eq[A007920(n), A129760(A013632(n))]`
-/

namespace A061771.P15193781661602167589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007920 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129760 (A013632 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061771.P15193781661602167589

namespace A061771

/-- `eq[A007920(n), A129760(A013632(n))]` -/
def P15193781661602167589.Spec : Prop :=
  ∀ n, (P15193781661602167589.a n : ℤ) = A061771 (n + 1)

end A061771

/-! ## A061771.P16528040790326118654

`eq[A000120(A166597(n)), A003415(n)]`
-/

namespace A061771.P16528040790326118654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A166597 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061771.P16528040790326118654

namespace A061771

/-- `eq[A000120(A166597(n)), A003415(n)]` -/
def P16528040790326118654.Spec : Prop :=
  ∀ n, (P16528040790326118654.a n : ℤ) = A061771 (n + 1)

end A061771

/-! ## A061771.P8029439308069115190

`eq[A003415(n), A347101(A166597(n+1))]`
-/

namespace A061771.P8029439308069115190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347101 (A166597 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A061771.P8029439308069115190

namespace A061771

/-- `eq[A003415(n), A347101(A166597(n+1))]` -/
def P8029439308069115190.Spec : Prop :=
  ∀ n, (P8029439308069115190.a n : ℤ) = A061771 (n + 1)

end A061771

/-!
# A061772: a(n) is the number of n-digit multiples of n.

The programs for A061772, the canonical program `A061772.P13620646421649794216` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061772 has offset 1).

The definition of A061772 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A061772.P13620646421649794216

`floor((10^(n+1)-1)/(n+1))-(ceil(10^n/(n+1))-ceil(acot(n)))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A061772

/-- `floor((10^(n+1)-1)/(n+1))-(ceil(10^n/(n+1))-ceil(acot(n)))` -/
def P13620646421649794216.Spec : Prop :=
  ∀ n, P13620646421649794216.a n = A061772 (n + 1)

theorem P13620646421649794216.correct : P13620646421649794216.Spec := by
  intro n
  simp only [A061772, Nat.add_sub_cancel]

end A061772

/-! ## A061772.P15198258218945991669

`floor(A063945(n+1)/A000005(5^n))`
-/

namespace A061772.P15198258218945991669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A063945 (n + 1) : ℚ) / (A000005 (5 ^ n) : ℚ)⌋

end

end A061772.P15198258218945991669

namespace A061772

/-- `floor(A063945(n+1)/A000005(5^n))` -/
def P15198258218945991669.Spec : Prop :=
  ∀ n, P15198258218945991669.a n = A061772 (n + 1)

end A061772

/-! ## A061772.P5350289724195367165

`floor(Δ[(10^n)%A219057(n+1)]/(n+1))`
-/

namespace A061772.P5350289724195367165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (10 ^ n : ℤ) (A219057 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (n + 1) - f1 n : ℚ) / (n + 1 : ℚ)⌋

end

end A061772.P5350289724195367165

namespace A061772

/-- `floor(Δ[(10^n)%A219057(n+1)]/(n+1))` -/
def P5350289724195367165.Spec : Prop :=
  ∀ n, P5350289724195367165.a n = A061772 (n + 1)

end A061772

/-!
# A061773: Triangle in which n-th row lists Matula-Goebel numbers for all rooted trees with n nodes.

The programs for A061773, there is no canonical definition to state claims against.
-/

/-! ## A061773.P15280210318919471601

`fo[A347620(n+1)-1]+1`
-/

namespace A061773.P15280210318919471601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347620 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A061773.P15280210318919471601

/-!
# A061774: (m-1)!, as m runs through the prime powers >= 1.

The programs for A061774, the canonical program `A061774.P2339286912223203709` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061774 has offset 1).

The definition of A061774 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000961, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A061774.P2339286912223203709

`(A000961(n+1)-1)!`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A061774

/-- `(A000961(n+1)-1)!` -/
def P2339286912223203709.Spec : Prop :=
  ∀ n, (P2339286912223203709.a n : ℤ) = A061774 (n + 1)

theorem P2339286912223203709.correct : P2339286912223203709.Spec := by
  intro n
  simp only [A061774, Nat.add_sub_cancel]

end A061774

/-! ## A061774.P9061506004669415652

`lt[∑{p}[n+1, gcd(n, #)], 2]!`
-/

namespace A061774.P9061506004669415652
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), Nat.gcd n p

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.nth (fun j => f1 j < f3 j) n)

end

end A061774.P9061506004669415652

namespace A061774

/-- `lt[∑{p}[n+1, gcd(n, #)], 2]!` -/
def P9061506004669415652.Spec : Prop :=
  ∀ n, (P9061506004669415652.a n : ℤ) = A061774 (n + 1)

end A061774

/-! ## A061774.P10257471471177450038

`lt[∑{e}[∏{p}[n+1, #], #], 2]!`
-/

namespace A061774.P10257471471177450038
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), p

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.nth (fun j => f1 j < f4 j) n)

end

end A061774.P10257471471177450038

namespace A061774

/-- `lt[∑{e}[∏{p}[n+1, #], #], 2]!` -/
def P10257471471177450038.Spec : Prop :=
  ∀ n, (P10257471471177450038.a n : ℤ) = A061774 (n + 1)

end A061774

/-! ## A061774.P7005920900129488179

`(lt[∑{p}[n, n-#], n]-1)!`
-/

namespace A061774.P7005920900129488179
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), ((n : ℤ) - (p : ℤ))

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial ((SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n : ℤ) - 1).toNat

end

end A061774.P7005920900129488179

namespace A061774

/-- `(lt[∑{p}[n, n-#], n]-1)!` -/
def P7005920900129488179.Spec : Prop :=
  ∀ n, (P7005920900129488179.a n : ℤ) = A061774 (n + 1)

end A061774

/-!
# A061775: Number of nodes in rooted tree with Matula-Goebel number n.

The programs for A061775, the canonical program `A061775.P427790365559022256` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061775 has offset 1).

The definition of A061775 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A196050, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A061775.P427790365559022256

`A196050(n+1)+1`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A061775

/-- `A196050(n+1)+1` -/
def P427790365559022256.Spec : Prop :=
  ∀ n, P427790365559022256.a n = A061775 (n + 1)

theorem P427790365559022256.correct : P427790365559022256.Spec := by
  intro n
  simp only [A061775, Nat.add_sub_cancel]

end A061775

/-! ## A061775.P2470514150971252818

`A091238(A091204(n+1))`
-/

namespace A061775.P2470514150971252818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091238 (A091204 (n + 1)).toNat

end

end A061775.P2470514150971252818

namespace A061775

/-- `A091238(A091204(n+1))` -/
def P2470514150971252818.Spec : Prop :=
  ∀ n, P2470514150971252818.a n = A061775 (n + 1)

end A061775

/-! ## A061775.P12654441238992325935

`A366386(n+1)+A317713(n+1)`
-/

namespace A061775.P12654441238992325935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366386 (n + 1) + A317713 (n + 1)

end

end A061775.P12654441238992325935

namespace A061775

/-- `A366386(n+1)+A317713(n+1)` -/
def P12654441238992325935.Spec : Prop :=
  ∀ n, P12654441238992325935.a n = A061775 (n + 1)

end A061775

/-! ## A061775.P1481018874788532062

`A358729(n+1)+A358552(n+1)`
-/

namespace A061775.P1481018874788532062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358729 (n + 1) + A358552 (n + 1)

end

end A061775.P1481018874788532062

namespace A061775

/-- `A358729(n+1)+A358552(n+1)` -/
def P1481018874788532062.Spec : Prop :=
  ∀ n, P1481018874788532062.a n = A061775 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1481018874788532062.correct : P1481018874788532062.Spec := by
  intro n
  simp only [A061775, Nat.add_sub_cancel, A061775.P1481018874788532062.a, A061775.P427790365559022256.a, A196050, A196050.P11943135614677890186.a, A358552, A358552.P818502783784525105.a, A358729, A358729.P14469414811249503562.a, A003963, A003963.P6853423646423809573.a, A109082, A109082.P2849542924064461301.a, A366385, A366385.P9857088472437292857.a, A052126, A052126.P1944428405920482243.a, A061395, A061395.P8431317036300486107.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A006530, A006530.P7497384957521200611.a, A023416, A023416.P8124303482289229133.a, A029837, A029837.P1050578713049589.a, A053645, A053645.P13234994043849603743.a, A087207, A087207.P11502774318173954539.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A061775

/-! ## A061775.P7338924255959610943

`A196068(n+1)-A196047(n+1)`
-/

namespace A061775.P7338924255959610943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196068 (n + 1) - A196047 (n + 1)

end

end A061775.P7338924255959610943

namespace A061775

/-- `A196068(n+1)-A196047(n+1)` -/
def P7338924255959610943.Spec : Prop :=
  ∀ n, P7338924255959610943.a n = A061775 (n + 1)

end A061775

/-! ## A061775.P6668694246133144302

`A109082(n+1)+A358729(n+1)+1`
-/

namespace A061775.P6668694246133144302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109082 (n + 1) + (A358729 (n + 1) + 1)

end

end A061775.P6668694246133144302

namespace A061775

/-- `A109082(n+1)+A358729(n+1)+1` -/
def P6668694246133144302.Spec : Prop :=
  ∀ n, P6668694246133144302.a n = A061775 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6668694246133144302.correct : P6668694246133144302.Spec := by
  intro n
  simp only [A061775, Nat.add_sub_cancel, A061775.P6668694246133144302.a, A061775.P427790365559022256.a, A109082, A109082.P2849542924064461301.a, A196050, A196050.P11943135614677890186.a, A358729, A358729.P14469414811249503562.a, A358552, A358552.P818502783784525105.a, A366385, A366385.P9857088472437292857.a, A003963, A003963.P6853423646423809573.a, A052126, A052126.P1944428405920482243.a, A061395, A061395.P8431317036300486107.a, A006530, A006530.P7497384957521200611.a, A029837, A029837.P1050578713049589.a, A087207, A087207.P11502774318173954539.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A061775

/-! ## A061775.P14621909320049277431

`A109129(n+1)+A366388(n+1)+1`
-/

namespace A061775.P14621909320049277431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109129 (n + 1) + (A366388 (n + 1) + 1)

end

end A061775.P14621909320049277431

namespace A061775

/-- `A109129(n+1)+A366388(n+1)+1` -/
def P14621909320049277431.Spec : Prop :=
  ∀ n, P14621909320049277431.a n = A061775 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14621909320049277431.correct : P14621909320049277431.Spec := by
  intro n
  simp only [A061775, Nat.add_sub_cancel, A061775.P14621909320049277431.a, A061775.P427790365559022256.a, A109129, A109129.P5306028924478752351.a, A196050, A196050.P11943135614677890186.a, A366388, A366388.P18222890006446978556.a, A324922, A324922.P11869538492641672189.f1, A324922.P11869538492641672189.a, A366385, A366385.P9857088472437292857.a, A003977, A003977.P11857829048812260673.f1, A003977.P11857829048812260673.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A052126, A052126.P1944428405920482243.a, A061395, A061395.P8431317036300486107.a, A003963, A003963.P6853423646423809573.a, A006530, A006530.P7497384957521200611.a, A029837, A029837.P1050578713049589.a, A087207, A087207.P11502774318173954539.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A061775

/-! ## A061775.P6323394003959441934

`A324923(n+1)+A366386(n+1)+1`
-/

namespace A061775.P6323394003959441934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324923 (n + 1) + (A366386 (n + 1) + 1)

end

end A061775.P6323394003959441934

namespace A061775

/-- `A324923(n+1)+A366386(n+1)+1` -/
def P6323394003959441934.Spec : Prop :=
  ∀ n, P6323394003959441934.a n = A061775 (n + 1)

end A061775

/-! ## A061775.P12013628580190177983

`A109129(n+1)+A028310(A342507(n+1))`
-/

namespace A061775.P12013628580190177983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109129 (n + 1) + A028310 (A342507 (n + 1)).toNat

end

end A061775.P12013628580190177983

namespace A061775

/-- `A109129(n+1)+A028310(A342507(n+1))` -/
def P12013628580190177983.Spec : Prop :=
  ∀ n, P12013628580190177983.a n = A061775 (n + 1)

end A061775

/-! ## A061775.P16160840139960208695

`A196047(n+1)+1-A196047(A003963(n+1))`
-/

namespace A061775.P16160840139960208695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196047 (n + 1) + (1 - A196047 (A003963 (n + 1)).toNat)

end

end A061775.P16160840139960208695

namespace A061775

/-- `A196047(n+1)+1-A196047(A003963(n+1))` -/
def P16160840139960208695.Spec : Prop :=
  ∀ n, P16160840139960208695.a n = A061775 (n + 1)

end A061775

/-! ## A061775.P16402883871292739303

`Δ[A325544(n)]+1`
-/

namespace A061775.P16402883871292739303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325544 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A061775.P16402883871292739303

namespace A061775

/-- `Δ[A325544(n)]+1` -/
def P16402883871292739303.Spec : Prop :=
  ∀ n, P16402883871292739303.a n = A061775 (n + 1)

end A061775

/-! ## A061775.P13384947495519350301

`A196050(Δ[2*∑[n]])`
-/

namespace A061775.P13384947495519350301
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196050 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A061775.P13384947495519350301

namespace A061775

/-- `A196050(Δ[2*∑[n]])` -/
def P13384947495519350301.Spec : Prop :=
  ∀ n, P13384947495519350301.a n = A061775 (n + 1)

end A061775

/-! ## A061775.P16773646051245597799

`A342507(2*(n+1))+A109129(n+1)`
-/

namespace A061775.P16773646051245597799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342507 (2 * (n + 1)) + A109129 (n + 1)

end

end A061775.P16773646051245597799

namespace A061775

/-- `A342507(2*(n+1))+A109129(n+1)` -/
def P16773646051245597799.Spec : Prop :=
  ∀ n, P16773646051245597799.a n = A061775 (n + 1)

end A061775

/-! ## A061775.P9572135389804807881

`A206494(2*(n+1))/A206494(n+1)`
-/

namespace A061775.P9572135389804807881
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A206494 (2 * (n + 1)) : ℚ) / (A206494 (n + 1) : ℚ)

end

end A061775.P9572135389804807881

namespace A061775

/-- `A206494(2*(n+1))/A206494(n+1)` -/
def P9572135389804807881.Spec : Prop :=
  ∀ n, P9572135389804807881.a n = (A061775 (n + 1) : ℚ)

end A061775

/-! ## A061775.P4837252177005705311

`A196047(A000040(n+1))-A196047(n+1)`
-/

namespace A061775.P4837252177005705311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196047 (A000040 (n + 1)).toNat - A196047 (n + 1)

end

end A061775.P4837252177005705311

namespace A061775

/-- `A196047(A000040(n+1))-A196047(n+1)` -/
def P4837252177005705311.Spec : Prop :=
  ∀ n, P4837252177005705311.a n = A061775 (n + 1)

end A061775

/-! ## A061775.P8366411735897201567

`∑{e}[A324922(n+1), #]+1`
-/

namespace A061775.P8366411735897201567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324922 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p + 1

end

end A061775.P8366411735897201567

namespace A061775

/-- `∑{e}[A324922(n+1), #]+1` -/
def P8366411735897201567.Spec : Prop :=
  ∀ n, (P8366411735897201567.a n : ℤ) = A061775 (n + 1)

end A061775

/-! ## A061775.P3604796680234562137

`A001222(A324922(n+1))+1`
-/

namespace A061775.P3604796680234562137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A324922 (n + 1)).toNat + 1

end

end A061775.P3604796680234562137

namespace A061775

/-- `A001222(A324922(n+1))+1` -/
def P3604796680234562137.Spec : Prop :=
  ∀ n, P3604796680234562137.a n = A061775 (n + 1)

end A061775

/-! ## A061775.P16095211751902900462

`A196068(n+1)-(A343006(n+1)+A196048(n+1))`
-/

namespace A061775.P16095211751902900462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196068 (n + 1) - (A343006 (n + 1) + A196048 (n + 1))

end

end A061775.P16095211751902900462

namespace A061775

/-- `A196068(n+1)-(A343006(n+1)+A196048(n+1))` -/
def P16095211751902900462.Spec : Prop :=
  ∀ n, P16095211751902900462.a n = A061775 (n + 1)

end A061775

/-!
# A061776: Start with a single triangle; at n-th generation add a triangle at each vertex, allowing triangles to overlap; sequence gives number of triangles in n-th generation.

The programs for A061776, the canonical program `A061776.P6419063357440924845` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061776 has offset 0).

The definition of A061776 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A061776.P1372692424378666255

`ogf((1+2x+x^2+2x^3)/(1-x-2x^2+2x^3))`
-/

namespace A061776.P1372692424378666255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 1, 2] [1, -1, -2, 2] n

end

end A061776.P1372692424378666255

namespace A061776

/-- `ogf((1+2x+x^2+2x^3)/(1-x-2x^2+2x^3))` -/
def P1372692424378666255.Spec : Prop :=
  ∀ n, P1372692424378666255.a n = A061776 n

/-- Found by the tactic `generating_function`. -/
theorem P1372692424378666255.correct : P1372692424378666255.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A061776, Nat.add_sub_cancel, A061776.P1372692424378666255.a, A061776.P6419063357440924845.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A061776

/-! ## A061776.P6419063357440924845

`a(n-1)+2*a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=3, a(2)=6, a(3)=12`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A061776

/-- `a(n-1)+2*a(n-2)-2*a(n-3)` -/
def P6419063357440924845.Spec : Prop :=
  ∀ n, P6419063357440924845.a n = A061776 n

theorem P6419063357440924845.correct : P6419063357440924845.Spec := by
  intro n
  simp only [A061776]

end A061776

/-! ## A061776.P17056034494370330646

`record[2*T(n-1,k)+6]` with `a(0)=1, a(1)=3`
-/

namespace A061776.P17056034494370330646
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  2 * SequenceMachineLib.triUp f1 n + 6

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A061776.P17056034494370330646

namespace A061776

/-- `record[2*T(n-1,k)+6]` -/
def P17056034494370330646.Spec : Prop :=
  ∀ n, (P17056034494370330646.a n : ℤ) = A061776 n

end A061776

/-! ## A061776.P11662527817598157884

`record[6+T(n-1,k)+T(n-1,k)]` with `a(0)=1, a(1)=3`
-/

namespace A061776.P11662527817598157884
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  6 + SequenceMachineLib.triUp f1 n + SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A061776.P11662527817598157884

namespace A061776

/-- `record[6+T(n-1,k)+T(n-1,k)]` -/
def P11662527817598157884.Spec : Prop :=
  ∀ n, (P11662527817598157884.a n : ℤ) = A061776 n

end A061776

/-! ## A061776.P1559972319739011800

`record[6+2*T(n-1,k-1)]` with `a(0)=1, a(1)=0, a(2)=3`
-/

namespace A061776.P1559972319739011800
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 3] fun n f1 =>
  6 + 2 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A061776.P1559972319739011800

namespace A061776

/-- `record[6+2*T(n-1,k-1)]` -/
def P1559972319739011800.Spec : Prop :=
  ∀ n, (P1559972319739011800.a n : ℤ) = A061776 n

end A061776

/-! ## A061776.P17763492393055959743

`∑[ogf((1+2x+x^2+2x^3)/(1-2x^2))]`
-/

namespace A061776.P17763492393055959743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 1, 2] [1, 0, -2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061776.P17763492393055959743

namespace A061776

/-- `∑[ogf((1+2x+x^2+2x^3)/(1-2x^2))]` -/
def P17763492393055959743.Spec : Prop :=
  ∀ n, P17763492393055959743.a n = A061776 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17763492393055959743.correct : P17763492393055959743.Spec := by
  sequence_tactic Tactics.keepers_merged [A061776] [A061776.P17763492393055959743.f1, A061776.P17763492393055959743.a, A061776.P6419063357440924845.a] []

end A061776

/-! ## A061776.P9992965042499958203

`2*(3+a(n-2))` with `a(0)=1, a(1)=3, a(2)=6`
-/

namespace A061776.P9992965042499958203
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 6] fun n a =>
  2 * (3 + a (n - 2))

end

end A061776.P9992965042499958203

namespace A061776

/-- `2*(3+a(n-2))` -/
def P9992965042499958203.Spec : Prop :=
  ∀ n, (P9992965042499958203.a n : ℤ) = A061776 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9992965042499958203.correct : P9992965042499958203.Spec := by
  sequence_tactic Tactics.keepers_merged [A061776] [A061776.P9992965042499958203.a, A061776.P6419063357440924845.a] []

end A061776

/-! ## A061776.P8926945410111614575

`∑[2*a(n-2)]` with `a(0)=1, a(1)=2, a(2)=3, a(3)=6`
-/

namespace A061776.P8926945410111614575
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 3, 6] fun n f1 =>
  2 * f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061776.P8926945410111614575

namespace A061776

/-- `∑[2*a(n-2)]` -/
def P8926945410111614575.Spec : Prop :=
  ∀ n, (P8926945410111614575.a n : ℤ) = A061776 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8926945410111614575.correct : P8926945410111614575.Spec := by
  sequence_tactic Tactics.keepers_merged [A061776] [A061776.P8926945410111614575.f1, A061776.P8926945410111614575.a, A061776.P6419063357440924845.a] []

end A061776

/-! ## A061776.P12531582847466167379

`lcm(6, xor(1, a(n-2)+2))` with `a(0)=1, a(1)=3`
-/

namespace A061776.P12531582847466167379
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  Nat.lcm 6 (Nat.xor 1 (a (n - 2) + 2))

end

end A061776.P12531582847466167379

namespace A061776

/-- `lcm(6, xor(1, a(n-2)+2))` -/
def P12531582847466167379.Spec : Prop :=
  ∀ n, (P12531582847466167379.a n : ℤ) = A061776 n

end A061776

/-! ## A061776.P4016048712476568161

`a(n-2)+a(n-2)+6` with `a(0)=1, a(1)=3, a(2)=6`
-/

namespace A061776.P4016048712476568161
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 6] fun n a =>
  a (n - 2) + (a (n - 2) + 6)

end

end A061776.P4016048712476568161

namespace A061776

/-- `a(n-2)+a(n-2)+6` -/
def P4016048712476568161.Spec : Prop :=
  ∀ n, (P4016048712476568161.a n : ℤ) = A061776 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4016048712476568161.correct : P4016048712476568161.Spec := by
  sequence_tactic Tactics.keepers_merged [A061776] [A061776.P4016048712476568161.a, A061776.P6419063357440924845.a] []

end A061776

/-! ## A061776.P643017653669999900

`2*(3-(a(n-1)%2-a(n-2)))` with `a(0)=1, a(1)=3`
-/

namespace A061776.P643017653669999900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 * (3 - (Int.tmod (a (n - 1)) 2 - a (n - 2)))

end

end A061776.P643017653669999900

namespace A061776

/-- `2*(3-(a(n-1)%2-a(n-2)))` -/
def P643017653669999900.Spec : Prop :=
  ∀ n, P643017653669999900.a n = A061776 n

end A061776

/-! ## A061776.P11446295461788021277

`∏[A000005(a(n-2))]+a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A061776.P11446295461788021277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  A000005 (f1 (n - 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  ∏ j ∈ Finset.range (n + 1), f1 j + a (n - 1)

end

end A061776.P11446295461788021277

namespace A061776

/-- `∏[A000005(a(n-2))]+a(n-1)` -/
def P11446295461788021277.Spec : Prop :=
  ∀ n, P11446295461788021277.a n = A061776 n

end A061776

/-! ## A061776.P7357209687580610327

`A131575(n)+∑[2*A131572(n)]`
-/

namespace A061776.P7357209687580610327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A131572 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131575 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061776.P7357209687580610327

namespace A061776

/-- `A131575(n)+∑[2*A131572(n)]` -/
def P7357209687580610327.Spec : Prop :=
  ∀ n, P7357209687580610327.a n = A061776 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7357209687580610327.correct : P7357209687580610327.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061776] [A061776.P7357209687580610327.f1, A061776.P7357209687580610327.a, A061776.P6419063357440924845.a] [A131572, A131572.P9577111679709135137.a, A131575, A131575.P55044588801403838.a]

end A061776

/-! ## A061776.P15197051661314642302

`A354788(n+1)+A354788(n)-A131572(n)`
-/

namespace A061776.P15197051661314642302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354788 (n + 1) + (A354788 n - A131572 n)

end

end A061776.P15197051661314642302

namespace A061776

/-- `A354788(n+1)+A354788(n)-A131572(n)` -/
def P15197051661314642302.Spec : Prop :=
  ∀ n, P15197051661314642302.a n = A061776 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15197051661314642302.correct : P15197051661314642302.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061776] [A061776.P15197051661314642302.a, A061776.P6419063357440924845.a] [A131572, A131572.P9577111679709135137.a, A354788, A354788.P1745640906997143074.a]

end A061776

/-! ## A061776.P9769883377914706424

`A060482(n+2)+A354788(n)-A016116(n)`
-/

namespace A061776.P9769883377914706424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060482 (n + 2) + (A354788 n - A016116 n)

end

end A061776.P9769883377914706424

namespace A061776

/-- `A060482(n+2)+A354788(n)-A016116(n)` -/
def P9769883377914706424.Spec : Prop :=
  ∀ n, P9769883377914706424.a n = A061776 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9769883377914706424.correct : P9769883377914706424.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061776] [A061776.P9769883377914706424.a, A061776.P6419063357440924845.a] [A016116, A016116.P661627231399665482.a, A060482, A060482.P16684208834301054037.a, A354788, A354788.P1745640906997143074.a]

end A061776

/-! ## A061776.P10155004123811563447

`A060482(n+2)+A136252(n)-A164090(n+1)`
-/

namespace A061776.P10155004123811563447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060482 (n + 2) + (A136252 n - A164090 (n + 1))

end

end A061776.P10155004123811563447

namespace A061776

/-- `A060482(n+2)+A136252(n)-A164090(n+1)` -/
def P10155004123811563447.Spec : Prop :=
  ∀ n, P10155004123811563447.a n = A061776 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10155004123811563447.correct : P10155004123811563447.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061776] [A061776.P10155004123811563447.a, A061776.P6419063357440924845.a] [A060482, A060482.P16684208834301054037.a, A136252, A136252.P7551971410749650697.a, A164090, A164090.P6257059095248151761.a]

end A061776

/-! ## A061776.P12058412145041947654

`A347789(n+1)+A060482(n+2)-A052955(n)`
-/

namespace A061776.P12058412145041947654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347789 (n + 1) + (A060482 (n + 2) - A052955 n)

end

end A061776.P12058412145041947654

namespace A061776

/-- `A347789(n+1)+A060482(n+2)-A052955(n)` -/
def P12058412145041947654.Spec : Prop :=
  ∀ n, P12058412145041947654.a n = A061776 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12058412145041947654.correct : P12058412145041947654.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061776] [A061776.P12058412145041947654.a, A061776.P6419063357440924845.a] [A052955, A052955.P5313474801376957548.a, A060482, A060482.P16684208834301054037.a, A347789, A347789.P16837584105902591356.a]

end A061776

/-! ## A061776.P15863978599847198485

`A027383(n+1)+A060482(n+2)-A209721(n+1)`
-/

namespace A061776.P15863978599847198485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027383 (n + 1) + (A060482 (n + 2) - A209721 (n + 1))

end

end A061776.P15863978599847198485

namespace A061776

/-- `A027383(n+1)+A060482(n+2)-A209721(n+1)` -/
def P15863978599847198485.Spec : Prop :=
  ∀ n, P15863978599847198485.a n = A061776 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15863978599847198485.correct : P15863978599847198485.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061776] [A061776.P15863978599847198485.a, A061776.P6419063357440924845.a] [A027383, A027383.P10469167402787846246.a, A060482, A060482.P16684208834301054037.a, A209721, A209721.P2895894640332789596.a]

end A061776

/-! ## A061776.P5456016693001202501

`A063757(n)-A131572(n)`
-/

namespace A061776.P5456016693001202501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063757 n - A131572 n

end

end A061776.P5456016693001202501

namespace A061776

/-- `A063757(n)-A131572(n)` -/
def P5456016693001202501.Spec : Prop :=
  ∀ n, P5456016693001202501.a n = A061776 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5456016693001202501.correct : P5456016693001202501.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061776] [A061776.P5456016693001202501.a, A061776.P6419063357440924845.a] [A063757, A063757.P10025757676693359246.a, A131572, A131572.P9577111679709135137.a]

end A061776

/-! ## A061776.P6852517787250903509

`∑[A063759(n)]-A131572(n)`
-/

namespace A061776.P6852517787250903509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063759 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A131572 n

end

end A061776.P6852517787250903509

namespace A061776

/-- `∑[A063759(n)]-A131572(n)` -/
def P6852517787250903509.Spec : Prop :=
  ∀ n, P6852517787250903509.a n = A061776 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6852517787250903509.correct : P6852517787250903509.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061776] [A061776.P6852517787250903509.f1, A061776.P6852517787250903509.a, A061776.P6419063357440924845.a] [A063759, A063759.P13169766541335737416.a, A131572, A131572.P9577111679709135137.a]

end A061776

/-!
# A061777: Start with a single triangle; at n-th generation add a triangle at each vertex, allowing triangles to overlap; sequence gives total population of triangles at n-th generation.

The programs for A061777, the canonical program `A061777.P5924743191704226321` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061777 has offset 0).

The definition of A061777 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A061777.P2643159138804091720

`2*a(n-2)+(3*n-2)/(3*n-5)*(a(n-1)-2*a(n-3))` with `a(0)=1, a(1)=4, a(2)=10`
-/

namespace A061777.P2643159138804091720
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 4, 10] fun n a =>
  2 * a (n - 2) + ((3 * n : ℤ) - 2 : ℚ) / ((3 * n : ℤ) - 5 : ℚ) * (a (n - 1) - 2 * a (n - 3))

end

end A061777.P2643159138804091720

namespace A061777

/-- `2*a(n-2)+(3*n-2)/(3*n-5)*(a(n-1)-2*a(n-3))` -/
def P2643159138804091720.Spec : Prop :=
  ∀ n, P2643159138804091720.a n = (A061777 n : ℚ)

end A061777

/-! ## A061777.P8069750745624139534

`ogf((1+2x+x^2+2x^3)/(1-2x-x^2+4x^3-2x^4))`
-/

namespace A061777.P8069750745624139534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 1, 2] [1, -2, -1, 4, -2] n

end

end A061777.P8069750745624139534

namespace A061777

/-- `ogf((1+2x+x^2+2x^3)/(1-2x-x^2+4x^3-2x^4))` -/
def P8069750745624139534.Spec : Prop :=
  ∀ n, P8069750745624139534.a n = A061777 n

/-- Found by the tactic `generating_function`. -/
theorem P8069750745624139534.correct : P8069750745624139534.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A061777, Nat.add_sub_cancel, A061777.P8069750745624139534.a, A061777.P5924743191704226321.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A061777

/-! ## A061777.P5924743191704226321

`2*a(n-1)+a(n-2)-4*a(n-3)+2*a(n-4)` with `a(0)=1, a(1)=4, a(2)=10, a(3)=22`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A061777

/-- `2*a(n-1)+a(n-2)-4*a(n-3)+2*a(n-4)` -/
def P5924743191704226321.Spec : Prop :=
  ∀ n, P5924743191704226321.a n = A061777 n

theorem P5924743191704226321.correct : P5924743191704226321.Spec := by
  intro n
  simp only [A061777]

end A061777

/-! ## A061777.P15914992007754553744

`∑[2*(a(n-2)+3)]` with `a(0)=1, a(1)=3, a(2)=6`
-/

namespace A061777.P15914992007754553744
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 6] fun n f1 =>
  2 * (f1 (n - 2) + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061777.P15914992007754553744

namespace A061777

/-- `∑[2*(a(n-2)+3)]` -/
def P15914992007754553744.Spec : Prop :=
  ∀ n, (P15914992007754553744.a n : ℤ) = A061777 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15914992007754553744.correct : P15914992007754553744.Spec := by
  sequence_tactic Tactics.keepers_merged [A061777] [A061777.P15914992007754553744.f1, A061777.P15914992007754553744.a, A061777.P5924743191704226321.a] []

end A061777

/-! ## A061777.P15846903875999614328

`∑[∑[2*a(n-2)]]` with `a(0)=1, a(1)=2, a(2)=3, a(3)=6`
-/

namespace A061777.P15846903875999614328
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 3, 6] fun n f2 =>
  2 * f2 (n - 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061777.P15846903875999614328

namespace A061777

/-- `∑[∑[2*a(n-2)]]` -/
def P15846903875999614328.Spec : Prop :=
  ∀ n, (P15846903875999614328.a n : ℤ) = A061777 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15846903875999614328.correct : P15846903875999614328.Spec := by
  sequence_tactic Tactics.keepers_merged [A061777] [A061777.P15846903875999614328.f2, A061777.P15846903875999614328.f1, A061777.P15846903875999614328.a, A061777.P5924743191704226321.a] []

end A061777

/-! ## A061777.P8367713871054624780

`2*(3*n+a(n-2)-2)` with `a(0)=1, a(1)=4`
-/

namespace A061777.P8367713871054624780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  2 * ((3 * n : ℤ) + (a (n - 2) - 2))

end

end A061777.P8367713871054624780

namespace A061777

/-- `2*(3*n+a(n-2)-2)` -/
def P8367713871054624780.Spec : Prop :=
  ∀ n, P8367713871054624780.a n = A061777 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8367713871054624780.correct : P8367713871054624780.Spec := by
  sequence_tactic Tactics.keepers_merged [A061777] [A061777.P8367713871054624780.a, A061777.P5924743191704226321.a] []

end A061777

/-! ## A061777.P16231622774426287760

`2*(3*n-(2-a(n-2)))` with `a(0)=1, a(1)=4`
-/

namespace A061777.P16231622774426287760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  2 * ((3 * n : ℤ) - (2 - a (n - 2)))

end

end A061777.P16231622774426287760

namespace A061777

/-- `2*(3*n-(2-a(n-2)))` -/
def P16231622774426287760.Spec : Prop :=
  ∀ n, P16231622774426287760.a n = A061777 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16231622774426287760.correct : P16231622774426287760.Spec := by
  sequence_tactic Tactics.keepers_merged [A061777] [A061777.P16231622774426287760.a, A061777.P5924743191704226321.a] []

end A061777

/-! ## A061777.P16198938912164916448

`∑[a(n-2)+a(n-2)+6]` with `a(0)=1, a(1)=3, a(2)=6`
-/

namespace A061777.P16198938912164916448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 6] fun n f1 =>
  f1 (n - 2) + (f1 (n - 2) + 6)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061777.P16198938912164916448

namespace A061777

/-- `∑[a(n-2)+a(n-2)+6]` -/
def P16198938912164916448.Spec : Prop :=
  ∀ n, (P16198938912164916448.a n : ℤ) = A061777 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16198938912164916448.correct : P16198938912164916448.Spec := by
  sequence_tactic Tactics.keepers_merged [A061777] [A061777.P16198938912164916448.f1, A061777.P16198938912164916448.a, A061777.P5924743191704226321.a] []

end A061777

/-! ## A061777.P18415000259322393902

`∑[A061776(n)]`
-/

namespace A061777.P18415000259322393902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061776 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061777.P18415000259322393902

namespace A061777

/-- `∑[A061776(n)]` -/
def P18415000259322393902.Spec : Prop :=
  ∀ n, P18415000259322393902.a n = A061777 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18415000259322393902.correct : P18415000259322393902.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061777] [A061777.P18415000259322393902.f1, A061777.P18415000259322393902.a, A061777.P5924743191704226321.a] [A061776, A061776.P6419063357440924845.a]

end A061777

/-! ## A061777.P3444926329211091753

`∑[3*(A052955(n)-1)]+1`
-/

namespace A061777.P3444926329211091753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A052955 n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A061777.P3444926329211091753

namespace A061777

/-- `∑[3*(A052955(n)-1)]+1` -/
def P3444926329211091753.Spec : Prop :=
  ∀ n, P3444926329211091753.a n = A061777 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3444926329211091753.correct : P3444926329211091753.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061777] [A061777.P3444926329211091753.f1, A061777.P3444926329211091753.a, A061777.P5924743191704226321.a] [A052955, A052955.P5313474801376957548.a]

end A061777

/-! ## A061777.P11891361662220650929

`∑[∑[A063759(n)]-A131572(n)]`
-/

namespace A061777.P11891361662220650929
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063759 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A131572 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061777.P11891361662220650929

namespace A061777

/-- `∑[∑[A063759(n)]-A131572(n)]` -/
def P11891361662220650929.Spec : Prop :=
  ∀ n, P11891361662220650929.a n = A061777 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11891361662220650929.correct : P11891361662220650929.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061777] [A061777.P11891361662220650929.f2, A061777.P11891361662220650929.f1, A061777.P11891361662220650929.a, A061777.P5924743191704226321.a] [A063759, A063759.P13169766541335737416.a, A131572, A131572.P9577111679709135137.a]

end A061777

/-! ## A061777.P9470428290233567750

`∑[2*A099942(n)]-A099942(n)`
-/

namespace A061777.P9470428290233567750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A099942 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A099942 n

end

end A061777.P9470428290233567750

namespace A061777

/-- `∑[2*A099942(n)]-A099942(n)` -/
def P9470428290233567750.Spec : Prop :=
  ∀ n, P9470428290233567750.a n = A061777 n

end A061777

/-! ## A061777.P10709763892533441131

`A247903(n)+A247903(n)-A247619(n)`
-/

namespace A061777.P10709763892533441131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247903 n + (A247903 n - A247619 n)

end

end A061777.P10709763892533441131

namespace A061777

/-- `A247903(n)+A247903(n)-A247619(n)` -/
def P10709763892533441131.Spec : Prop :=
  ∀ n, P10709763892533441131.a n = A061777 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10709763892533441131.correct : P10709763892533441131.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061777] [A061777.P10709763892533441131.a, A061777.P5924743191704226321.a] [A247619, A247619.P7380383791181226722.a, A247903, A247903.P6717913669892192534.a, A027383, A027383.P10469167402787846246.a]

end A061777

/-! ## A061777.P7462074280641214523

`(A247905(n)+1)/2`
-/

namespace A061777.P7462074280641214523
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A247905 n + 1 : ℚ) / 2

end

end A061777.P7462074280641214523

namespace A061777

/-- `(A247905(n)+1)/2` -/
def P7462074280641214523.Spec : Prop :=
  ∀ n, P7462074280641214523.a n = (A061777 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7462074280641214523.correct : P7462074280641214523.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061777] [A061777.P7462074280641214523.a, A061777.P5924743191704226321.a] [A247905, A247905.P5380540676079125116.a]

end A061777

/-! ## A061777.P9049278107810701747

`A247619(n)-(A247905(n)-A247903(n))`
-/

namespace A061777.P9049278107810701747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247619 n - (A247905 n - A247903 n)

end

end A061777.P9049278107810701747

namespace A061777

/-- `A247619(n)-(A247905(n)-A247903(n))` -/
def P9049278107810701747.Spec : Prop :=
  ∀ n, P9049278107810701747.a n = A061777 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9049278107810701747.correct : P9049278107810701747.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061777] [A061777.P9049278107810701747.a, A061777.P5924743191704226321.a] [A247619, A247619.P7380383791181226722.a, A247903, A247903.P6717913669892192534.a, A247905, A247905.P5380540676079125116.a, A027383, A027383.P10469167402787846246.a]

end A061777

/-! ## A061777.P6282226905541671033

`2*A247903(n)-A247619(n)`
-/

namespace A061777.P6282226905541671033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A247903 n - A247619 n

end

end A061777.P6282226905541671033

namespace A061777

/-- `2*A247903(n)-A247619(n)` -/
def P6282226905541671033.Spec : Prop :=
  ∀ n, P6282226905541671033.a n = A061777 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6282226905541671033.correct : P6282226905541671033.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A061777] [A061777.P6282226905541671033.a, A061777.P5924743191704226321.a] [A247619, A247619.P7380383791181226722.a, A247903, A247903.P6717913669892192534.a, A027383, A027383.P10469167402787846246.a]

end A061777

/-! ## A061777.P13614821260256855141

`∑[∑[A111286(n+1)/A016116(n)]]`
-/

namespace A061777.P13614821260256855141
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A111286 (n + 1) : ℚ) / (A016116 n : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061777.P13614821260256855141

namespace A061777

/-- `∑[∑[A111286(n+1)/A016116(n)]]` -/
def P13614821260256855141.Spec : Prop :=
  ∀ n, P13614821260256855141.a n = (A061777 n : ℚ)

end A061777

/-!
# A061778: a(n) = Product_{j=0..floor(n/2)} binomial(n,j).

The programs for A061778, there is no canonical definition to state claims against.
-/

/-! ## A061778.P7952110340551398994

`A090447(∑[or(1, n+1)])`
-/

namespace A061778.P7952110340551398994
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090447 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A061778.P7952110340551398994

/-! ## A061778.P14011151626536968869

`A001142(n+1)/A208653(n+2)`
-/

namespace A061778.P14011151626536968869
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001142 (n + 1) : ℚ) / (A208653 (n + 2) : ℚ)

end

end A061778.P14011151626536968869

/-!
# A061779: Primes p such that q-p = 22, where q is the next prime after p.

The programs for A061779, there is no canonical definition to state claims against.
-/

/-! ## A061779.P2605129825965127970

`A098976(1+n)-22`
-/

namespace A061779.P2605129825965127970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098976 (1 + n) - 22

end

end A061779.P2605129825965127970

/-! ## A061779.P9975597018961127613

`p?[A164513(n+1)+22]-22`
-/

namespace A061779.P9975597018961127613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164513 (n + 1) + 22

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 22

end

end A061779.P9975597018961127613

/-! ## A061779.P13928486036222731961

`∩[A164513(n+1), A242476(n+1)]`
-/

namespace A061779.P13928486036222731961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164513 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242476 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A061779.P13928486036222731961

/-! ## A061779.P14604826500129057339

`A000040(A320709(n+1))`
-/

namespace A061779.P14604826500129057339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A320709 (n + 1)).toNat

end

end A061779.P14604826500129057339

/-! ## A061779.P1560462130148130598

`A008578(A320709(n+1)+1)`
-/

namespace A061779.P1560462130148130598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A320709 (n + 1) + 1).toNat

end

end A061779.P1560462130148130598

/-! ## A061779.P1982424531390464573

`A175787(A320709(n+1)+1)`
-/

namespace A061779.P1982424531390464573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175787 (A320709 (n + 1) + 1).toNat

end

end A061779.P1982424531390464573

/-! ## A061779.P7960403497603597924

`A045319(A320709(n+1)-1)`
-/

namespace A061779.P7960403497603597924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A320709 (n + 1) - 1).toNat

end

end A061779.P7960403497603597924

/-! ## A061779.P13140456172212942897

`A045344(A320709(n+1)-1)`
-/

namespace A061779.P13140456172212942897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (A320709 (n + 1) - 1).toNat

end

end A061779.P13140456172212942897

/-! ## A061779.P15785070310731314258

`A065091(A320709(n+1)-1)`
-/

namespace A061779.P15785070310731314258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A320709 (n + 1) - 1).toNat

end

end A061779.P15785070310731314258

/-! ## A061779.P9723597233875744927

`A004139(A320709(n+1)-2)`
-/

namespace A061779.P9723597233875744927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (A320709 (n + 1) - 2).toNat

end

end A061779.P9723597233875744927

/-! ## A061779.P7212284999139493923

`∑{d}[A320709(n+1), A007444(#)]`
-/

namespace A061779.P7212284999139493923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320709 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A007444 d

end

end A061779.P7212284999139493923

/-! ## A061779.P8350880799631842607

`A001747(A320709(n+1)+1)/2`
-/

namespace A061779.P8350880799631842607
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001747 (A320709 (n + 1) + 1).toNat : ℚ) / 2

end

end A061779.P8350880799631842607

/-! ## A061779.P16465026678685061609

`A006093(A320709(n+1)+1)-21`
-/

namespace A061779.P16465026678685061609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (A320709 (n + 1) + 1).toNat - 21

end

end A061779.P16465026678685061609

/-! ## A061779.P17103827093491607623

`A151799(A098976(n+1))`
-/

namespace A061779.P17103827093491607623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (A098976 (n + 1)).toNat

end

end A061779.P17103827093491607623

/-! ## A061779.P1099841884277594377

`record[A006530(A164513(abs(1-n)+1)+22)]-22`
-/

namespace A061779.P1099841884277594377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A164513 (|1 - (n : ℤ)| + 1).toNat + 22).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - 22

end

end A061779.P1099841884277594377

/-!
# A061780: Number of solutions to x + y + z = 0 mod (2n+1) such that x,y,z are units modulo 2n+1, i.e., gcd(x, 2n+1) = gcd(y, 2n+1) = gcd(z, 2n+1) = 1.

The programs for A061780, the canonical program `A061780.P5646685799009453226` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061780 has offset 1).

The definition of A061780 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A061780.P5646685799009453226

`A000010(2*n+3)*A070554(n+1)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A061780

/-- `A000010(2*n+3)*A070554(n+1)` -/
def P5646685799009453226.Spec : Prop :=
  ∀ n, P5646685799009453226.a n = A061780 (n + 1)

theorem P5646685799009453226.correct : P5646685799009453226.Spec := by
  intro n
  simp only [A061780, Nat.add_sub_cancel]

end A061780

/-! ## A061780.P10773785664363091580

`A037225(n+1)*A184997(2*n+3)`
-/

namespace A061780.P10773785664363091580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037225 (n + 1) * A184997 (2 * n + 3)

end

end A061780.P10773785664363091580

namespace A061780

/-- `A037225(n+1)*A184997(2*n+3)` -/
def P10773785664363091580.Spec : Prop :=
  ∀ n, P10773785664363091580.a n = A061780 (n + 1)

end A061780

/-! ## A061780.P6130810493943356796

`A070554(n+1)*A232626(2*n+3)`
-/

namespace A061780.P6130810493943356796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070554 (n + 1) * A232626 (2 * n + 3)

end

end A061780.P6130810493943356796

namespace A061780

/-- `A070554(n+1)*A232626(2*n+3)` -/
def P6130810493943356796.Spec : Prop :=
  ∀ n, P6130810493943356796.a n = A061780 (n + 1)

end A061780

/-! ## A061780.P13261438914294968648

`A000010(2*n+3)*A002472(2*n+3)`
-/

namespace A061780.P13261438914294968648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (2 * n + 3) * A002472 (2 * n + 3)

end

end A061780.P13261438914294968648

namespace A061780

/-- `A000010(2*n+3)*A002472(2*n+3)` -/
def P13261438914294968648.Spec : Prop :=
  ∀ n, P13261438914294968648.a n = A061780 (n + 1)

end A061780

/-! ## A061780.P13379536162996120517

`A000010(2*n+3)*A184997(2*n+3)`
-/

namespace A061780.P13379536162996120517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (2 * n + 3) * A184997 (2 * n + 3)

end

end A061780.P13379536162996120517

namespace A061780

/-- `A000010(2*n+3)*A184997(2*n+3)` -/
def P13379536162996120517.Spec : Prop :=
  ∀ n, P13379536162996120517.a n = A061780 (n + 1)

end A061780

/-! ## A061780.P12148108066887804045

`(A002088(2*n+3)-A002088(2*(n+1)))*A058026(2*n+3)`
-/

namespace A061780.P12148108066887804045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002088 (2 * n + 3) - A002088 (2 * (n + 1))) * A058026 (2 * n + 3)

end

end A061780.P12148108066887804045

namespace A061780

/-- `(A002088(2*n+3)-A002088(2*(n+1)))*A058026(2*n+3)` -/
def P12148108066887804045.Spec : Prop :=
  ∀ n, P12148108066887804045.a n = A061780 (n + 1)

end A061780

/-! ## A061780.P3975974146038707570

`A002472(2*n+3)*A055034(4*n+6)`
-/

namespace A061780.P3975974146038707570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002472 (2 * n + 3) * A055034 (4 * n + 6)

end

end A061780.P3975974146038707570

namespace A061780

/-- `A002472(2*n+3)*A055034(4*n+6)` -/
def P3975974146038707570.Spec : Prop :=
  ∀ n, P3975974146038707570.a n = A061780 (n + 1)

end A061780

/-!
# A061781: Number of distinct sums p(i) + p(j) for 1<=i<=j<=n, p(k) = k-th prime.

The programs for A061781, there is no canonical definition to state claims against.
-/

/-! ## A061781.P550251874586337625

`A255402(n)+a(n-1)` with `a(0)=1`
-/

namespace A061781.P550251874586337625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A255402 n + a (n - 1)

end

end A061781.P550251874586337625

/-! ## A061781.P7457670601344617950

`∑[1+n]-A061784(n+1)`
-/

namespace A061781.P7457670601344617950
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A061784 (n + 1)

end

end A061781.P7457670601344617950

/-! ## A061781.P5259968344891330191

`∑[A255402(A028310(n))]-1`
-/

namespace A061781.P5259968344891330191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255402 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A061781.P5259968344891330191

/-! ## A061781.P15788871514709051364

`A000124(n)-A061784(n+1)+n`
-/

namespace A061781.P15788871514709051364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n - A061784 (n + 1) + (n : ℤ)

end

end A061781.P15788871514709051364

/-! ## A061781.P8614580608738059891

`∑[A255402(A008574(n)-3*n)]-1`
-/

namespace A061781.P8614580608738059891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255402 (A008574 n - (3 * n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A061781.P8614580608738059891

/-! ## A061781.P4237447089081319809

`A006093(n+1)-A334810(n+1)+n`
-/

namespace A061781.P4237447089081319809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) - A334810 (n + 1) + (n : ℤ)

end

end A061781.P4237447089081319809

/-! ## A061781.P971387346197522923

`∑[A255402(n+1)]+1-A255402(n+1)`
-/

namespace A061781.P971387346197522923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255402 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A255402 (n + 1))

end

end A061781.P971387346197522923

/-! ## A061781.P2998585826588872835

`A024000(A255402(n+1))+∑[A255402(n+1)]`
-/

namespace A061781.P2998585826588872835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255402 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024000 (A255402 (n + 1)).toNat + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061781.P2998585826588872835

/-! ## A061781.P8967948616209854316

`∑[A105047(1+n)]+n`
-/

namespace A061781.P8967948616209854316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105047 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A061781.P8967948616209854316

/-!
# A061782: a(n) = smallest positive number m such that m*n is a triangular number.

The programs for A061782, there is no canonical definition to state claims against.
-/

/-! ## A061782.P17395962593404368832

`A066561(1+n)/(n+1)`
-/

namespace A061782.P17395962593404368832
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066561 (1 + n) : ℚ) / (n + 1 : ℚ)

end

end A061782.P17395962593404368832

/-! ## A061782.P10270274252098764676

`C(A321366(n+1), 2)/(1+n)`
-/

namespace A061782.P10270274252098764676
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (A321366 (n + 1)).toNat 2 : ℚ) / (1 + n : ℚ)

end

end A061782.P10270274252098764676

/-! ## A061782.P1900837403457173101

`A379676(n)-A321366(n+1)`
-/

namespace A061782.P1900837403457173101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379676 n - A321366 (n + 1)

end

end A061782.P1900837403457173101

/-! ## A061782.P9687382393161016470

`A081469(n+1)-A011772(n+1)`
-/

namespace A061782.P9687382393161016470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081469 (n + 1) - A011772 (n + 1)

end

end A061782.P9687382393161016470

/-! ## A061782.P7904916013202520474

`A000217(A011772(A344758(n+1)))/(n+1)`
-/

namespace A061782.P7904916013202520474
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000217 (A011772 (A344758 (n + 1)).toNat).toNat : ℚ) / (n + 1 : ℚ)

end

end A061782.P7904916013202520474

/-! ## A061782.P5685503778489773382

`A002378(A011772(n+1))/Δ[A002378(n)]`
-/

namespace A061782.P5685503778489773382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002378 (A011772 (n + 1)).toNat : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A061782.P5685503778489773382

/-! ## A061782.P11291080906668464942

`A344006(2*(n+1))`
-/

namespace A061782.P11291080906668464942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344006 (2 * (n + 1))

end

end A061782.P11291080906668464942

/-! ## A061782.P6490838513796943969

`A345988(2*(n+1))/(2*(n+1))`
-/

namespace A061782.P6490838513796943969
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A345988 (2 * (n + 1)) : ℚ) / (2 * (n + 1) : ℚ)

end

end A061782.P6490838513796943969

/-! ## A061782.P9057336443602172294

`A000217(A344005(2*(n+1)))/(n+1)`
-/

namespace A061782.P9057336443602172294
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000217 (A344005 (2 * (n + 1))).toNat : ℚ) / (n + 1 : ℚ)

end

end A061782.P9057336443602172294

/-! ## A061782.P11629682630497985685

`(2*A345988(2*(n+1)))%A004767(n)`
-/

namespace A061782.P11629682630497985685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (2 * A345988 (2 * (n + 1))) (A004767 n)

end

end A061782.P11629682630497985685

/-! ## A061782.P13192164207164155060

`A345998(2*(n+1))*A345999(2*(n+1))`
-/

namespace A061782.P13192164207164155060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345998 (2 * (n + 1)) * A345999 (2 * (n + 1))

end

end A061782.P13192164207164155060

/-! ## A061782.P9038807550104506794

`A344005(2*(n+1))/A345992(2*(n+1))*A345999(2*(n+1))`
-/

namespace A061782.P9038807550104506794
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344005 (2 * (n + 1)) : ℚ) / (A345992 (2 * (n + 1)) : ℚ) * (A345999 (2 * (n + 1)) : ℚ)

end

end A061782.P9038807550104506794

/-! ## A061782.P12548571587219305371

`A076942(8*(1+n))`
-/

namespace A061782.P12548571587219305371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076942 (8 * (1 + n))

end

end A061782.P12548571587219305371

/-!
# A061783: Luhn primes: primes p such that p + (p reversed) is also a prime.

The programs for A061783, there is no canonical definition to state claims against.
-/

/-! ## A061783.P2459332346556528367

`p?[A072366(n+1)]`
-/

namespace A061783.P2459332346556528367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072366 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A061783.P2459332346556528367

/-! ## A061783.P3687372302217816118

`filter[A072366(n+1), A010051(#)]`
-/

namespace A061783.P3687372302217816118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072366 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A061783.P3687372302217816118

/-! ## A061783.P5205513036115672679

`∩[A000040(n+1), A072366(n+1)]`
-/

namespace A061783.P5205513036115672679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072366 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A061783.P5205513036115672679

/-! ## A061783.P4457289926529407657

`∩[A004139(n+1), A072366(n+1)]`
-/

namespace A061783.P4457289926529407657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072366 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A061783.P4457289926529407657

/-! ## A061783.P2947946560714173470

`∩[A038672(n+1), A072366(n+1)]`
-/

namespace A061783.P2947946560714173470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038672 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072366 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A061783.P2947946560714173470

/-! ## A061783.P12645516295571264552

`∩[A045319(n+1), A072366(n+1)]`
-/

namespace A061783.P12645516295571264552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072366 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A061783.P12645516295571264552

/-! ## A061783.P3961760026394934249

`∩[A045344(n+1), A072366(n+1)]`
-/

namespace A061783.P3961760026394934249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072366 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A061783.P3961760026394934249

/-! ## A061783.P13071816749892085742

`∩[A051948(n+1), A072366(n+1)]`
-/

namespace A061783.P13071816749892085742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072366 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A061783.P13071816749892085742

/-! ## A061783.P7110160290713983112

`∩[A053813(n+1), A072366(n+1)]`
-/

namespace A061783.P7110160290713983112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072366 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A061783.P7110160290713983112

/-! ## A061783.P14702292587715989533

`∩[A065091(n+1), A072366(n+1)]`
-/

namespace A061783.P14702292587715989533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072366 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A061783.P14702292587715989533

/-! ## A061783.P5869618019283414045

`filter[A072366(n+1), A323153(#)]`
-/

namespace A061783.P5869618019283414045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072366 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A061783.P5869618019283414045

/-! ## A061783.P9894134389762754486

`filter[A072366(n+2), A323152(#)]`
-/

namespace A061783.P9894134389762754486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072366 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A061783.P9894134389762754486

/-! ## A061783.P2399041927221740192

`filter[A072366(n+2), A351957(#)]`
-/

namespace A061783.P2399041927221740192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072366 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A351957 (f1 j).toNat = 1) n)

end

end A061783.P2399041927221740192

/-! ## A061783.P17147079883987507085

`∩[A072366(n+1), A106843(n+1)]`
-/

namespace A061783.P17147079883987507085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072366 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106843 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A061783.P17147079883987507085

/-!
# A061784: Number of sums prime(i) + prime(j) that occur more than once for 1 <= i <= j <= n, where prime(k) = k-th prime.

The programs for A061784, there is no canonical definition to state claims against.
-/

/-! ## A061784.P11997358975146366454

`∑[1+n]-A061781(n+1)`
-/

namespace A061784.P11997358975146366454
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A061781 (n + 1)

end

end A061784.P11997358975146366454

/-! ## A061784.P14482128431824233016

`A000096(n)+1-A061781(n+1)`
-/

namespace A061784.P14482128431824233016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000096 n + (1 - A061781 (n + 1))

end

end A061784.P14482128431824233016

/-! ## A061784.P919606498770588463

`A000124(n)-A061781(n+1)+n`
-/

namespace A061784.P919606498770588463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n - A061781 (n + 1) + (n : ℤ)

end

end A061784.P919606498770588463

/-! ## A061784.P16745121886560572940

`∑[n+1]-(A000040(n+1)+n-1-A334810(n+1))`
-/

namespace A061784.P16745121886560572940
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (A000040 (n + 1) + (n : ℤ) - 1 - A334810 (n + 1))

end

end A061784.P16745121886560572940

/-! ## A061784.P16537852011707406683

`A000217(n+1)+A255402(n+1)-A061781(n+2)`
-/

namespace A061784.P16537852011707406683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) + (A255402 (n + 1) - A061781 (n + 2))

end

end A061784.P16537852011707406683

/-! ## A061784.P1779365881673641379

`∑[n-A105047(n+1)]+1`
-/

namespace A061784.P1779365881673641379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A105047 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A061784.P1779365881673641379

/-! ## A061784.P10852299964656418800

`A000124(n)-∑[A105047(n+1)]`
-/

namespace A061784.P10852299964656418800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105047 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061784.P10852299964656418800

/-! ## A061784.P3901358260493828442

`∑[A028310(n)-A105047(n+1)]`
-/

namespace A061784.P3901358260493828442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n - A105047 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061784.P3901358260493828442

/-!
# A061785: a(n) = m such that 2^m < 5^n < 2^(m+1).

The programs for A061785, the canonical program `A061785.P12290130280362300888` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061785 has offset 1).

The definition of A061785 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A061785.P12290130280362300888

`floor((n+1)*log2(5))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A061785

/-- `floor((n+1)*log2(5))` -/
def P12290130280362300888.Spec : Prop :=
  ∀ n, P12290130280362300888.a n = A061785 (n + 1)

theorem P12290130280362300888.correct : P12290130280362300888.Spec := by
  intro n
  simp only [A061785, Nat.add_sub_cancel]

end A061785

/-! ## A061785.P18099442666825714169

`fp[floor((n+1)/log2(5))]`
-/

namespace A061785.P18099442666825714169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / Real.logb 2 (5 : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A061785.P18099442666825714169

namespace A061785

/-- `fp[floor((n+1)/log2(5))]` -/
def P18099442666825714169.Spec : Prop :=
  ∀ n, (P18099442666825714169.a n : ℤ) = A061785 (n + 1)

end A061785

/-! ## A061785.P8959625120726476347

`∑[dr(Δ[floor(n*log2(5))])]`
-/

namespace A061785.P8959625120726476347
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.logb 2 (5 : ℝ)⌋

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (f2 (n + 1) - f2 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061785.P8959625120726476347

namespace A061785

/-- `∑[dr(Δ[floor(n*log2(5))])]` -/
def P8959625120726476347.Spec : Prop :=
  ∀ n, (P8959625120726476347.a n : ℤ) = A061785 (n + 1)

end A061785

/-! ## A061785.P12182851748062760089

`∑[runs[floor((1+n)/log2(5))]]`
-/

namespace A061785.P12182851748062760089
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 + n : ℝ) / Real.logb 2 (5 : ℝ)⌋

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061785.P12182851748062760089

namespace A061785

/-- `∑[runs[floor((1+n)/log2(5))]]` -/
def P12182851748062760089.Spec : Prop :=
  ∀ n, (P12182851748062760089.a n : ℤ) = A061785 (n + 1)

end A061785

/-! ## A061785.P5882991318568762352

`∑[runs[ceil((n+2)/log2(10))]]-n`
-/

namespace A061785.P5882991318568762352
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 2 : ℝ) / Real.logb 2 (10 : ℝ)⌉

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ)

end

end A061785.P5882991318568762352

namespace A061785

/-- `∑[runs[ceil((n+2)/log2(10))]]-n` -/
def P5882991318568762352.Spec : Prop :=
  ∀ n, P5882991318568762352.a n = A061785 (n + 1)

end A061785

/-! ## A061785.P15493439993241434417

`∑[A022922(n)]`
-/

namespace A061785.P15493439993241434417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022922 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061785.P15493439993241434417

namespace A061785

/-- `∑[A022922(n)]` -/
def P15493439993241434417.Spec : Prop :=
  ∀ n, P15493439993241434417.a n = A061785 (n + 1)

end A061785

/-! ## A061785.P11674999161292747317

`Δ[A022334(n)]-1`
-/

namespace A061785.P11674999161292747317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022334 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A061785.P11674999161292747317

namespace A061785

/-- `Δ[A022334(n)]-1` -/
def P11674999161292747317.Spec : Prop :=
  ∀ n, P11674999161292747317.a n = A061785 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P11674999161292747317.correct : P11674999161292747317.Spec := by
  sequence_tactic Tactics.window7_closers_references [A061785] [A061785.P11674999161292747317.f1, A061785.P11674999161292747317.a, A061785.P12290130280362300888.a] [A022334, A022334.P10690066324089854614.f1, A022334.P10690066324089854614.a]

end A061785

/-! ## A061785.P15155110372323357164

`A066343(n+1)-(n+1)`
-/

namespace A061785.P15155110372323357164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066343 (n + 1) - (n + 1 : ℤ)

end

end A061785.P15155110372323357164

namespace A061785

/-- `A066343(n+1)-(n+1)` -/
def P15155110372323357164.Spec : Prop :=
  ∀ n, P15155110372323357164.a n = A061785 (n + 1)

end A061785

/-! ## A061785.P18356747589286580483

`∑[A000041(Δ[floor(n*log2(5))])]`
-/

namespace A061785.P18356747589286580483
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.logb 2 (5 : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061785.P18356747589286580483

namespace A061785

/-- `∑[A000041(Δ[floor(n*log2(5))])]` -/
def P18356747589286580483.Spec : Prop :=
  ∀ n, P18356747589286580483.a n = A061785 (n + 1)

end A061785

/-! ## A061785.P8118545200708855573

`∑[A005117(Δ[floor(n*log2(5))])]`
-/

namespace A061785.P8118545200708855573
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.logb 2 (5 : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061785.P8118545200708855573

namespace A061785

/-- `∑[A005117(Δ[floor(n*log2(5))])]` -/
def P8118545200708855573.Spec : Prop :=
  ∀ n, P8118545200708855573.a n = A061785 (n + 1)

end A061785

/-! ## A061785.P15709294217813034345

`∑[A006530(Δ[floor(n*log2(5))])]`
-/

namespace A061785.P15709294217813034345
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.logb 2 (5 : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061785.P15709294217813034345

namespace A061785

/-- `∑[A006530(Δ[floor(n*log2(5))])]` -/
def P15709294217813034345.Spec : Prop :=
  ∀ n, P15709294217813034345.a n = A061785 (n + 1)

end A061785

/-! ## A061785.P1745328834964708267

`∑[A014963(Δ[floor(n*log2(5))])]`
-/

namespace A061785.P1745328834964708267
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.logb 2 (5 : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061785.P1745328834964708267

namespace A061785

/-- `∑[A014963(Δ[floor(n*log2(5))])]` -/
def P1745328834964708267.Spec : Prop :=
  ∀ n, P1745328834964708267.a n = A061785 (n + 1)

end A061785

/-! ## A061785.P9445394559715253227

`∑[A020639(Δ[floor(n*log2(5))])]`
-/

namespace A061785.P9445394559715253227
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.logb 2 (5 : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061785.P9445394559715253227

namespace A061785

/-- `∑[A020639(Δ[floor(n*log2(5))])]` -/
def P9445394559715253227.Spec : Prop :=
  ∀ n, P9445394559715253227.a n = A061785 (n + 1)

end A061785

/-! ## A061785.P13766639319955557787

`∑[A000005(Δ[floor(n*log2(10))])]`
-/

namespace A061785.P13766639319955557787
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.logb 2 (10 : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061785.P13766639319955557787

namespace A061785

/-- `∑[A000005(Δ[floor(n*log2(10))])]` -/
def P13766639319955557787.Spec : Prop :=
  ∀ n, P13766639319955557787.a n = A061785 (n + 1)

end A061785

/-! ## A061785.P18374269635663217951

`∑[A129344(n+1)-1]-1`
-/

namespace A061785.P18374269635663217951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129344 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A061785.P18374269635663217951

namespace A061785

/-- `∑[A129344(n+1)-1]-1` -/
def P18374269635663217951.Spec : Prop :=
  ∀ n, P18374269635663217951.a n = A061785 (n + 1)

end A061785

/-! ## A061785.P18407574838502965759

`eq[1, A008952(n+1)]-(n+1)`
-/

namespace A061785.P18407574838502965759
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008952 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - (n + 1 : ℤ)

end

end A061785.P18407574838502965759

namespace A061785

/-- `eq[1, A008952(n+1)]-(n+1)` -/
def P18407574838502965759.Spec : Prop :=
  ∀ n, P18407574838502965759.a n = A061785 (n + 1)

end A061785

/-! ## A061785.P18098900664658120719

`A118737(n+1)+A118738(n+1)-1`
-/

namespace A061785.P18098900664658120719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118737 (n + 1) + (A118738 (n + 1) - 1)

end

end A061785.P18098900664658120719

namespace A061785

/-- `A118737(n+1)+A118738(n+1)-1` -/
def P18098900664658120719.Spec : Prop :=
  ∀ n, P18098900664658120719.a n = A061785 (n + 1)

end A061785

/-! ## A061785.P6402581646023441426

`A067497(n+1)-(n+2)`
-/

namespace A061785.P6402581646023441426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067497 (n + 1) - (n + 2 : ℤ)

end

end A061785.P6402581646023441426

namespace A061785

/-- `A067497(n+1)-(n+2)` -/
def P6402581646023441426.Spec : Prop :=
  ∀ n, P6402581646023441426.a n = A061785 (n + 1)

end A061785

/-! ## A061785.P5360074708326897081

`∑[Δ[A123384(n)]-1]`
-/

namespace A061785.P5360074708326897081
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123384 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061785.P5360074708326897081

namespace A061785

/-- `∑[Δ[A123384(n)]-1]` -/
def P5360074708326897081.Spec : Prop :=
  ∀ n, P5360074708326897081.a n = A061785 (n + 1)

end A061785

/-! ## A061785.P1615871938292615164

`A123384(n+1)-(n+2)`
-/

namespace A061785.P1615871938292615164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123384 (n + 1) - (n + 2 : ℤ)

end

end A061785.P1615871938292615164

namespace A061785

/-- `A123384(n+1)-(n+2)` -/
def P1615871938292615164.Spec : Prop :=
  ∀ n, P1615871938292615164.a n = A061785 (n + 1)

end A061785

/-!
# A061786: Number of distinct sums i^2 + j^2 for 1<=i<=j<=n.

The programs for A061786, there is no canonical definition to state claims against.
-/

/-! ## A061786.P9170785977922382505

`A160663(1+n)-A398671(n+1)`
-/

namespace A061786.P9170785977922382505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160663 (1 + n) - A398671 (n + 1)

end

end A061786.P9170785977922382505

/-! ## A061786.P10091117244618440861

`∑[n+1]-A061790(n+1)`
-/

namespace A061786.P10091117244618440861
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A061790 (n + 1)

end

end A061786.P10091117244618440861

/-! ## A061786.P7222933328890726501

`A000096(n)+1-A061790(n+1)`
-/

namespace A061786.P7222933328890726501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000096 n + (1 - A061790 (n + 1))

end

end A061786.P7222933328890726501

/-! ## A061786.P10091628002232460581

`A000124(n)-A061790(n+1)+n`
-/

namespace A061786.P10091628002232460581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n - A061790 (n + 1) + (n : ℤ)

end

end A061786.P10091628002232460581

/-! ## A061786.P52326890822858752

`abs(A061790(n+1)-Δ[A000292(n)])`
-/

namespace A061786.P52326890822858752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A061790 (n + 1) - (f1 (n + 1) - f1 n)|

end

end A061786.P52326890822858752

/-! ## A061786.P5599172676484801216

`A000217(n)+n+1-A061790(n+1)`
-/

namespace A061786.P5599172676484801216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n + ((n + 1 : ℤ) - A061790 (n + 1))

end

end A061786.P5599172676484801216

/-! ## A061786.P9710039912890351413

`record[A008795(n)-A061790(A008619(n))]`
-/

namespace A061786.P9710039912890351413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008795 n - A061790 (A008619 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A061786.P9710039912890351413

/-! ## A061786.P3417136822246001860

`abs(A061790(n+1)-record[A066182(n+1)])`
-/

namespace A061786.P3417136822246001860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066182 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A061790 (n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)|

end

end A061786.P3417136822246001860

/-!
# A061787: a(n) = Sum_{k=1..n} (2k-1)^(2k-1).

The programs for A061787, there is no canonical definition to state claims against.
-/

/-! ## A061787.P5324313545098976278

`∑[Δ[n²]^Δ[n²]]`
-/

namespace A061787.P5324313545098976278
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f2 (n + 1) : ℤ) - (f2 n : ℤ) : ℚ) ^ ((f3 (n + 1) : ℤ) - (f3 n : ℤ) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061787.P5324313545098976278

/-! ## A061787.P13488781428796277829

`record[a(n-2)-(-n)^n]` with `a(0)=1, a(1)=1`
-/

namespace A061787.P13488781428796277829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 2) - (-(n : ℤ)) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A061787.P13488781428796277829

/-! ## A061787.P2212305756524990887

`-∑[(-or(1, 2*n))^(2*n+1)]`
-/

namespace A061787.P2212305756524990887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-(Nat.lor 1 (2 * n) : ℤ)) ^ (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A061787.P2212305756524990887

/-! ## A061787.P12292928988117412241

`-∑[(-xor(1, 2*n))^(2*n+1)]`
-/

namespace A061787.P12292928988117412241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-(Nat.xor 1 (2 * n) : ℤ)) ^ (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A061787.P12292928988117412241

/-! ## A061787.P12791406788365400597

`and(-3, ∑[(2*n+1)^(2*n+1)])`
-/

namespace A061787.P12791406788365400597
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) ^ (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-3) ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A061787.P12791406788365400597

/-!
# A061788: a(n) = Sum_{k=1..n} (2k)^(2k).

The programs for A061788, there is no canonical definition to state claims against.
-/

/-! ## A061788.P13227958767003602465

`∑[∏[ratio[(2*n)^n]²]]`
-/

namespace A061788.P13227958767003602465
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n) ^ n

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f3 (n + 1) : ℚ) / (f3 n : ℚ)) ^ 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061788.P13227958767003602465

/-! ## A061788.P15988997380769110313

`record[(-(n+2))^(n+2)]+a(n-1)` with `a(0)=4`
-/

namespace A061788.P15988997380769110313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-(n + 2 : ℤ)) ^ (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + a (n - 1)

end

end A061788.P15988997380769110313

/-! ## A061788.P13774195157385548701

`a(n-1)+((2*(n+1))^(n+1))²` with `a(0)=4`
-/

namespace A061788.P13774195157385548701
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4] fun n a =>
  a (n - 1) + ((2 * (n + 1)) ^ (n + 1)) ^ 2

end

end A061788.P13774195157385548701

/-! ## A061788.P5537171268706994182

`A353009(2*(n+1))-1`
-/

namespace A061788.P5537171268706994182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353009 (2 * (n + 1)) - 1

end

end A061788.P5537171268706994182

/-!
# A061789: a(n) = Sum_{k=1..n} prime(k)^prime(k).

The programs for A061789, there is no canonical definition to state claims against.
-/

/-! ## A061789.P16302853948681924984

`∑[record[∏{p}[n-2, #^#]]]`
-/

namespace A061789.P16302853948681924984
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n).natAbs, p ^ p

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061789.P16302853948681924984

/-! ## A061789.P13050235301364491602

`∑[A051674(1+n)]`
-/

namespace A061789.P13050235301364491602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051674 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061789.P13050235301364491602

/-! ## A061789.P18072304091072546265

`∑[record[A108138(n+2)]]`
-/

namespace A061789.P18072304091072546265
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108138 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061789.P18072304091072546265

/-! ## A061789.P17681924257216261328

`∑[∏{d}[A000040(n+1), #^#]]`
-/

namespace A061789.P17681924257216261328
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f2 n).natAbs, d ^ d

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061789.P17681924257216261328

/-! ## A061789.P1104282000557937982

`∑[record[(n+2)^A006530(n+2)]]`
-/

namespace A061789.P1104282000557937982
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) ^ (A006530 (n + 2) : ℤ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061789.P1104282000557937982

/-!
# A061790: a(n) = A000217(n) - A061786(n).

The programs for A061790, there is no canonical definition to state claims against.
-/

/-! ## A061790.P2041289124092052621

`A000217(n+1)-A061786(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A061790.P2041289124092052621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) - A061786 (n + 1)

end

end A061790.P2041289124092052621

/-! ## A061790.P3408821018597222618

`∑[1+n]-A061786(n+1)`
-/

namespace A061790.P3408821018597222618
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A061786 (n + 1)

end

end A061790.P3408821018597222618

/-! ## A061790.P8378009203063857639

`A253145(n)%A061786(n+1)`
-/

namespace A061790.P8378009203063857639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A253145 n) (A061786 (n + 1))

end

end A061790.P8378009203063857639

/-! ## A061790.P13037260570201362918

`Δ[A000292(n)]%A061786(n+1)`
-/

namespace A061790.P13037260570201362918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A061786 (n + 1))

end

end A061790.P13037260570201362918

/-! ## A061790.P722988368286005500

`A000096(n)+1-A061786(n+1)`
-/

namespace A061790.P722988368286005500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000096 n + (1 - A061786 (n + 1))

end

end A061790.P722988368286005500

/-! ## A061790.P8782197246437983207

`A161680(n+2)%A061786(n+1)`
-/

namespace A061790.P8782197246437983207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A161680 (n + 2)) (A061786 (n + 1))

end

end A061790.P8782197246437983207

/-! ## A061790.P11648354329983074209

`A000124(n)-A061786(n+1)+n`
-/

namespace A061790.P11648354329983074209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n - A061786 (n + 1) + (n : ℤ)

end

end A061790.P11648354329983074209

/-! ## A061790.P848283055212839558

`record[A008795(n)]%A061786(n+1)`
-/

namespace A061790.P848283055212839558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008795 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A061786 (n + 1))

end

end A061790.P848283055212839558

/-! ## A061790.P4281889200171443005

`A000027(∑[n+1])%A061786(n+1)`
-/

namespace A061790.P4281889200171443005
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000027 (∑ j ∈ Finset.range (n + 1), f1 j)) (A061786 (n + 1))

end

end A061790.P4281889200171443005

/-!
# A061791: Number of distinct sums i^3 + j^3 for 1<=i<=j<=n.

The programs for A061791, there is no canonical definition to state claims against.
-/

/-! ## A061791.P10909145904694117734

`A374707(1+n)-(n+2)`
-/

namespace A061791.P10909145904694117734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374707 (1 + n) - (n + 2 : ℤ)

end

end A061791.P10909145904694117734

/-! ## A061791.P4357111939823662893

`A038722(∑[n]+1)-A061798(n+1)`
-/

namespace A061791.P4357111939823662893
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038722 (∑ j ∈ Finset.range (n + 1), f1 j + 1) - A061798 (n + 1)

end

end A061791.P4357111939823662893

/-! ## A061791.P703909977541701201

`A038722(A061798(1+n)+A000124(n))`
-/

namespace A061791.P703909977541701201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038722 (A061798 (1 + n) + A000124 n).toNat

end

end A061791.P703909977541701201

/-! ## A061791.P2258737244304003089

`A091995(n+1+n²)-A061798(n+1)`
-/

namespace A061791.P2258737244304003089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091995 (n + 1 + n ^ 2) - A061798 (n + 1)

end

end A061791.P2258737244304003089

/-! ## A061791.P489961066867343933

`A360202(A000217(n+1))-A061798(n+1)`
-/

namespace A061791.P489961066867343933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360202 (A000217 (n + 1)).toNat - A061798 (n + 1)

end

end A061791.P489961066867343933

/-!
# A061792: a(n) = 49*(n*(n+1)/2) + 6.

The programs for A061792, the canonical program `A061792.P2353258454091927058` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061792 has offset 0).

The definition of A061792 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A061792.anchor (n : ℕ) : (A061792 n : ℚ) = 49 * ((n * (n + 1) : ℚ) / 2) + 6` in `Proof.A061.A061792`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A061792.P9231222763526408455

`ogf((6+37x+6x^2)/(1-3x+3x^2-x^3))`
-/

namespace A061792.P9231222763526408455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, 37, 6] [1, -3, 3, -1] n

end

end A061792.P9231222763526408455

namespace A061792

/-- `ogf((6+37x+6x^2)/(1-3x+3x^2-x^3))` -/
def P9231222763526408455.Spec : Prop :=
  ∀ n, P9231222763526408455.a n = A061792 n

end A061792

/-! ## A061792.P2353258454091927058

`49*n*(n+1)/2+6`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A061792

/-- `49*n*(n+1)/2+6` -/
def P2353258454091927058.Spec : Prop :=
  ∀ n, P2353258454091927058.a n = (A061792 n : ℚ)

end A061792

/-! ## A061792.P15260999082199443005

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=6, a(1)=55, a(2)=153`
-/

namespace A061792.P15260999082199443005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6, 55, 153] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A061792.P15260999082199443005

namespace A061792

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P15260999082199443005.Spec : Prop :=
  ∀ n, P15260999082199443005.a n = A061792 n

end A061792

/-! ## A061792.P17347428120176394247

`A177071(n)/2`
-/

namespace A061792.P17347428120176394247
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A177071 n : ℚ) / 2

end

end A061792.P17347428120176394247

namespace A061792

/-- `A177071(n)/2` -/
def P17347428120176394247.Spec : Prop :=
  ∀ n, P17347428120176394247.a n = (A061792 n : ℚ)

end A061792

/-! ## A061792.P14611940367843476139

`C(4+7*n, 2)`
-/

namespace A061792.P14611940367843476139
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (4 + 7 * n) 2

end

end A061792.P14611940367843476139

namespace A061792

/-- `C(4+7*n, 2)` -/
def P14611940367843476139.Spec : Prop :=
  ∀ n, (P14611940367843476139.a n : ℤ) = A061792 n

end A061792

/-! ## A061792.P16758586434259082042

`∑[a(n-1)+49]` with `a(0)=6, a(1)=49`
-/

namespace A061792.P16758586434259082042
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [6, 49] fun n f1 =>
  f1 (n - 1) + 49

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061792.P16758586434259082042

namespace A061792

/-- `∑[a(n-1)+49]` -/
def P16758586434259082042.Spec : Prop :=
  ∀ n, (P16758586434259082042.a n : ℤ) = A061792 n

end A061792

/-! ## A061792.P15246837153582053651

`a(n-1)+49*n` with `a(0)=6`
-/

namespace A061792.P15246837153582053651
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [6] fun n a =>
  a (n - 1) + 49 * n

end

end A061792.P15246837153582053651

namespace A061792

/-- `a(n-1)+49*n` -/
def P15246837153582053651.Spec : Prop :=
  ∀ n, (P15246837153582053651.a n : ℤ) = A061792 n

end A061792

/-! ## A061792.P1850133246659278920

`6-7*∑[a(n-1)-7]` with `a(0)=0`
-/

namespace A061792.P1850133246659278920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) - 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 - 7 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A061792.P1850133246659278920

namespace A061792

/-- `6-7*∑[a(n-1)-7]` -/
def P1850133246659278920.Spec : Prop :=
  ∀ n, P1850133246659278920.a n = A061792 n

end A061792

/-! ## A061792.P5976098932035422688

`lcm(7*n-gcd(2, n)+5, record[n+2-(2*n)%7])`
-/

namespace A061792.P5976098932035422688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - ((2 * n % 7 : ℕ) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((7 * n : ℤ) - (Nat.gcd 2 n : ℤ) + 5) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A061792.P5976098932035422688

namespace A061792

/-- `lcm(7*n-gcd(2, n)+5, record[n+2-(2*n)%7])` -/
def P5976098932035422688.Spec : Prop :=
  ∀ n, (P5976098932035422688.a n : ℤ) = A061792 n

end A061792

/-! ## A061792.P4874628357064451319

`(A017018(n)+A017017(n))/2`
-/

namespace A061792.P4874628357064451319
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A017018 n + A017017 n : ℚ) / 2

end

end A061792.P4874628357064451319

namespace A061792

/-- `(A017018(n)+A017017(n))/2` -/
def P4874628357064451319.Spec : Prop :=
  ∀ n, P4874628357064451319.a n = (A061792 n : ℚ)

end A061792

/-! ## A061792.P12628012516155677489

`(A017030(n)-A017029(n))/2`
-/

namespace A061792.P12628012516155677489
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A017030 n - A017029 n : ℚ) / 2

end

end A061792.P12628012516155677489

namespace A061792

/-- `(A017030(n)-A017029(n))/2` -/
def P12628012516155677489.Spec : Prop :=
  ∀ n, P12628012516155677489.a n = (A061792 n : ℚ)

end A061792

/-! ## A061792.P12956381553779489100

`A017017(n)/2*A017029(n)`
-/

namespace A061792.P12956381553779489100
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A017017 n : ℚ) / 2 * (A017029 n : ℚ)

end

end A061792.P12956381553779489100

namespace A061792

/-- `A017017(n)/2*A017029(n)` -/
def P12956381553779489100.Spec : Prop :=
  ∀ n, P12956381553779489100.a n = (A061792 n : ℚ)

end A061792

/-! ## A061792.P13685731330956895000

`A047385(n+1)*A113803(n+1)`
-/

namespace A061792.P13685731330956895000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047385 (n + 1) * A113803 (n + 1)

end

end A061792.P13685731330956895000

namespace A061792

/-- `A047385(n+1)*A113803(n+1)` -/
def P13685731330956895000.Spec : Prop :=
  ∀ n, P13685731330956895000.a n = A061792 n

end A061792

/-! ## A061792.P260243487373878576

`A282286(2*n+1)/4`
-/

namespace A061792.P260243487373878576
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A282286 (2 * n + 1) : ℚ) / 4

end

end A061792.P260243487373878576

namespace A061792

/-- `A282286(2*n+1)/4` -/
def P260243487373878576.Spec : Prop :=
  ∀ n, P260243487373878576.a n = (A061792 n : ℚ)

end A061792

/-! ## A061792.P6559372224901966869

`Δ[A007531(2*n+1)+Δ[A000332(n+1)]]`
-/

namespace A061792.P6559372224901966869
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007531 (2 * n + 1) + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A061792.P6559372224901966869

namespace A061792

/-- `Δ[A007531(2*n+1)+Δ[A000332(n+1)]]` -/
def P6559372224901966869.Spec : Prop :=
  ∀ n, P6559372224901966869.a n = A061792 n

end A061792

/-! ## A061792.P10318483306172723116

`A000217(7*n+3)`
-/

namespace A061792.P10318483306172723116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (7 * n + 3)

end

end A061792.P10318483306172723116

namespace A061792

/-- `A000217(7*n+3)` -/
def P10318483306172723116.Spec : Prop :=
  ∀ n, P10318483306172723116.a n = A061792 n

end A061792

/-! ## A061792.P9169484128977204688

`∑[A298038(A008574(n))+n]`
-/

namespace A061792.P9169484128977204688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298038 (A008574 n).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061792.P9169484128977204688

namespace A061792

/-- `∑[A298038(A008574(n))+n]` -/
def P9169484128977204688.Spec : Prop :=
  ∀ n, P9169484128977204688.a n = A061792 n

end A061792

/-! ## A061792.P7371895373101699920

`sqrt(A000537(7*n+3))`
-/

namespace A061792.P7371895373101699920
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A000537 (7 * n + 3) : ℝ)

end

end A061792.P7371895373101699920

namespace A061792

/-- `sqrt(A000537(7*n+3))` -/
def P7371895373101699920.Spec : Prop :=
  ∀ n, P7371895373101699920.a n = (A061792 n : ℝ)

end A061792

/-! ## A061792.P17603835452159550963

`A161680(A017029(n))`
-/

namespace A061792.P17603835452159550963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 (A017029 n).toNat

end

end A061792.P17603835452159550963

namespace A061792

/-- `A161680(A017029(n))` -/
def P17603835452159550963.Spec : Prop :=
  ∀ n, P17603835452159550963.a n = A061792 n

end A061792

/-! ## A061792.P3034033581657522018

`A253145(A017005(n))`
-/

namespace A061792.P3034033581657522018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253145 (A017005 n).toNat

end

end A061792.P3034033581657522018

namespace A061792

/-- `A253145(A017005(n))` -/
def P3034033581657522018.Spec : Prop :=
  ∀ n, P3034033581657522018.a n = A061792 n

end A061792

/-!
# A061793: a(n) = 25*n*(n + 1)/2 + 3.

The programs for A061793, the canonical program `A061793.P18297747651445939000` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A061793 has offset 0).

The definition of A061793 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A061793.anchor (n : ℕ) : (A061793 n : ℚ) = (25 * n * (n + 1) : ℚ) / 2 + 3` in `Proof.A061.A061793`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A061793.P7488040713757419408

`ogf((3+19x+3x^2)/(1-3x+3x^2-x^3))`
-/

namespace A061793.P7488040713757419408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 19, 3] [1, -3, 3, -1] n

end

end A061793.P7488040713757419408

namespace A061793

/-- `ogf((3+19x+3x^2)/(1-3x+3x^2-x^3))` -/
def P7488040713757419408.Spec : Prop :=
  ∀ n, P7488040713757419408.a n = A061793 n

end A061793

/-! ## A061793.P18297747651445939000

`25*n*(n+1)/2+3`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A061793

/-- `25*n*(n+1)/2+3` -/
def P18297747651445939000.Spec : Prop :=
  ∀ n, P18297747651445939000.a n = (A061793 n : ℚ)

end A061793

/-! ## A061793.P10300547635853504682

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=3, a(1)=28, a(2)=78`
-/

namespace A061793.P10300547635853504682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 28, 78] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A061793.P10300547635853504682

namespace A061793

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P10300547635853504682.Spec : Prop :=
  ∀ n, P10300547635853504682.a n = A061793 n

end A061793

/-! ## A061793.P2782949636264644423

`C(3+5*n, 2)`
-/

namespace A061793.P2782949636264644423
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (3 + 5 * n) 2

end

end A061793.P2782949636264644423

namespace A061793

/-- `C(3+5*n, 2)` -/
def P2782949636264644423.Spec : Prop :=
  ∀ n, (P2782949636264644423.a n : ℤ) = A061793 n

end A061793

/-! ## A061793.P4323839474517433293

`∑[25+a(n-1)]` with `a(0)=3, a(1)=25`
-/

namespace A061793.P4323839474517433293
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 25] fun n f1 =>
  25 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061793.P4323839474517433293

namespace A061793

/-- `∑[25+a(n-1)]` -/
def P4323839474517433293.Spec : Prop :=
  ∀ n, (P4323839474517433293.a n : ℤ) = A061793 n

end A061793

/-! ## A061793.P1538334287348945951

`25*n+a(n-1)` with `a(0)=3`
-/

namespace A061793.P1538334287348945951
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  25 * n + a (n - 1)

end

end A061793.P1538334287348945951

namespace A061793

/-- `25*n+a(n-1)` -/
def P1538334287348945951.Spec : Prop :=
  ∀ n, (P1538334287348945951.a n : ℤ) = A061793 n

end A061793

/-! ## A061793.P15056899286059023561

`3-5*∑[a(n-1)-5]` with `a(0)=0`
-/

namespace A061793.P15056899286059023561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - 5 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A061793.P15056899286059023561

namespace A061793

/-- `3-5*∑[a(n-1)-5]` -/
def P15056899286059023561.Spec : Prop :=
  ∀ n, P15056899286059023561.a n = A061793 n

end A061793

/-! ## A061793.P9270838011828032694

`a(n-1)+n/(1/5)²` with `a(0)=3`
-/

namespace A061793.P9270838011828032694
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [3] fun n a =>
  a (n - 1) + (n : ℚ) / ((1 : ℚ) / 5) ^ 2

end

end A061793.P9270838011828032694

namespace A061793

/-- `a(n-1)+n/(1/5)²` -/
def P9270838011828032694.Spec : Prop :=
  ∀ n, P9270838011828032694.a n = (A061793 n : ℚ)

end A061793

/-! ## A061793.P14598121763061384776

`A177059(n)/2`
-/

namespace A061793.P14598121763061384776
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A177059 n : ℚ) / 2

end

end A061793.P14598121763061384776

namespace A061793

/-- `A177059(n)/2` -/
def P14598121763061384776.Spec : Prop :=
  ∀ n, P14598121763061384776.a n = (A061793 n : ℚ)

end A061793

/-! ## A061793.P4005799811864078549

`(A001545(n)+2)/2`
-/

namespace A061793.P4005799811864078549
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001545 n + 2 : ℚ) / 2

end

end A061793.P4005799811864078549

namespace A061793

/-- `(A001545(n)+2)/2` -/
def P4005799811864078549.Spec : Prop :=
  ∀ n, P4005799811864078549.a n = (A061793 n : ℚ)

end A061793

/-! ## A061793.P5416810938964873151

`A001509(n)/A017293(n)`
-/

namespace A061793.P5416810938964873151
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001509 n : ℚ) / (A017293 n : ℚ)

end

end A061793.P5416810938964873151

namespace A061793

/-- `A001509(n)/A017293(n)` -/
def P5416810938964873151.Spec : Prop :=
  ∀ n, P5416810938964873151.a n = (A061793 n : ℚ)

end A061793

/-! ## A061793.P17309967431835188338

`A047209(n+1)*A063226(n+1)`
-/

namespace A061793.P17309967431835188338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047209 (n + 1) * A063226 (n + 1)

end

end A061793.P17309967431835188338

namespace A061793

/-- `A047209(n+1)*A063226(n+1)` -/
def P17309967431835188338.Spec : Prop :=
  ∀ n, P17309967431835188338.a n = A061793 n

end A061793

/-! ## A061793.P5979869012368786867

`A000217(5*n+2)`
-/

namespace A061793.P5979869012368786867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (5 * n + 2)

end

end A061793.P5979869012368786867

namespace A061793

/-- `A000217(5*n+2)` -/
def P5979869012368786867.Spec : Prop :=
  ∀ n, P5979869012368786867.a n = A061793 n

end A061793

/-! ## A061793.P10922561538113124107

`A282285(2*n+1)/4`
-/

namespace A061793.P10922561538113124107
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A282285 (2 * n + 1) : ℚ) / 4

end

end A061793.P10922561538113124107

namespace A061793

/-- `A282285(2*n+1)/4` -/
def P10922561538113124107.Spec : Prop :=
  ∀ n, P10922561538113124107.a n = (A061793 n : ℚ)

end A061793

/-! ## A061793.P9382436608699229789

`A001509(n)/A016873(2*n)`
-/

namespace A061793.P9382436608699229789
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001509 n : ℚ) / (A016873 (2 * n) : ℚ)

end

end A061793.P9382436608699229789

namespace A061793

/-- `A001509(n)/A016873(2*n)` -/
def P9382436608699229789.Spec : Prop :=
  ∀ n, P9382436608699229789.a n = (A061793 n : ℚ)

end A061793

/-! ## A061793.P16376006638150838567

`∑[A168101(5*n)]`
-/

namespace A061793.P16376006638150838567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168101 (5 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A061793.P16376006638150838567

namespace A061793

/-- `∑[A168101(5*n)]` -/
def P16376006638150838567.Spec : Prop :=
  ∀ n, P16376006638150838567.a n = A061793 n

end A061793

/-! ## A061793.P1705444598351553650

`A161680(5*n+3)`
-/

namespace A061793.P1705444598351553650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 (5 * n + 3)

end

end A061793.P1705444598351553650

namespace A061793

/-- `A161680(5*n+3)` -/
def P1705444598351553650.Spec : Prop :=
  ∀ n, P1705444598351553650.a n = A061793 n

end A061793

/-! ## A061793.P5648328879850167773

`sqrt(A000537(2*n+3*n+2))`
-/

namespace A061793.P5648328879850167773
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A000537 (2 * n + (3 * n + 2)) : ℝ)

end

end A061793.P5648328879850167773

namespace A061793

/-- `sqrt(A000537(2*n+3*n+2))` -/
def P5648328879850167773.Spec : Prop :=
  ∀ n, P5648328879850167773.a n = (A061793 n : ℝ)

end A061793

/-! ## A061793.P5074862813262315181

`A253145(A016861(n))`
-/

namespace A061793.P5074862813262315181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253145 (A016861 n).toNat

end

end A061793.P5074862813262315181

namespace A061793

/-- `A253145(A016861(n))` -/
def P5074862813262315181.Spec : Prop :=
  ∀ n, P5074862813262315181.a n = A061793 n

end A061793

/-! ## A061793.P10801710914011316131

`A002378(A047221(2*n+1))/2`
-/

namespace A061793.P10801710914011316131
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002378 (A047221 (2 * n + 1)).toNat : ℚ) / 2

end

end A061793.P10801710914011316131

namespace A061793

/-- `A002378(A047221(2*n+1))/2` -/
def P10801710914011316131.Spec : Prop :=
  ∀ n, P10801710914011316131.a n = (A061793 n : ℚ)

end A061793

/-!
# A061797: Smallest k such that k*n has even digits and is a palindrome or becomes a palindrome when 0's are added on the left.

The programs for A061797, there is no canonical definition to state claims against.
-/

/-! ## A061797.P18432764876355322555

`A062293(n)/(n*a(2%n))` with `a(0)=1`
-/

namespace A061797.P18432764876355322555
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A062293 n : ℚ) / ((n : ℚ) * a (2 % n))

end

end A061797.P18432764876355322555

/-! ## A061797.P573944020511196709

`gcd(A062293(n)/A028310(n), C(2, n))`
-/

namespace A061797.P573944020511196709
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway ((A062293 n : ℚ) / (A028310 n : ℚ))) (Nat.choose 2 n : ℤ)

end

end A061797.P573944020511196709

/-! ## A061797.P4783947786198933536

`A000007(n)+A062293(n)/A028310(n)`
-/

namespace A061797.P4783947786198933536
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000007 n : ℚ) + (A062293 n : ℚ) / (A028310 n : ℚ)

end

end A061797.P4783947786198933536

/-! ## A061797.P615741909230117449

`A151933(n)+A062293(n)/A028310(n)`
-/

namespace A061797.P615741909230117449
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A151933 n : ℚ) + (A062293 n : ℚ) / (A028310 n : ℚ)

end

end A061797.P615741909230117449

/-! ## A061797.P4322389906182761268

`(A062293(n)/A028310(n))^A011600(n²)`
-/

namespace A061797.P4322389906182761268
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A062293 n : ℚ) / (A028310 n : ℚ)) ^ (A011600 (n ^ 2) : ℤ)

end

end A061797.P4322389906182761268

/-! ## A061797.P8067166926331613710

`(A062293(n)/A028310(n))^A011600(n)^2`
-/

namespace A061797.P8067166926331613710
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A062293 n : ℚ) / (A028310 n : ℚ)) ^ (A011600 n ^ 2 : ℤ)

end

end A061797.P8067166926331613710

/-! ## A061797.P11023026247344059537

`C(A011371(n), n)+A062293(n)/A028310(n)`
-/

namespace A061797.P11023026247344059537
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (A011371 n).toNat n : ℚ) + (A062293 n : ℚ) / (A028310 n : ℚ)

end

end A061797.P11023026247344059537

/-! ## A061797.P4304683298706016769

`(A062293(n)/A028310(n))^A000045(ceil(n/98))`
-/

namespace A061797.P4304683298706016769
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A062293 n : ℚ) / (A028310 n : ℚ)) ^ (A000045 ⌈(n : ℚ) / 98⌉.toNat : ℤ)

end

end A061797.P4304683298706016769

/-! ## A061797.P7824511700676517662

`val(A000040(n+1), 2)+A062293(n)/A028310(n)`
-/

namespace A061797.P7824511700676517662
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (A000040 (n + 1)).toNat 2 : ℚ) + (A062293 n : ℚ) / (A028310 n : ℚ)

end

end A061797.P7824511700676517662

/-! ## A061797.P891713026199913712

`A000045(C(2, n+2))+A062293(n)/A028310(n)`
-/

namespace A061797.P891713026199913712
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 (Nat.choose 2 (n + 2)) : ℚ) + (A062293 n : ℚ) / (A028310 n : ℚ)

end

end A061797.P891713026199913712

/-!
# A061798: Number of sums i^3 + j^3 that occur more than once for 1<=i<=j<=n.

The programs for A061798, there is no canonical definition to state claims against.
-/

/-! ## A061798.P1010884812714275368

`A004736(A061791(1+n))-1`
-/

namespace A061798.P1010884812714275368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (A061791 (1 + n)).toNat - 1

end

end A061798.P1010884812714275368

/-! ## A061798.P16625911548905034176

`A025581(A061791(1+n)-1)`
-/

namespace A061798.P16625911548905034176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (A061791 (1 + n) - 1).toNat

end

end A061798.P16625911548905034176

/-! ## A061798.P12581087787237565838

`n-A002262(A061791(n+1)-1)`
-/

namespace A061798.P12581087787237565838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A002262 (A061791 (n + 1) - 1).toNat

end

end A061798.P12581087787237565838

/-! ## A061798.P14270088054974922753

`A158893(A374707(n+1))-1`
-/

namespace A061798.P14270088054974922753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158893 (A374707 (n + 1)).toNat - 1

end

end A061798.P14270088054974922753

/-!
# A061799: Smallest number with at least n divisors.

The programs for A061799, there is no canonical definition to state claims against.
-/

/-! ## A061799.P3313188019434963642

`A002182(∑[char[A002183(n+1)]]+1)`
-/

namespace A061799.P3313188019434963642
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002183 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002182 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A061799.P3313188019434963642

/-! ## A061799.P8175022451446880155

`A005179(A350786(n+1))`
-/

namespace A061799.P8175022451446880155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005179 (A350786 (n + 1)).toNat

end

end A061799.P8175022451446880155

/-! ## A061799.P7789825337944755397

`fp[A000005(n+1)]+1`
-/

namespace A061799.P7789825337944755397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A061799.P7789825337944755397

/-! ## A061799.P7121438620891544137

`fp[A324392(n+1)]+1`
-/

namespace A061799.P7121438620891544137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324392 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A061799.P7121438620891544137

/-! ## A061799.P1794901349097278229

`fp[A393053(n+1)]+1`
-/

namespace A061799.P1794901349097278229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393053 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A061799.P1794901349097278229

/-! ## A061799.P13086178396708344027

`fp[A340273(n+1)]+1`
-/

namespace A061799.P13086178396708344027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340273 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A061799.P13086178396708344027

/-! ## A061799.P5457765460154070328

`fp[∑{d}[n, ceil(acot(#))]]`
-/

namespace A061799.P5457765460154070328
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), ⌈SequenceMachineLib.acot (d : ℝ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A061799.P5457765460154070328

/-! ## A061799.P11286591644329720749

`fp[∑{d}[n, gcd(#, n+1)]]`
-/

namespace A061799.P11286591644329720749
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), Nat.gcd d (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A061799.P11286591644329720749

/-! ## A061799.P13317093138072534706

`fp[A035149(n+1)]+1`
-/

namespace A061799.P13317093138072534706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035149 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A061799.P13317093138072534706

/-! ## A061799.P17638704460890783079

`fp[A070319(n+1)]+1`
-/

namespace A061799.P17638704460890783079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070319 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A061799.P17638704460890783079

