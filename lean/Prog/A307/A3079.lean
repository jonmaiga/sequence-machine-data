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
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C047
import Seq.B000.C049
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C009
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C001
import Seq.B008.C000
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A307900: Number of functions constructed from n instances of variable x using operators + (add), * (multiply), and parentheses.

The programs for A307900, there is no canonical definition to state claims against.
-/

/-! ## A307900.P17203939411099759876

`A265337(A116539(n))+A000045(2*n)`
-/

namespace A307900.P17203939411099759876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265337 (A116539 n).toNat + A000045 (2 * n)

end

end A307900.P17203939411099759876

/-! ## A307900.P4344158061394283250

`floor(log2(A305577(2^n)))`
-/

namespace A307900.P4344158061394283250
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A305577 (2 ^ n)).toNat

end

end A307900.P4344158061394283250

/-! ## A307900.P3026494206100461871

`A065825(ceil(2^(n-1)+n))-C(n, 2)`
-/

namespace A307900.P3026494206100461871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065825 ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + (n : ℚ)⌉.toNat - (Nat.choose n 2 : ℤ)

end

end A307900.P3026494206100461871

/-!
# A307902: Number of (undirected) Hamiltonian cycles in the n-Andrásfai graph.

The programs for A307902, there is no canonical definition to state claims against.
-/

/-! ## A307902.P7818968016443018496

`A143249(n+1)/2`
-/

namespace A307902.P7818968016443018496
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A143249 (n + 1) : ℚ) / 2

end

end A307902.P7818968016443018496

/-!
# A307903: Coefficient of x^n in (1 + n*x + n*x^3)^n.

The programs for A307903, the canonical program `A307903.P3395818169637502008` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A307903 has offset 0).

The definition of A307903 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A307903.P3395818169637502008

`∑{#}[floor(n/3), n^(n-2*#)*C(n, 3*#)*C(3*#, #)]`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A307903

/-- `∑{#}[floor(n/3), n^(n-2*#)*C(n, 3*#)*C(3*#, #)]` -/
def P3395818169637502008.Spec : Prop :=
  ∀ n, P3395818169637502008.a n = (A307903 n : ℚ)

end A307903

/-! ## A307903.P6678579287655378950

`A028310(A036777(n)*A277271(n+4))`
-/

namespace A307903.P6678579287655378950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A036777 n * A277271 (n + 4)).toNat

end

end A307903.P6678579287655378950

namespace A307903

/-- `A028310(A036777(n)*A277271(n+4))` -/
def P6678579287655378950.Spec : Prop :=
  ∀ n, P6678579287655378950.a n = A307903 n

end A307903

/-!
# A307904: Coefficient of x^n in (1 + x + n*x^3)^n.

The programs for A307904, the canonical program `A307904.P7435030941076928821` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A307904 has offset 0).

The definition of A307904 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A307904.P7435030941076928821

`∑{#}[floor(n/3), n^#*C(n, 3*#)*C(3*#, #)]`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A307904

/-- `∑{#}[floor(n/3), n^#*C(n, 3*#)*C(3*#, #)]` -/
def P7435030941076928821.Spec : Prop :=
  ∀ n, (P7435030941076928821.a n : ℤ) = A307904 n

theorem P7435030941076928821.correct : P7435030941076928821.Spec := by
  intro n
  simp only [A307904]

end A307904

/-! ## A307904.P10536758222760126601

`A004526(A361917(n)+A205800(n+1))`
-/

namespace A307904.P10536758222760126601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A361917 n + A205800 (n + 1)).toNat

end

end A307904.P10536758222760126601

namespace A307904

/-- `A004526(A361917(n)+A205800(n+1))` -/
def P10536758222760126601.Spec : Prop :=
  ∀ n, P10536758222760126601.a n = A307904 n

end A307904

/-! ## A307904.P14284797743135586065

`A032742(A361917(n)+A205800(n+1))`
-/

namespace A307904.P14284797743135586065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A361917 n + A205800 (n + 1)).toNat

end

end A307904.P14284797743135586065

namespace A307904

/-- `A032742(A361917(n)+A205800(n+1))` -/
def P14284797743135586065.Spec : Prop :=
  ∀ n, P14284797743135586065.a n = A307904 n

end A307904

/-!
# A307905: Coefficient of x^n in (1 + n*x + x^3)^n.

The programs for A307905, the canonical program `A307905.P11851798031918655859` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A307905 has offset 0).

The definition of A307905 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A307905.P11851798031918655859

`∑{#}[floor(n/3), n^(n-3*#)*C(n, 3*#)*C(3*#, #)]`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A307905

/-- `∑{#}[floor(n/3), n^(n-3*#)*C(n, 3*#)*C(3*#, #)]` -/
def P11851798031918655859.Spec : Prop :=
  ∀ n, P11851798031918655859.a n = (A307905 n : ℚ)

end A307905

/-! ## A307905.P16669026195739373520

`A028310(A000272(n)*A037040(n))`
-/

namespace A307905.P16669026195739373520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A000272 n * A037040 n).toNat

end

end A307905.P16669026195739373520

namespace A307905

/-- `A028310(A000272(n)*A037040(n))` -/
def P16669026195739373520.Spec : Prop :=
  ∀ n, P16669026195739373520.a n = A307905 n

end A307905

/-!
# A307906: Coefficient of x^n in 1/(n+1) * (1 + x + n*x^2)^(n+1).

The programs for A307906, the canonical program `A307906.P12089080204878547446` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A307906 has offset 0).

The definition of A307906 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A307906.P12089080204878547446

`∑{#}[floor(n/2), n^#*C(n, 2*#)*A000108(#)]`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A307906

/-- `∑{#}[floor(n/2), n^#*C(n, 2*#)*A000108(#)]` -/
def P12089080204878547446.Spec : Prop :=
  ∀ n, P12089080204878547446.a n = A307906 n

theorem P12089080204878547446.correct : P12089080204878547446.Spec := by
  intro n
  simp only [A307906]

end A307906

/-! ## A307906.P6922666855678100443

`∑{#}[floor(n/2), n^#*C(n, #)*C(n-#, #)/(#+1)]`
-/

namespace A307906.P6922666855678100443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (n ^ k * Nat.choose n k * Nat.choose ((n : ℤ) - (k : ℤ)).toNat k : ℚ) / (k + 1 : ℚ)

end

end A307906.P6922666855678100443

namespace A307906

/-- `∑{#}[floor(n/2), n^#*C(n, #)*C(n-#, #)/(#+1)]` -/
def P6922666855678100443.Spec : Prop :=
  ∀ n, P6922666855678100443.a n = (A307906 n : ℚ)

end A307906

/-! ## A307906.P5872684675927427591

`A306684(∑[4*n])`
-/

namespace A307906.P5872684675927427591
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306684 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A307906.P5872684675927427591

namespace A307906

/-- `A306684(∑[4*n])` -/
def P5872684675927427591.Spec : Prop :=
  ∀ n, P5872684675927427591.a n = A307906 n

end A307906

/-!
# A307907: a(n) is the greatest k such that p^k <= n for any prime factor p of n.

The programs for A307907, the canonical program `A307907.P13472592245579266381` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A307907 has offset 2).

The definition of A307907 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A307907.P13472592245579266381

`floor(log(n+2)/log(A006530(n+2)))`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A307907

/-- `floor(log(n+2)/log(A006530(n+2)))` -/
def P13472592245579266381.Spec : Prop :=
  ∀ n, P13472592245579266381.a n = A307907 (n + 2)

theorem P13472592245579266381.correct : P13472592245579266381.Spec := by
  intro n
  simp only [A307907, Nat.add_sub_cancel]

end A307907

/-! ## A307907.P9376776019976787166

`val(A064446(n+2), A006530(n+2))`
-/

namespace A307907.P9376776019976787166
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A064446 (n + 2)).toNat (A006530 (n + 2)).toNat

end

end A307907.P9376776019976787166

namespace A307907

/-- `val(A064446(n+2), A006530(n+2))` -/
def P9376776019976787166.Spec : Prop :=
  ∀ n, (P9376776019976787166.a n : ℤ) = A307907 (n + 2)

end A307907

/-! ## A307907.P10294141166807634814

`val(A064446(n+2), A007947(n+2))`
-/

namespace A307907.P10294141166807634814
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A064446 (n + 2)).toNat (A007947 (n + 2)).toNat

end

end A307907.P10294141166807634814

namespace A307907

/-- `val(A064446(n+2), A007947(n+2))` -/
def P10294141166807634814.Spec : Prop :=
  ∀ n, (P10294141166807634814.a n : ℤ) = A307907 (n + 2)

end A307907

/-! ## A307907.P12345968133172431800

`val(A064446(n+2), A111089(n+2))`
-/

namespace A307907.P12345968133172431800
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A064446 (n + 2)).toNat (A111089 (n + 2)).toNat

end

end A307907.P12345968133172431800

namespace A307907

/-- `val(A064446(n+2), A111089(n+2))` -/
def P12345968133172431800.Spec : Prop :=
  ∀ n, (P12345968133172431800.a n : ℤ) = A307907 (n + 2)

end A307907

/-! ## A307907.P13662702798408893412

`A179953(n+2)-A065202((n+2)²)`
-/

namespace A307907.P13662702798408893412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179953 (n + 2) - A065202 ((n + 2) ^ 2)

end

end A307907.P13662702798408893412

namespace A307907

/-- `A179953(n+2)-A065202((n+2)²)` -/
def P13662702798408893412.Spec : Prop :=
  ∀ n, P13662702798408893412.a n = A307907 (n + 2)

end A307907

/-! ## A307907.P11227585531923290092

`val(A002944(n+3), A007947(n+2))`
-/

namespace A307907.P11227585531923290092
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A002944 (n + 3)).toNat (A007947 (n + 2)).toNat

end

end A307907.P11227585531923290092

namespace A307907

/-- `val(A002944(n+3), A007947(n+2))` -/
def P11227585531923290092.Spec : Prop :=
  ∀ n, (P11227585531923290092.a n : ℤ) = A307907 (n + 2)

end A307907

/-! ## A307907.P15039674495471523913

`val(A002944(n+3), A088835(n+2))`
-/

namespace A307907.P15039674495471523913
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A002944 (n + 3)).toNat (A088835 (n + 2)).toNat

end

end A307907.P15039674495471523913

namespace A307907

/-- `val(A002944(n+3), A088835(n+2))` -/
def P15039674495471523913.Spec : Prop :=
  ∀ n, (P15039674495471523913.a n : ℤ) = A307907 (n + 2)

end A307907

/-! ## A307907.P6518498207494921733

`val(A003418(n+2), A006530(n+2))`
-/

namespace A307907.P6518498207494921733
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A003418 (n + 2)).toNat (A006530 (n + 2)).toNat

end

end A307907.P6518498207494921733

namespace A307907

/-- `val(A003418(n+2), A006530(n+2))` -/
def P6518498207494921733.Spec : Prop :=
  ∀ n, (P6518498207494921733.a n : ℤ) = A307907 (n + 2)

end A307907

/-! ## A307907.P3472327177342534618

`val(∏[A014963(n+2)], A006530(n+2))`
-/

namespace A307907.P3472327177342534618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (∏ j ∈ Finset.range (n + 1), f1 j).toNat (A006530 (n + 2)).toNat

end

end A307907.P3472327177342534618

namespace A307907

/-- `val(∏[A014963(n+2)], A006530(n+2))` -/
def P3472327177342534618.Spec : Prop :=
  ∀ n, (P3472327177342534618.a n : ℤ) = A307907 (n + 2)

end A307907

/-! ## A307907.P7804076211801478629

`A051904(A064446(n+2))`
-/

namespace A307907.P7804076211801478629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051904 (A064446 (n + 2)).toNat

end

end A307907.P7804076211801478629

namespace A307907

/-- `A051904(A064446(n+2))` -/
def P7804076211801478629.Spec : Prop :=
  ∀ n, P7804076211801478629.a n = A307907 (n + 2)

end A307907

/-!
# A307908: a(n) is the least k such that p^k >= n for any prime factor p of n.

The programs for A307908, the canonical program `A307908.P6597098640586460149` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A307908 has offset 2).

The definition of A307908 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A307908.P6597098640586460149

`ceil(log(n+2)/log(A020639(n+2)))`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A307908

/-- `ceil(log(n+2)/log(A020639(n+2)))` -/
def P6597098640586460149.Spec : Prop :=
  ∀ n, P6597098640586460149.a n = A307908 (n + 2)

theorem P6597098640586460149.correct : P6597098640586460149.Spec := by
  intro n
  simp only [A307908, Nat.add_sub_cancel]

end A307908

/-! ## A307908.P8210738945060218553

`A280363(n+2)+A057427(A344876(n+2))`
-/

namespace A307908.P8210738945060218553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280363 (n + 2) + A057427 (A344876 (n + 2)).toNat

end

end A307908.P8210738945060218553

namespace A307908

/-- `A280363(n+2)+A057427(A344876(n+2))` -/
def P8210738945060218553.Spec : Prop :=
  ∀ n, P8210738945060218553.a n = A307908 (n + 2)

end A307908

/-! ## A307908.P2361704668540528307

`val(A002944(n+1), A092067(n+1))+1`
-/

namespace A307908.P2361704668540528307
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A002944 (n + 1)).toNat (A092067 (n + 1)).toNat + 1

end

end A307908.P2361704668540528307

namespace A307908

/-- `val(A002944(n+1), A092067(n+1))+1` -/
def P2361704668540528307.Spec : Prop :=
  ∀ n, (P2361704668540528307.a n : ℤ) = A307908 (n + 2)

end A307908

/-! ## A307908.P1630398542386394126

`A005496(val(A002944(n+1), A092067(n+1)))`
-/

namespace A307908.P1630398542386394126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005496 (SequenceMachineLib.valuation (A002944 (n + 1)).toNat (A092067 (n + 1)).toNat)

end

end A307908.P1630398542386394126

namespace A307908

/-- `A005496(val(A002944(n+1), A092067(n+1)))` -/
def P1630398542386394126.Spec : Prop :=
  ∀ n, P1630398542386394126.a n = A307908 (n + 2)

end A307908

/-! ## A307908.P3483949858649918238

`A005555(val(A002944(n+1), A092067(n+1)))`
-/

namespace A307908.P3483949858649918238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005555 (SequenceMachineLib.valuation (A002944 (n + 1)).toNat (A092067 (n + 1)).toNat)

end

end A307908.P3483949858649918238

namespace A307908

/-- `A005555(val(A002944(n+1), A092067(n+1)))` -/
def P3483949858649918238.Spec : Prop :=
  ∀ n, P3483949858649918238.a n = A307908 (n + 2)

end A307908

/-! ## A307908.P3395723745197908531

`val(A003418(n), A092067(n+1))+1`
-/

namespace A307908.P3395723745197908531
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A003418 n).toNat (A092067 (n + 1)).toNat + 1

end

end A307908.P3395723745197908531

namespace A307908

/-- `val(A003418(n), A092067(n+1))+1` -/
def P3395723745197908531.Spec : Prop :=
  ∀ n, (P3395723745197908531.a n : ℤ) = A307908 (n + 2)

end A307908

/-! ## A307908.P16569891237759608723

`A005496(val(A003418(n), A092067(n+1)))`
-/

namespace A307908.P16569891237759608723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005496 (SequenceMachineLib.valuation (A003418 n).toNat (A092067 (n + 1)).toNat)

end

end A307908.P16569891237759608723

namespace A307908

/-- `A005496(val(A003418(n), A092067(n+1)))` -/
def P16569891237759608723.Spec : Prop :=
  ∀ n, P16569891237759608723.a n = A307908 (n + 2)

end A307908

/-! ## A307908.P13325601193877341000

`A005555(val(A003418(n), A092067(n+1)))`
-/

namespace A307908.P13325601193877341000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005555 (SequenceMachineLib.valuation (A003418 n).toNat (A092067 (n + 1)).toNat)

end

end A307908.P13325601193877341000

namespace A307908

/-- `A005555(val(A003418(n), A092067(n+1)))` -/
def P13325601193877341000.Spec : Prop :=
  ∀ n, P13325601193877341000.a n = A307908 (n + 2)

end A307908

/-! ## A307908.P10111751898174429660

`A199344(val(A003418(n), A092067(n+1)))`
-/

namespace A307908.P10111751898174429660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199344 (SequenceMachineLib.valuation (A003418 n).toNat (A092067 (n + 1)).toNat)

end

end A307908.P10111751898174429660

namespace A307908

/-- `A199344(val(A003418(n), A092067(n+1)))` -/
def P10111751898174429660.Spec : Prop :=
  ∀ n, P10111751898174429660.a n = A307908 (n + 2)

end A307908

/-! ## A307908.P9033433535822921249

`val(A003418(n+1), A020639(n+2))+1`
-/

namespace A307908.P9033433535822921249
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A003418 (n + 1)).toNat (A020639 (n + 2)).toNat + 1

end

end A307908.P9033433535822921249

namespace A307908

/-- `val(A003418(n+1), A020639(n+2))+1` -/
def P9033433535822921249.Spec : Prop :=
  ∀ n, (P9033433535822921249.a n : ℤ) = A307908 (n + 2)

end A307908

/-!
# A307909: Number of binary strings of length n whose only palindromic prefixes are "1" and "11".

The programs for A307909, there is no canonical definition to state claims against.
-/

/-! ## A307909.P9883957920921137675

`A000051(n)-A248562(A094373(n))`
-/

namespace A307909.P9883957920921137675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n - A248562 (A094373 n).toNat

end

end A307909.P9883957920921137675

/-! ## A307909.P3145794971482617292

`A002024(A148200(n))`
-/

namespace A307909.P3145794971482617292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A148200 n).toNat

end

end A307909.P3145794971482617292

/-! ## A307909.P6215212268081009980

`A168255(A104779(n))`
-/

namespace A307909.P6215212268081009980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168255 (A104779 n).toNat

end

end A307909.P6215212268081009980

/-! ## A307909.P5529653389643748773

`A225687(A148350(n))`
-/

namespace A307909.P5529653389643748773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225687 (A148350 n).toNat

end

end A307909.P5529653389643748773

/-! ## A307909.P10886928728228408346

`A328869(A191317(n))`
-/

namespace A307909.P10886928728228408346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328869 (A191317 n).toNat

end

end A307909.P10886928728228408346

/-!
# A307910: Square array A(n,k), n >= 0, k >= 0, read by antidiagonals, where column k is the expansion of 1/sqrt(1 - 2*k*x + k*(k-4)*x^2).

The programs for A307910, there is no canonical definition to state claims against.
-/

/-! ## A307910.P3376546492504095702

`A030706(A255961(n))`
-/

namespace A307910.P3376546492504095702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030706 ((A255961 n).toNat + 1)

end

end A307910.P3376546492504095702

/-! ## A307910.P7660178531336372377

`A351831(A009999(n)+char[∑[n]])`
-/

namespace A307910.P7660178531336372377
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351831 (A009999 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)).toNat

end

end A307910.P7660178531336372377

/-! ## A307910.P11054039969926589816

`A186745(A306024(n))+A143325(n+1)`
-/

namespace A307910.P11054039969926589816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186745 (A306024 n).toNat + A143325 (n + 1)

end

end A307910.P11054039969926589816

/-!
# A307911: Coefficient of x^n in expansion of (1 - n*x - n*x^2)^n.

The programs for A307911, the canonical program `A307911.P18212035335371700798` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A307911 has offset 0).

The definition of A307911 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A307911.P18212035335371700798

`∑{#}[floor(n/2), (-n)^(n-#)*C(n, #)*C(n-#, #)]`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A307911

/-- `∑{#}[floor(n/2), (-n)^(n-#)*C(n, #)*C(n-#, #)]` -/
def P18212035335371700798.Spec : Prop :=
  ∀ n, P18212035335371700798.a n = (A307911 n : ℚ)

end A307911

/-! ## A307911.P1933653027701010726

`A307819(∑[4*n])`
-/

namespace A307911.P1933653027701010726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307819 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A307911.P1933653027701010726

namespace A307911

/-- `A307819(∑[4*n])` -/
def P1933653027701010726.Spec : Prop :=
  ∀ n, P1933653027701010726.a n = A307911 n

end A307911

/-! ## A307911.P4331768897991206937

`A307819(A106232(n+1))+A000038(n)`
-/

namespace A307911.P4331768897991206937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307819 (A106232 (n + 1)).toNat + A000038 n

end

end A307911.P4331768897991206937

namespace A307911

/-- `A307819(A106232(n+1))+A000038(n)` -/
def P4331768897991206937.Spec : Prop :=
  ∀ n, P4331768897991206937.a n = A307911 n

end A307911

/-! ## A307911.P668981324002667220

`A307819(A106232(n+1))+and(2, A065889(n+4))`
-/

namespace A307911.P668981324002667220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307819 (A106232 (n + 1)).toNat + Int.land 2 (A065889 (n + 4))

end

end A307911.P668981324002667220

namespace A307911

/-- `A307819(A106232(n+1))+and(2, A065889(n+4))` -/
def P668981324002667220.Spec : Prop :=
  ∀ n, P668981324002667220.a n = A307911 n

end A307911

/-!
# A307912: a(n) = n - 1 - pi(2*n-1) + pi(n), where pi is the prime counting function.

The programs for A307912, the canonical program `A307912.P16465390736337672115` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A307912 has offset 1).

The definition of A307912 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n-A000720(2*(n+1)-1)+A000720(n+1)` (program `A307912.P16465390736337672115`, by `A307912.P16465390736337672115.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A307912.P17749538653944289286

`n-A060715(n+1)`
-/

namespace A307912.P17749538653944289286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A060715 (n + 1)

end

end A307912.P17749538653944289286

namespace A307912

/-- `n-A060715(n+1)` -/
def P17749538653944289286.Spec : Prop :=
  ∀ n, P17749538653944289286.a n = A307912 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17749538653944289286.correct : P17749538653944289286.Spec := by
  intro n
  simp only [A307912, Nat.add_sub_cancel, A307912.P17749538653944289286.a, A307912.P16465390736337672115.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A060715, A060715.P10531387244247681265.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A307912

/-! ## A307912.P16465390736337672115

`n-A000720(2*(n+1)-1)+A000720(n+1)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A307912

/-- `n-A000720(2*(n+1)-1)+A000720(n+1)` -/
def P16465390736337672115.Spec : Prop :=
  ∀ n, P16465390736337672115.a n = A307912 (n + 1)

theorem P16465390736337672115.correct : P16465390736337672115.Spec := by
  intro n
  simp only [A307912, Nat.add_sub_cancel]

end A307912

/-! ## A307912.P12959257378973128175

`row(C(A376759(1+n), 2))`
-/

namespace A307912.P12959257378973128175
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose (A376759 (1 + n)).toNat 2)

end

end A307912.P12959257378973128175

namespace A307912

/-- `row(C(A376759(1+n), 2))` -/
def P12959257378973128175.Spec : Prop :=
  ∀ n, (P12959257378973128175.a n : ℤ) = A307912 (n + 1)

end A307912

/-! ## A307912.P10020140231401339463

`(A376759(n+1)-1)%(n+1)`
-/

namespace A307912.P10020140231401339463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A376759 (n + 1) - 1) (n + 1 : ℤ)

end

end A307912.P10020140231401339463

namespace A307912

/-- `(A376759(n+1)-1)%(n+1)` -/
def P10020140231401339463.Spec : Prop :=
  ∀ n, P10020140231401339463.a n = A307912 (n + 1)

end A307912

/-! ## A307912.P4109641805434045550

`(n-A108954(1+n))%(n+1)`
-/

namespace A307912.P4109641805434045550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) - A108954 (1 + n)) (n + 1 : ℤ)

end

end A307912.P4109641805434045550

namespace A307912

/-- `(n-A108954(1+n))%(n+1)` -/
def P4109641805434045550.Spec : Prop :=
  ∀ n, P4109641805434045550.a n = A307912 (n + 1)

end A307912

/-! ## A307912.P2654976416918762185

`abs(A060715(abs(Δ[n²]-n))-n)`
-/

namespace A307912.P2654976416918762185
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(A060715 |(f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)|.toNat - (n : ℤ))|

end

end A307912.P2654976416918762185

namespace A307912

/-- `abs(A060715(abs(Δ[n²]-n))-n)` -/
def P2654976416918762185.Spec : Prop :=
  ∀ n, P2654976416918762185.a n = A307912 (n + 1)

end A307912

/-! ## A307912.P415306341438403511

`n-A056171(2*(n+1))%(n+1)`
-/

namespace A307912.P415306341438403511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.tmod (A056171 (2 * (n + 1))) (n + 1 : ℤ)

end

end A307912.P415306341438403511

namespace A307912

/-- `n-A056171(2*(n+1))%(n+1)` -/
def P415306341438403511.Spec : Prop :=
  ∀ n, P415306341438403511.a n = A307912 (n + 1)

end A307912

/-! ## A307912.P17112886772482751669

`floor(A075084(n+1)-atan(∑{e}[n+1, #]))`
-/

namespace A307912.P17112886772482751669
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A075084 (n + 1) : ℝ) - Real.arctan ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℝ)⌋

end

end A307912.P17112886772482751669

namespace A307912

/-- `floor(A075084(n+1)-atan(∑{e}[n+1, #]))` -/
def P17112886772482751669.Spec : Prop :=
  ∀ n, P17112886772482751669.a n = A307912 (n + 1)

end A307912

/-! ## A307912.P11568791868873758751

`n-A056171(A103517(n))`
-/

namespace A307912.P11568791868873758751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A056171 (A103517 n).toNat

end

end A307912.P11568791868873758751

namespace A307912

/-- `n-A056171(A103517(n))` -/
def P11568791868873758751.Spec : Prop :=
  ∀ n, P11568791868873758751.a n = A307912 (n + 1)

end A307912

/-! ## A307912.P10953561481775075657

`A376759(n+1)+A057428(n)`
-/

namespace A307912.P10953561481775075657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376759 (n + 1) + A057428 n

end

end A307912.P10953561481775075657

namespace A307912

/-- `A376759(n+1)+A057428(n)` -/
def P10953561481775075657.Spec : Prop :=
  ∀ n, P10953561481775075657.a n = A307912 (n + 1)

end A307912

/-! ## A307912.P12897999720954808434

`A028310(n)-A108954(n+1)`
-/

namespace A307912.P12897999720954808434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n - A108954 (n + 1)

end

end A307912.P12897999720954808434

namespace A307912

/-- `A028310(n)-A108954(n+1)` -/
def P12897999720954808434.Spec : Prop :=
  ∀ n, P12897999720954808434.a n = A307912 (n + 1)

end A307912

/-! ## A307912.P7970341572078862711

`A376759(n+1)-A057427(n)`
-/

namespace A307912.P7970341572078862711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376759 (n + 1) - A057427 n

end

end A307912.P7970341572078862711

namespace A307912

/-- `A376759(n+1)-A057427(n)` -/
def P7970341572078862711.Spec : Prop :=
  ∀ n, P7970341572078862711.a n = A307912 (n + 1)

end A307912

/-! ## A307912.P7739785113710211543

`A077150(n+1)+A016035(n+1)`
-/

namespace A307912.P7739785113710211543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077150 (n + 1) + A016035 (n + 1)

end

end A307912.P7739785113710211543

namespace A307912

/-- `A077150(n+1)+A016035(n+1)` -/
def P7739785113710211543.Spec : Prop :=
  ∀ n, P7739785113710211543.a n = A307912 (n + 1)

end A307912

/-! ## A307912.P5780655213120570540

`A210469(n+1)+A033270(n+1)`
-/

namespace A307912.P5780655213120570540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210469 (n + 1) + A033270 (n + 1)

end

end A307912.P5780655213120570540

namespace A307912

/-- `A210469(n+1)+A033270(n+1)` -/
def P5780655213120570540.Spec : Prop :=
  ∀ n, P5780655213120570540.a n = A307912 (n + 1)

end A307912

/-! ## A307912.P15765529242057060956

`A028310(n)-A056171(2*(n+1))`
-/

namespace A307912.P15765529242057060956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n - A056171 (2 * (n + 1))

end

end A307912.P15765529242057060956

namespace A307912

/-- `A028310(n)-A056171(2*(n+1))` -/
def P15765529242057060956.Spec : Prop :=
  ∀ n, P15765529242057060956.a n = A307912 (n + 1)

end A307912

/-! ## A307912.P16796302321499059517

`A000720(n+1)+n-A099801(n)`
-/

namespace A307912.P16796302321499059517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (n + 1) + ((n : ℤ) - A099801 n)

end

end A307912.P16796302321499059517

namespace A307912

/-- `A000720(n+1)+n-A099801(n)` -/
def P16796302321499059517.Spec : Prop :=
  ∀ n, P16796302321499059517.a n = A307912 (n + 1)

end A307912

/-! ## A307912.P10465821754521482374

`A000007(n)-A108954(n+1)+n`
-/

namespace A307912.P10465821754521482374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n - A108954 (n + 1) + (n : ℤ)

end

end A307912.P10465821754521482374

namespace A307912

/-- `A000007(n)-A108954(n+1)+n` -/
def P10465821754521482374.Spec : Prop :=
  ∀ n, P10465821754521482374.a n = A307912 (n + 1)

end A307912

/-! ## A307912.P10023372612941180373

`A057428(n)*A060715(n+1)+n`
-/

namespace A307912.P10023372612941180373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n * A060715 (n + 1) + (n : ℤ)

end

end A307912.P10023372612941180373

namespace A307912

/-- `A057428(n)*A060715(n+1)+n` -/
def P10023372612941180373.Spec : Prop :=
  ∀ n, P10023372612941180373.a n = A307912 (n + 1)

end A307912

/-! ## A307912.P14539214702986228601

`A057428(n)*A108954(n+1)+n`
-/

namespace A307912.P14539214702986228601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n * A108954 (n + 1) + (n : ℤ)

end

end A307912.P14539214702986228601

namespace A307912

/-- `A057428(n)*A108954(n+1)+n` -/
def P14539214702986228601.Spec : Prop :=
  ∀ n, P14539214702986228601.a n = A307912 (n + 1)

end A307912

/-! ## A307912.P13731410457595626501

`(n-A108954(n+1))*A057427(n)`
-/

namespace A307912.P13731410457595626501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - A108954 (n + 1)) * A057427 n

end

end A307912.P13731410457595626501

namespace A307912

/-- `(n-A108954(n+1))*A057427(n)` -/
def P13731410457595626501.Spec : Prop :=
  ∀ n, P13731410457595626501.a n = A307912 (n + 1)

end A307912

/-!
# A307913: Numbers without the decimal digits 3, 6 and 9.

The programs for A307913, the canonical program `A307913.P6911730977743810528` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A307913 has offset 1).

The definition of A307913 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2402 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A307913.P6911730977743810528

`record[n/gcd(3, A051801(n))]`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A307913

/-- `record[n/gcd(3, A051801(n))]` -/
def P6911730977743810528.Spec : Prop :=
  ∀ n, P6911730977743810528.a n = (A307913 (n + 1) : ℚ)

end A307913

/-! ## A307913.P10974333732305264735

`lt[A035377(A051801(n)), 1]`
-/

namespace A307913.P10974333732305264735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035377 (A051801 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A307913.P10974333732305264735

namespace A307913

/-- `lt[A035377(A051801(n)), 1]` -/
def P10974333732305264735.Spec : Prop :=
  ∀ n, (P10974333732305264735.a n : ℤ) = A307913 (n + 1)

end A307913

/-! ## A307913.P7338517293221197795

`A235049(A028374(1+n))`
-/

namespace A307913.P7338517293221197795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235049 (A028374 (1 + n)).toNat

end

end A307913.P7338517293221197795

namespace A307913

/-- `A235049(A028374(1+n))` -/
def P7338517293221197795.Spec : Prop :=
  ∀ n, P7338517293221197795.a n = A307913 (n + 1)

end A307913

/-! ## A307913.P5441845924573459221

`eq[n, A222239(A004181(n))]`
-/

namespace A307913.P5441845924573459221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222239 (A004181 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A307913.P5441845924573459221

namespace A307913

/-- `eq[n, A222239(A004181(n))]` -/
def P5441845924573459221.Spec : Prop :=
  ∀ n, (P5441845924573459221.a n : ℤ) = A307913 (n + 1)

end A307913

/-! ## A307913.P7267136005764661181

`eq[n, A222236(A004184(n))]`
-/

namespace A307913.P7267136005764661181
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222236 (A004184 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A307913.P7267136005764661181

namespace A307913

/-- `eq[n, A222236(A004184(n))]` -/
def P7267136005764661181.Spec : Prop :=
  ∀ n, (P7267136005764661181.a n : ℤ) = A307913 (n + 1)

end A307913

/-! ## A307913.P15324782140068675135

`eq[n, A222251(A004178(n))]`
-/

namespace A307913.P15324782140068675135
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222251 (A004178 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A307913.P15324782140068675135

namespace A307913

/-- `eq[n, A222251(A004178(n))]` -/
def P15324782140068675135.Spec : Prop :=
  ∀ n, (P15324782140068675135.a n : ℤ) = A307913 (n + 1)

end A307913

/-! ## A307913.P18066785390315030689

`eq[n, A222239(A222236(n))]`
-/

namespace A307913.P18066785390315030689
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222239 (A222236 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A307913.P18066785390315030689

namespace A307913

/-- `eq[n, A222239(A222236(n))]` -/
def P18066785390315030689.Spec : Prop :=
  ∀ n, (P18066785390315030689.a n : ℤ) = A307913 (n + 1)

end A307913

/-! ## A307913.P6848609012334733360

`eq[A222236(n), A222251(n)]`
-/

namespace A307913.P6848609012334733360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222236 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222251 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A307913.P6848609012334733360

namespace A307913

/-- `eq[A222236(n), A222251(n)]` -/
def P6848609012334733360.Spec : Prop :=
  ∀ n, (P6848609012334733360.a n : ℤ) = A307913 (n + 1)

end A307913

/-! ## A307913.P3681627994299834326

`eq[n, A222251(A222239(n))]`
-/

namespace A307913.P3681627994299834326
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222251 (A222239 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A307913.P3681627994299834326

namespace A307913

/-- `eq[n, A222251(A222239(n))]` -/
def P3681627994299834326.Spec : Prop :=
  ∀ n, (P3681627994299834326.a n : ℤ) = A307913 (n + 1)

end A307913

/-! ## A307913.P16218560128500380801

`eq[A107128(n), A222239(A107128(n))]`
-/

namespace A307913.P16218560128500380801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107128 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222239 (A107128 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A307913.P16218560128500380801

namespace A307913

/-- `eq[A107128(n), A222239(A107128(n))]` -/
def P16218560128500380801.Spec : Prop :=
  ∀ n, (P16218560128500380801.a n : ℤ) = A307913 (n + 1)

end A307913

/-! ## A307913.P6438726668878832917

`eq[1, A234959(2*A051801(n))]`
-/

namespace A307913.P6438726668878832917
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234959 (2 * A051801 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A307913.P6438726668878832917

namespace A307913

/-- `eq[1, A234959(2*A051801(n))]` -/
def P6438726668878832917.Spec : Prop :=
  ∀ n, (P6438726668878832917.a n : ℤ) = A307913 (n + 1)

end A307913

/-!
# A307916: Number of (undirected) paths in the n X n antelope graph.

The programs for A307916, there is no canonical definition to state claims against.
-/

/-! ## A307916.P3497878810062791089

`A178746(Δ[A276284(n)])`
-/

namespace A307916.P3497878810062791089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276284 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178746 (f1 (n + 1) - f1 n).toNat

end

end A307916.P3497878810062791089

/-! ## A307916.P4545987878843817056

`and(A008611(A150801(n)), A150853(n))`
-/

namespace A307916.P4545987878843817056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008611 (A150801 n).toNat) (A150853 n)

end

end A307916.P4545987878843817056

/-!
# A307918: Number of (undirected) paths in the n-dipyramidal graph.

The programs for A307918, the canonical program `A307918.P9839045558694094098` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A307918 has offset 1).

The definition of A307918 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A307918.P9839045558694094098

`ogf((3+5x-8x^2+60x^3-11x^4+47x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A307918

/-- `ogf((3+5x-8x^2+60x^3-11x^4+47x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P9839045558694094098.Spec : Prop :=
  ∀ n, P9839045558694094098.a n = A307918 (n + 1)

theorem P9839045558694094098.correct : P9839045558694094098.Spec := by
  intro n
  simp only [A307918, Nat.add_sub_cancel]

end A307918

/-!
# A307921: Number of (undirected) paths in the n-book graph.

The programs for A307921, the canonical program `A307921.P4320545813709548895` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A307921 has offset 1).

The definition of A307921 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A307921.P3174699768381387340

`ogf((12+x+12x^2-x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A307921.P3174699768381387340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [12, 1, 12, -1] [1, -4, 6, -4, 1] n

end

end A307921.P3174699768381387340

namespace A307921

/-- `ogf((12+x+12x^2-x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P3174699768381387340.Spec : Prop :=
  ∀ n, P3174699768381387340.a n = A307921 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3174699768381387340.correct : P3174699768381387340.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A307921, Nat.add_sub_cancel, A307921.P3174699768381387340.a, A307921.P4320545813709548895.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A307921

/-! ## A307921.P4320545813709548895

`4*(n+1)^3+(n+1)²+6*(n+1)+1`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A307921

/-- `4*(n+1)^3+(n+1)²+6*(n+1)+1` -/
def P4320545813709548895.Spec : Prop :=
  ∀ n, (P4320545813709548895.a n : ℤ) = A307921 (n + 1)

theorem P4320545813709548895.correct : P4320545813709548895.Spec := by
  intro n
  simp only [A307921, Nat.add_sub_cancel]

end A307921

/-! ## A307921.P8268192684180230199

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=12, a(1)=49, a(2)=136, a(3)=297`
-/

namespace A307921.P8268192684180230199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [12, 49, 136, 297] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A307921.P8268192684180230199

namespace A307921

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P8268192684180230199.Spec : Prop :=
  ∀ n, P8268192684180230199.a n = A307921 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P8268192684180230199.correct : P8268192684180230199.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A307921, Nat.add_sub_cancel, A307921.P8268192684180230199.a, A307921.P4320545813709548895.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A307921, Nat.add_sub_cancel, A307921.P8268192684180230199.a, A307921.P4320545813709548895.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A307921

/-! ## A307921.P14973806556234912625

`∑[A167585(n+1)-A103517(n)]`
-/

namespace A307921.P14973806556234912625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167585 (n + 1) - A103517 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A307921.P14973806556234912625

namespace A307921

/-- `∑[A167585(n+1)-A103517(n)]` -/
def P14973806556234912625.Spec : Prop :=
  ∀ n, P14973806556234912625.a n = A307921 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14973806556234912625.correct : P14973806556234912625.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A307921] [A307921.P14973806556234912625.f1, A307921.P14973806556234912625.a, A307921.P4320545813709548895.a] [A103517, A103517.P5904106709824261984.a, A167585, A167585.P8051939130285331233.a]

end A307921

/-!
# A307923: Number of (undirected) Hamiltonian cycles in the n-cocktail party graph.

The programs for A307923, the canonical program `A307923.P5766135449314183880` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A307923 has offset 1).

The definition of A307923 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A307923.P5766135449314183880

`A129348(n+1)/2`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A307923

/-- `A129348(n+1)/2` -/
def P5766135449314183880.Spec : Prop :=
  ∀ n, P5766135449314183880.a n = (A307923 (n + 1) : ℚ)

end A307923

/-! ## A307923.P4519174598961165482

`A002866(n)*A003436(n+1)`
-/

namespace A307923.P4519174598961165482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002866 n * A003436 (n + 1)

end

end A307923.P4519174598961165482

namespace A307923

/-- `A002866(n)*A003436(n+1)` -/
def P4519174598961165482.Spec : Prop :=
  ∀ n, P4519174598961165482.a n = A307923 (n + 1)

end A307923

/-! ## A307923.P11041223604507684425

`A000165(n)*A003436(n+1)/2`
-/

namespace A307923.P11041223604507684425
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000165 n * A003436 (n + 1) : ℚ) / 2

end

end A307923.P11041223604507684425

namespace A307923

/-- `A000165(n)*A003436(n+1)/2` -/
def P11041223604507684425.Spec : Prop :=
  ∀ n, P11041223604507684425.a n = (A307923 (n + 1) : ℚ)

end A307923

/-! ## A307923.P4332636405997813902

`∏[A004277(n)]*A003436(n+1)/2`
-/

namespace A307923.P4332636405997813902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∏ j ∈ Finset.range (n + 1), f1 j) * A003436 (n + 1) : ℤ) : ℚ) / 2

end

end A307923.P4332636405997813902

namespace A307923

/-- `∏[A004277(n)]*A003436(n+1)/2` -/
def P4332636405997813902.Spec : Prop :=
  ∀ n, P4332636405997813902.a n = (A307923 (n + 1) : ℚ)

end A307923

/-! ## A307923.P15901497712534529487

`A006882(2*n)/2*A003436(n+1)`
-/

namespace A307923.P15901497712534529487
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006882 (2 * n) : ℚ) / 2 * (A003436 (n + 1) : ℚ)

end

end A307923.P15901497712534529487

namespace A307923

/-- `A006882(2*n)/2*A003436(n+1)` -/
def P15901497712534529487.Spec : Prop :=
  ∀ n, P15901497712534529487.a n = (A307923 (n + 1) : ℚ)

end A307923

/-!
# A307924: Number of (undirected) Hamiltonian cycles in the complete tripartite graph K_{n,n,n}.

The programs for A307924, the canonical program `A307924.P12587202113129683290` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A307924 has offset 1).

The definition of A307924 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A307924.P12587202113129683290

`A234365(n+1)/2`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A307924

/-- `A234365(n+1)/2` -/
def P12587202113129683290.Spec : Prop :=
  ∀ n, P12587202113129683290.a n = (A307924 (n + 1) : ℚ)

end A307924

/-! ## A307924.P7943218204324557711

`A296546(∑[n]+(n+1)²)`
-/

namespace A307924.P7943218204324557711
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296546 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 1) ^ 2)

end

end A307924.P7943218204324557711

namespace A307924

/-- `A296546(∑[n]+(n+1)²)` -/
def P7943218204324557711.Spec : Prop :=
  ∀ n, P7943218204324557711.a n = A307924 (n + 1)

end A307924

/-! ## A307924.P4016544770304095443

`record[A234365(A134478(n))/2]`
-/

namespace A307924.P4016544770304095443
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A234365 (A134478 n).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A307924.P4016544770304095443

namespace A307924

/-- `record[A234365(A134478(n))/2]` -/
def P4016544770304095443.Spec : Prop :=
  ∀ n, P4016544770304095443.a n = (A307924 (n + 1) : ℚ)

end A307924

/-! ## A307924.P12534998311985532441

`record[A234365(A323889(n))/2]`
-/

namespace A307924.P12534998311985532441
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A234365 (A323889 n).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A307924.P12534998311985532441

namespace A307924

/-- `record[A234365(A323889(n))/2]` -/
def P12534998311985532441.Spec : Prop :=
  ∀ n, P12534998311985532441.a n = (A307924 (n + 1) : ℚ)

end A307924

/-! ## A307924.P13067011049146192954

`record[ratio[A234365(A050603(n))]]`
-/

namespace A307924.P13067011049146192954
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234365 (A050603 n).toNat

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A307924.P13067011049146192954

namespace A307924

/-- `record[ratio[A234365(A050603(n))]]` -/
def P13067011049146192954.Spec : Prop :=
  ∀ n, P13067011049146192954.a n = (A307924 (n + 1) : ℚ)

end A307924

/-!
# A307925: Number of (undirected) Hamiltonian cycles in the n-folded cube graph.

The programs for A307925, there is no canonical definition to state claims against.
-/

/-! ## A307925.P3695651024291155697

`A280847(n+2)/2`
-/

namespace A307925.P3695651024291155697
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A280847 (n + 2) : ℚ) / 2

end

end A307925.P3695651024291155697

/-!
# A307926: Number of (undirected) Hamiltonian cycles in the n-halved cube graph.

The programs for A307926, there is no canonical definition to state claims against.
-/

/-! ## A307926.P10413721873583995566

`A281255(n+2)/2`
-/

namespace A307926.P10413721873583995566
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A281255 (n + 2) : ℚ) / 2

end

end A307926.P10413721873583995566

/-!
# A307927: Number of (undirected) Hamiltonian cycles in the n-Mycielski graph.

The programs for A307927, there is no canonical definition to state claims against.
-/

/-! ## A307927.P13001114814009163005

`A143247(n+1)/2`
-/

namespace A307927.P13001114814009163005
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A143247 (n + 1) : ℚ) / 2

end

end A307927.P13001114814009163005

/-!
# A307930: Number of (undirected) Hamiltonian circuits in the n-triangular graph.

The programs for A307930, there is no canonical definition to state claims against.
-/

/-! ## A307930.P17605040186556539863

`A129349(n+2)/2`
-/

namespace A307930.P17605040186556539863
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129349 (n + 2) : ℚ) / 2

end

end A307930.P17605040186556539863

/-!
# A307931: Number of (undirected) Hamiltonian cycles in the n-triangular honeycomb bishop graph.

The programs for A307931, there is no canonical definition to state claims against.
-/

/-! ## A307931.P11679477247132824572

`A032729(A338553(n!))`
-/

namespace A307931.P11679477247132824572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032729 (A338553 (Nat.factorial n)).toNat

end

end A307931.P11679477247132824572

/-!
# A307932: Number of (undirected) Hamiltonian paths in the n-Andrásfai graph.

The programs for A307932, there is no canonical definition to state claims against.
-/

/-! ## A307932.P1455312359829081681

`A137884(n+1)/2`
-/

namespace A307932.P1455312359829081681
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A137884 (n + 1) : ℚ) / 2

end

end A307932.P1455312359829081681

/-! ## A307932.P6547580554115442661

`record[ratio[A137884(A193592(n))]]`
-/

namespace A307932.P6547580554115442661
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137884 (A193592 n).toNat

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A307932.P6547580554115442661

/-! ## A307932.P6757954283517738796

`record[ratio[A137884(A211161(n+1))]]`
-/

namespace A307932.P6757954283517738796
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137884 (A211161 (n + 1)).toNat

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A307932.P6757954283517738796

/-!
# A307933: Number of (undirected) Hamiltonian paths in the n-antiprism graph.

The programs for A307933, the canonical program `A307933.P16285135322878174457` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A307933 has offset 3).

The definition of A307933 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A124352, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A307933.P17761775584143090840

`A124352(n+3)/2`
-/

namespace A307933.P17761775584143090840
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A124352 (n + 3) : ℚ) / 2

end

end A307933.P17761775584143090840

namespace A307933

/-- `A124352(n+3)/2` -/
def P17761775584143090840.Spec : Prop :=
  ∀ n, P17761775584143090840.a n = (A307933 (n + 3) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P17761775584143090840.correct : P17761775584143090840.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A307933, Nat.add_sub_cancel, A307933.P17761775584143090840.a, A307933.P16285135322878174457.a, A124352, A124352.P5002608849969146874.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [120, -192, -120, 168, 122, -146, -82, 30, 28] [1, -5, 6, 4, -7, -5, 5, 3, -1, -1] [1] [1, -5, 6, 4, -7, -5, 5, 3, -1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 3 - 3 = m by omega, show m + 4 - 3 = m + 1 by omega, show m + 5 - 3 = m + 2 by omega, show m + 6 - 3 = m + 3 by omega, show m + 7 - 3 = m + 4 by omega, show m + 8 - 3 = m + 5 by omega, show m + 9 - 3 = m + 6 by omega, show m + 10 - 3 = m + 7 by omega, show m + 11 - 3 = m + 8 by omega, show m + 12 - 3 = m + 9 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [240, -384, -240, 336, 244, -292, -164, 60, 56] [1, -5, 6, 4, -7, -5, 5, 3, -1, -1] [1] [1, -5, 6, 4, -7, -5, 5, 3, -1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A307933

/-! ## A307933.P16285135322878174457

`ogf((120-192x-120x^2+168x^3+122x^4-146x^5-82x^6+30x^7+28x^8)/(1-5x+6x^2+4x^3-7x^4-5x^5+5x^6+3x^7-x^8-x^9))`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A307933

/-- `ogf((120-192x-120x^2+168x^3+122x^4-146x^5-82x^6+30x^7+28x^8)/(1-5x+6x^2+4x^3-7x^4-5x^5+5x^6+3x^7-x^8-x^9))` -/
def P16285135322878174457.Spec : Prop :=
  ∀ n, P16285135322878174457.a n = A307933 (n + 3)

theorem P16285135322878174457.correct : P16285135322878174457.Spec := by
  intro n
  simp only [A307933, Nat.add_sub_cancel]

end A307933

/-! ## A307933.P2796992818559799326

`A273943(A124352(n+3))`
-/

namespace A307933.P2796992818559799326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A124352 (n + 3)).toNat

end

end A307933.P2796992818559799326

namespace A307933

/-- `A273943(A124352(n+3))` -/
def P2796992818559799326.Spec : Prop :=
  ∀ n, P2796992818559799326.a n = A307933 (n + 3)

end A307933

/-!
# A307934: Number of (undirected) Hamiltonian paths in the n X n black bishop graph.

The programs for A307934, there is no canonical definition to state claims against.
-/

/-! ## A307934.P8434974995920993248

`A307556(n+1)/A000034(n)`
-/

namespace A307934.P8434974995920993248
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A307556 (n + 1) : ℚ) / (A000034 n : ℚ)

end

end A307934.P8434974995920993248

/-! ## A307934.P1697893633554838303

`A307556(n+1)/A040001(n+1)`
-/

namespace A307934.P1697893633554838303
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A307556 (n + 1) : ℚ) / (A040001 (n + 1) : ℚ)

end

end A307934.P1697893633554838303

/-! ## A307934.P12327675016830338025

`A307556(n+1)/gcd(2, A008814(n))`
-/

namespace A307934.P12327675016830338025
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A307556 (n + 1) : ℚ) / (Int.gcd 2 (A008814 n) : ℚ)

end

end A307934.P12327675016830338025

/-! ## A307934.P956767272933705201

`A307556(n+1)/A000925(A011782(n))`
-/

namespace A307934.P956767272933705201
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A307556 (n + 1) : ℚ) / (A000925 (A011782 n).toNat : ℚ)

end

end A307934.P956767272933705201

/-! ## A307934.P7377695898855095892

`A307556(n+1)/A000925(A131577(n))`
-/

namespace A307934.P7377695898855095892
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A307556 (n + 1) : ℚ) / (A000925 (A131577 n).toNat : ℚ)

end

end A307934.P7377695898855095892

/-!
# A307935: Number of (undirected) Hamiltonian paths in the n-cocktail party graph.

The programs for A307935, the canonical program `A307935.P10286303832049442799` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A307935 has offset 1).

The definition of A307935 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A307935.P10286303832049442799

`A007060(n+1)/2`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A307935

/-- `A007060(n+1)/2` -/
def P10286303832049442799.Spec : Prop :=
  ∀ n, P10286303832049442799.a n = (A307935 (n + 1) : ℚ)

end A307935

/-! ## A307935.P18317269973482005197

`floor(record[A007060(n)/2])`
-/

namespace A307935.P18317269973482005197
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007060 n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)⌋

end

end A307935.P18317269973482005197

namespace A307935

/-- `floor(record[A007060(n)/2])` -/
def P18317269973482005197.Spec : Prop :=
  ∀ n, P18317269973482005197.a n = A307935 (n + 1)

end A307935

/-! ## A307935.P16869307070393496998

`A358328(∑[2+n]+2)`
-/

namespace A307935.P16869307070393496998
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358328 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A307935.P16869307070393496998

namespace A307935

/-- `A358328(∑[2+n]+2)` -/
def P16869307070393496998.Spec : Prop :=
  ∀ n, P16869307070393496998.a n = A307935 (n + 1)

end A307935

/-! ## A307935.P1138248815992787892

`A193639(∑[n+1])/2`
-/

namespace A307935.P1138248815992787892
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193639 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / 2

end

end A307935.P1138248815992787892

namespace A307935

/-- `A193639(∑[n+1])/2` -/
def P1138248815992787892.Spec : Prop :=
  ∀ n, P1138248815992787892.a n = (A307935 (n + 1) : ℚ)

end A307935

/-! ## A307935.P13068965431825167067

`A173841(2*(n+1))/2`
-/

namespace A307935.P13068965431825167067
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A173841 (2 * (n + 1)) : ℚ) / 2

end

end A307935.P13068965431825167067

namespace A307935

/-- `A173841(2*(n+1))/2` -/
def P13068965431825167067.Spec : Prop :=
  ∀ n, P13068965431825167067.a n = (A307935 (n + 1) : ℚ)

end A307935

/-!
# A307936: Numbers of (undirected) Hamiltonian paths in the complete tripartite graph K_{n,n,n}.

The programs for A307936, the canonical program `A307936.P4327043822816111677` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A307936 has offset 1).

The definition of A307936 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A307936.P4327043822816111677

`A234633(n+1)/2`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A307936

/-- `A234633(n+1)/2` -/
def P4327043822816111677.Spec : Prop :=
  ∀ n, P4327043822816111677.a n = (A307936 (n + 1) : ℚ)

end A307936

/-!
# A307939: Number of (undirected) Hamiltonian paths in the n-dipyramidal graph.

The programs for A307939, the canonical program `A307939.P6591608168183022893` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A307939 has offset 3).

The definition of A307939 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A307939.P6591608168183022893

`ogf((36-24x+46x^2-4x^3-6x^4)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A307939

/-- `ogf((36-24x+46x^2-4x^3-6x^4)/(1-4x+6x^2-4x^3+x^4))` -/
def P6591608168183022893.Spec : Prop :=
  ∀ n, P6591608168183022893.a n = A307939 (n + 3)

theorem P6591608168183022893.correct : P6591608168183022893.Spec := by
  intro n
  simp only [A307939, Nat.add_sub_cancel]

end A307939

/-! ## A307939.P17534156971581480400

`(A130773(n+1)+A027689(2*n))*A103517(n+2)`
-/

namespace A307939.P17534156971581480400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A130773 (n + 1) + A027689 (2 * n)) * A103517 (n + 2)

end

end A307939.P17534156971581480400

namespace A307939

/-- `(A130773(n+1)+A027689(2*n))*A103517(n+2)` -/
def P17534156971581480400.Spec : Prop :=
  ∀ n, P17534156971581480400.a n = A307939 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17534156971581480400.correct : P17534156971581480400.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A307939] [A307939.P17534156971581480400.a, A307939.P6591608168183022893.a] [A027689, A027689.P1842390006618827741.a, A103517, A103517.P5904106709824261984.a, A130773, A130773.P10469411356303720889.a]

end A307939

/-! ## A307939.P10407642910083446423

`(A130773(n+1)+A027689(2*n))*A005843(n+3)`
-/

namespace A307939.P10407642910083446423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A130773 (n + 1) + A027689 (2 * n)) * A005843 (n + 3)

end

end A307939.P10407642910083446423

namespace A307939

/-- `(A130773(n+1)+A027689(2*n))*A005843(n+3)` -/
def P10407642910083446423.Spec : Prop :=
  ∀ n, P10407642910083446423.a n = A307939 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10407642910083446423.correct : P10407642910083446423.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A307939] [A307939.P10407642910083446423.a, A307939.P6591608168183022893.a] [A005843, A005843.P3167286115683555970.a, A027689, A027689.P1842390006618827741.a, A130773, A130773.P10469411356303720889.a]

end A307939

/-! ## A307939.P5459710842009595596

`A103517(n+2)*A285766(2*(n+1))`
-/

namespace A307939.P5459710842009595596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103517 (n + 2) * A285766 (2 * (n + 1))

end

end A307939.P5459710842009595596

namespace A307939

/-- `A103517(n+2)*A285766(2*(n+1))` -/
def P5459710842009595596.Spec : Prop :=
  ∀ n, P5459710842009595596.a n = A307939 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5459710842009595596.correct : P5459710842009595596.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A307939] [A307939.P5459710842009595596.a, A307939.P6591608168183022893.a] [A103517, A103517.P5904106709824261984.a, A285766, A285766.P12349092431634229424.a]

end A307939

/-! ## A307939.P13280144530215236213

`(A005408(n)+5)*A285766(2*(n+1))`
-/

namespace A307939.P13280144530215236213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A005408 n + 5) * A285766 (2 * (n + 1))

end

end A307939.P13280144530215236213

namespace A307939

/-- `(A005408(n)+5)*A285766(2*(n+1))` -/
def P13280144530215236213.Spec : Prop :=
  ∀ n, P13280144530215236213.a n = A307939 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13280144530215236213.correct : P13280144530215236213.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A307939] [A307939.P13280144530215236213.a, A307939.P6591608168183022893.a] [A005408, A005408.P17437947328870227736.a, A285766, A285766.P12349092431634229424.a]

end A307939

/-! ## A307939.P16353792520744999265

`(A022856(2*n+3)+A022856(2*(n+3)))*2*(n+3)`
-/

namespace A307939.P16353792520744999265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A022856 (2 * n + 3) + A022856 (2 * (n + 3))) * (2 * (n + 3) : ℤ)

end

end A307939.P16353792520744999265

namespace A307939

/-- `(A022856(2*n+3)+A022856(2*(n+3)))*2*(n+3)` -/
def P16353792520744999265.Spec : Prop :=
  ∀ n, P16353792520744999265.a n = A307939 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16353792520744999265.correct : P16353792520744999265.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A307939] [A307939.P16353792520744999265.a, A307939.P6591608168183022893.a] [A022856, A022856.P16262898334384934073.a]

end A307939

/-!
# A307940: G.f. A(x) satisfies: 1 = Sum_{n>=0} x^n * ((1+x)^n - A(x))^(n+1), where A(0) = 0.

The programs for A307940, there is no canonical definition to state claims against.
-/

/-! ## A307940.P720923274379038330

`A318932(A148482(n))`
-/

namespace A307940.P720923274379038330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318932 (A148482 n).toNat

end

end A307940.P720923274379038330

/-! ## A307940.P13939032482813194127

`A289497(A122130((n+1)²))`
-/

namespace A307940.P13939032482813194127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289497 (A122130 ((n + 1) ^ 2)).toNat

end

end A307940.P13939032482813194127

/-! ## A307940.P12985015318173258834

`A119848(or(n, A286478(Δ[n!])))`
-/

namespace A307940.P12985015318173258834
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119848 (Int.lor (n : ℤ) (A286478 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat)).toNat

end

end A307940.P12985015318173258834

/-!
# A307944: Number of (undirected) paths in the n X n fiveleaper graph.

The programs for A307944, there is no canonical definition to state claims against.
-/

/-! ## A307944.P13379617215808139430

`A257772(5^C(n, 4))`
-/

namespace A307944.P13379617215808139430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257772 (5 ^ Nat.choose n 4)

end

end A307944.P13379617215808139430

/-! ## A307944.P812680294937663442

`A399950(a(n-1))` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=12`
-/

namespace A307944.P812680294937663442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 0, 12] fun n a =>
  A399950 (a (n - 1)).toNat

end

end A307944.P812680294937663442

/-!
# A307945: Exponential convolution of A015128 with themselves.

The programs for A307945, there is no canonical definition to state claims against.
-/

/-! ## A307945.P13147111743671631381

`∑{#}[n, C(n, #)*A015128(#)*A015128(n-#)]`
-/

namespace A307945.P13147111743671631381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A015128 k * A015128 (n - k)

end

end A307945.P13147111743671631381

/-! ## A307945.P6083657968313004699

`4^n-A093391(A001042(n))`
-/

namespace A307945.P6083657968313004699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) - A093391 (A001042 n).toNat

end

end A307945.P6083657968313004699

/-!
# A307946: Coefficient of x^n in 1/(n+1) * (1 - n*x - n*x^2)^(n+1).

The programs for A307946, the canonical program `A307946.P1884919937199288801` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A307946 has offset 0).

The definition of A307946 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A307946.P1884919937199288801

`∑{#}[floor(n/2), (-n)^(n-#)*C(n, #)*C(n-#, #)/(#+1)]`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A307946

/-- `∑{#}[floor(n/2), (-n)^(n-#)*C(n, #)*C(n-#, #)/(#+1)]` -/
def P1884919937199288801.Spec : Prop :=
  ∀ n, P1884919937199288801.a n = (A307946 n : ℚ)

end A307946

/-! ## A307946.P17947858908977477040

`∑{#}[floor(n/2), (-n)^(n-#)*C(n, 2*#)*A000108(#)]`
-/

namespace A307946.P17947858908977477040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (-(n : ℤ) : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n (2 * k) : ℚ) * (A000108 k : ℚ)

end

end A307946.P17947858908977477040

namespace A307946

/-- `∑{#}[floor(n/2), (-n)^(n-#)*C(n, 2*#)*A000108(#)]` -/
def P17947858908977477040.Spec : Prop :=
  ∀ n, P17947858908977477040.a n = (A307946 n : ℚ)

end A307946

/-! ## A307946.P17947377269420145877

`A307968(∑[4*n])`
-/

namespace A307946.P17947377269420145877
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307968 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A307946.P17947377269420145877

namespace A307946

/-- `A307968(∑[4*n])` -/
def P17947377269420145877.Spec : Prop :=
  ∀ n, P17947377269420145877.a n = A307946 n

end A307946

/-!
# A307947: Coefficient of x^n in 1/(n+1) * (1 + x - n*x^2)^(n+1).

The programs for A307947, the canonical program `A307947.P6860846857799873834` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A307947 has offset 0).

The definition of A307947 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A307947.P6860846857799873834

`∑{#}[floor(n/2), (-n)^#*C(n, 2*#)*A000108(#)]`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A307947

/-- `∑{#}[floor(n/2), (-n)^#*C(n, 2*#)*A000108(#)]` -/
def P6860846857799873834.Spec : Prop :=
  ∀ n, P6860846857799873834.a n = A307947 n

theorem P6860846857799873834.correct : P6860846857799873834.Spec := by
  intro n
  simp only [A307947]

end A307947

/-! ## A307947.P5787843472345335002

`∑{#}[floor(n/2), (-n)^#*C(n, #)*C(n-#, #)/(#+1)]`
-/

namespace A307947.P5787843472345335002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((-(n : ℤ)) ^ k * (Nat.choose n k : ℤ) * (Nat.choose ((n : ℤ) - (k : ℤ)).toNat k : ℤ) : ℚ) / (k + 1 : ℚ)

end

end A307947.P5787843472345335002

namespace A307947

/-- `∑{#}[floor(n/2), (-n)^#*C(n, #)*C(n-#, #)/(#+1)]` -/
def P5787843472345335002.Spec : Prop :=
  ∀ n, P5787843472345335002.a n = (A307947 n : ℚ)

end A307947

/-! ## A307947.P16846151540893018181

`A308035(∑[4*n])`
-/

namespace A307947.P16846151540893018181
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308035 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A307947.P16846151540893018181

namespace A307947

/-- `A308035(∑[4*n])` -/
def P16846151540893018181.Spec : Prop :=
  ∀ n, P16846151540893018181.a n = A307947 n

end A307947

/-!
# A307948: Number of (undirected) Hamiltonian paths in the n-folded cube graph.

The programs for A307948, there is no canonical definition to state claims against.
-/

/-! ## A307948.P4493425629266385578

`A137887(n+2)/2`
-/

namespace A307948.P4493425629266385578
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A137887 (n + 2) : ℚ) / 2

end

end A307948.P4493425629266385578

/-!
# A307950: Primes that are the sum of two prime-indexed triangular numbers.

The programs for A307950, there is no canonical definition to state claims against.
-/

/-! ## A307950.P11800423777153460396

`A191868(A063188(n+2))`
-/

namespace A307950.P11800423777153460396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191868 (A063188 (n + 2)).toNat

end

end A307950.P11800423777153460396

/-!
# A307952: G.f. A(x) satisfies: 1 = Sum_{n>=0} x^n * ((1+x)^(2*n) - A(x))^(n+1), where A(0) = 0.

The programs for A307952, there is no canonical definition to state claims against.
-/

/-! ## A307952.P10048516154353696974

`A294097(A145550(2*n+1))+n`
-/

namespace A307952.P10048516154353696974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294097 (A145550 (2 * n + 1)).toNat + (n : ℤ)

end

end A307952.P10048516154353696974

/-!
# A307953: G.f. A(x) satisfies: 1 = Sum_{n>=0} x^n * ((1+x)^(3*n) - A(x))^(n+1), where A(0) = 0.

The programs for A307953, there is no canonical definition to state claims against.
-/

/-! ## A307953.P13141380708446436337

`∑[A295540(A002802(n))+n]`
-/

namespace A307953.P13141380708446436337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295540 (A002802 n).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A307953.P13141380708446436337

/-!
# A307954: G.f. A(x) satisfies: 1 = Sum_{n>=0} x^n * ((1+x)^(4*n) - A(x))^(n+1), where A(0) = 0.

The programs for A307954, there is no canonical definition to state claims against.
-/

/-! ## A307954.P561539294257537494

`or(∑{d}[n+1, #], A337167(n*(n*(n-5)+5)²))`
-/

namespace A307954.P561539294257537494
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) (A337167 ((n : ℤ) * ((n : ℤ) * ((n : ℤ) - 5) + 5) ^ 2).toNat)

end

end A307954.P561539294257537494

/-!
# A307955: G.f. A(x) satisfies: 1 = Sum_{n>=0} x^n * ((1+x)^(5*n) - A(x))^(n+1), where A(0) = 0.

The programs for A307955, there is no canonical definition to state claims against.
-/

/-! ## A307955.P9966260611046430501

`A333382(n+2)+A134376(A334602(n))`
-/

namespace A307955.P9966260611046430501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333382 (n + 2) + A134376 (A334602 n).toNat

end

end A307955.P9966260611046430501

/-!
# A307958: Coreful perfect numbers: numbers k such that csigma(k) = 2*k, where csigma(k) is the sum of the coreful divisors of k (A057723).

The programs for A307958, there is no canonical definition to state claims against.
-/

/-! ## A307958.P8724789719062790041

`eq[A005843(n), A057723(A028310(n))]`
-/

namespace A307958.P8724789719062790041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057723 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A307958.P8724789719062790041

/-! ## A307958.P13370640043101003836

`A116966(eq[A116966(n), A336563(n+1)])`
-/

namespace A307958.P13370640043101003836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116966 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336563 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116966 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A307958.P13370640043101003836

/-!
# A307959: Primitive coreful perfect numbers: powerful numbers k such that csigma(k) = 2*k, where csigma(k) is the sum of the coreful divisors of k (A057723).

The programs for A307959, there is no canonical definition to state claims against.
-/

/-! ## A307959.P3555176087949065458

`A133050(n+1)+A133049(n+1)`
-/

namespace A307959.P3555176087949065458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133050 (n + 1) + A133049 (n + 1)

end

end A307959.P3555176087949065458

/-! ## A307959.P2324597795664080228

`A000396(n+1)*A139257(n+1)`
-/

namespace A307959.P2324597795664080228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000396 (n + 1) * A139257 (n + 1)

end

end A307959.P2324597795664080228

/-! ## A307959.P2343076426115559523

`A000668(n+1)*A139256(n+1)`
-/

namespace A307959.P2343076426115559523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000668 (n + 1) * A139256 (n + 1)

end

end A307959.P2343076426115559523

/-! ## A307959.P7746577611286771809

`A000668(n+1)*A065125(n+2)`
-/

namespace A307959.P7746577611286771809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000668 (n + 1) * A065125 (n + 2)

end

end A307959.P7746577611286771809

/-! ## A307959.P15375743526531543769

`A139256(n+1)*A343733(n+2)`
-/

namespace A307959.P15375743526531543769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139256 (n + 1) * A343733 (n + 2)

end

end A307959.P15375743526531543769

/-!
# A307961: The number of coreful perfect numbers (A307958) below 10^n.

The programs for A307961, there is no canonical definition to state claims against.
-/

/-! ## A307961.P7322213839080026637

`A212643((C(comp[∑[n]]-n, 2)+n)^n)`
-/

namespace A307961.P7322213839080026637
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212643 ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 + n) ^ n)

end

end A307961.P7322213839080026637

/-!
# A307965: a(n) is the least prime p = prime(k) > prime(n) such that A306530(k) = prime(n).

The programs for A307965, there is no canonical definition to state claims against.
-/

/-! ## A307965.P16970790308244349078

`A166980(A371450(n))`
-/

namespace A307965.P16970790308244349078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166980 (A371450 n).toNat

end

end A307965.P16970790308244349078

/-! ## A307965.P17656947708015261536

`p?[A099375(∑[A290911(n)])]`
-/

namespace A307965.P17656947708015261536
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290911 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099375 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A307965.P17656947708015261536

/-!
# A307966: Sum of the largest side lengths of all integer-sided triangles with perimeter n.

The programs for A307966, the canonical program `A307966.P13912672096043718407` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A307966 has offset 1).

The definition of A307966 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A307966.P13912672096043718407

`ogf((x^2+x^3+2x^4+2x^5+4x^6+3x^7+3x^8)/(1+x-2x^3-4x^4-2x^5+x^6+5x^7+5x^8+x^9-2x^10-4x^11-2x^12+x^14+x^15))`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A307966

/-- `ogf((x^2+x^3+2x^4+2x^5+4x^6+3x^7+3x^8)/(1+x-2x^3-4x^4-2x^5+x^6+5x^7+5x^8+x^9-2x^10-4x^11-2x^12+x^14+x^15))` -/
def P13912672096043718407.Spec : Prop :=
  ∀ n, P13912672096043718407.a n = A307966 (n + 1)

theorem P13912672096043718407.correct : P13912672096043718407.Spec := by
  intro n
  simp only [A307966, Nat.add_sub_cancel]

end A307966

/-! ## A307966.P9994317477501300966

`A308159(n+1)+A308108(n+1)`
-/

namespace A307966.P9994317477501300966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308159 (n + 1) + A308108 (n + 1)

end

end A307966.P9994317477501300966

namespace A307966

/-- `A308159(n+1)+A308108(n+1)` -/
def P9994317477501300966.Spec : Prop :=
  ∀ n, P9994317477501300966.a n = A307966 (n + 1)

end A307966

/-! ## A307966.P12804811218273974104

`A308089(n+1)-A336972(n+1)`
-/

namespace A307966.P12804811218273974104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308089 (n + 1) - A336972 (n + 1)

end

end A307966.P12804811218273974104

namespace A307966

/-- `A308089(n+1)-A336972(n+1)` -/
def P12804811218273974104.Spec : Prop :=
  ∀ n, P12804811218273974104.a n = A307966 (n + 1)

end A307966

/-! ## A307966.P3611829161551291311

`A336974(n+1)-(A308160(n+1)+A308109(n+1))`
-/

namespace A307966.P3611829161551291311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336974 (n + 1) - (A308160 (n + 1) + A308109 (n + 1))

end

end A307966.P3611829161551291311

namespace A307966

/-- `A336974(n+1)-(A308160(n+1)+A308109(n+1))` -/
def P3611829161551291311.Spec : Prop :=
  ∀ n, P3611829161551291311.a n = A307966 (n + 1)

end A307966

/-! ## A307966.P8288263458568299076

`A308109(n+1)+A308160(n+1)+A008763(A028242(n))`
-/

namespace A307966.P8288263458568299076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308109 (n + 1) + (A308160 (n + 1) + A008763 (A028242 n).toNat)

end

end A307966.P8288263458568299076

namespace A307966

/-- `A308109(n+1)+A308160(n+1)+A008763(A028242(n))` -/
def P8288263458568299076.Spec : Prop :=
  ∀ n, P8288263458568299076.a n = A307966 (n + 1)

end A307966

/-! ## A307966.P9785230226194985489

`A336973(n+1)+A336974(n+1)-A308089(n+1)`
-/

namespace A307966.P9785230226194985489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336973 (n + 1) + (A336974 (n + 1) - A308089 (n + 1))

end

end A307966.P9785230226194985489

namespace A307966

/-- `A336973(n+1)+A336974(n+1)-A308089(n+1)` -/
def P9785230226194985489.Spec : Prop :=
  ∀ n, P9785230226194985489.a n = A307966 (n + 1)

end A307966

/-! ## A307966.P1359957786671400490

`A336974(n+1)-A308096(n+1)`
-/

namespace A307966.P1359957786671400490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336974 (n + 1) - A308096 (n + 1)

end

end A307966.P1359957786671400490

namespace A307966

/-- `A336974(n+1)-A308096(n+1)` -/
def P1359957786671400490.Spec : Prop :=
  ∀ n, P1359957786671400490.a n = A307966 (n + 1)

end A307966

/-! ## A307966.P17694523529382721371

`A308096(n+1)+A008763(A028242(n))`
-/

namespace A307966.P17694523529382721371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308096 (n + 1) + A008763 (A028242 n).toNat

end

end A307966.P17694523529382721371

namespace A307966

/-- `A308096(n+1)+A008763(A028242(n))` -/
def P17694523529382721371.Spec : Prop :=
  ∀ n, P17694523529382721371.a n = A307966 (n + 1)

end A307966

/-! ## A307966.P15962495710759610689

`A336973(n+1)-A307686(n+1)`
-/

namespace A307966.P15962495710759610689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336973 (n + 1) - A307686 (n + 1)

end

end A307966.P15962495710759610689

namespace A307966

/-- `A336973(n+1)-A307686(n+1)` -/
def P15962495710759610689.Spec : Prop :=
  ∀ n, P15962495710759610689.a n = A307966 (n + 1)

end A307966

/-! ## A307966.P5769679795626788159

`A308089(n+1)-(A308096(n+1)+A307686(n+1))`
-/

namespace A307966.P5769679795626788159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308089 (n + 1) - (A308096 (n + 1) + A307686 (n + 1))

end

end A307966.P5769679795626788159

namespace A307966

/-- `A308089(n+1)-(A308096(n+1)+A307686(n+1))` -/
def P5769679795626788159.Spec : Prop :=
  ∀ n, P5769679795626788159.a n = A307966 (n + 1)

end A307966

/-! ## A307966.P8433446581513123631

`A307686(n+1)+A336974(n+1)-A336972(n+1)`
-/

namespace A307966.P8433446581513123631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307686 (n + 1) + (A336974 (n + 1) - A336972 (n + 1))

end

end A307966.P8433446581513123631

namespace A307966

/-- `A307686(n+1)+A336974(n+1)-A336972(n+1)` -/
def P8433446581513123631.Spec : Prop :=
  ∀ n, P8433446581513123631.a n = A307966 (n + 1)

end A307966

/-!
# A307968: Square array A(n,k), n >= 0, k >= 0, read by antidiagonals, where column k is the expansion of 2/(1 + k*x + sqrt(1 + 2*k*x + k*(k+4)*x^2)).

The programs for A307968, there is no canonical definition to state claims against.
-/

/-! ## A307968.P14853749836204607598

`A292861(n)+A124762(A351790(n))`
-/

namespace A307968.P14853749836204607598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292861 n + A124762 (A351790 n).toNat

end

end A307968.P14853749836204607598

/-! ## A307968.P14041610590647473600

`A030599(A026713(n))*A292861(n)`
-/

namespace A307968.P14041610590647473600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030599 (A026713 n).toNat * A292861 n

end

end A307968.P14041610590647473600

/-! ## A307968.P10105615174719579905

`A292861(n)+A278341(A195644(n+1))`
-/

namespace A307968.P10105615174719579905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292861 n + A278341 (A195644 (n + 1)).toNat

end

end A307968.P10105615174719579905

/-! ## A307968.P7734348910239692329

`A292133(n)^A003418(A094544(n))*A335452(n+1)!`
-/

namespace A307968.P7734348910239692329
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A292133 n : ℚ) ^ (A003418 (A094544 n).toNat : ℤ) * (Nat.factorial (A335452 (n + 1)).toNat : ℚ)

end

end A307968.P7734348910239692329

/-! ## A307968.P13948684468787354066

`A201198(A201198(n))*A292861(n)`
-/

namespace A307968.P13948684468787354066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201198 (A201198 n).toNat * A292861 n

end

end A307968.P13948684468787354066

/-!
# A307969: Coefficient of x^n in 1/(n+1) * (1 - 2*x - 2*x^2)^(n+1).

The programs for A307969, the canonical program `A307969.P8092902570174689563` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A307969 has offset 0).

The definition of A307969 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A307969.P8092902570174689563

`∑{#}[floor(n/2), (-2)^(n-#)*C(n, 2*#)*A000108(#)]`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A307969

/-- `∑{#}[floor(n/2), (-2)^(n-#)*C(n, 2*#)*A000108(#)]` -/
def P8092902570174689563.Spec : Prop :=
  ∀ n, P8092902570174689563.a n = (A307969 n : ℚ)

end A307969

/-! ## A307969.P13856889498557487086

`∑{#}[floor(n/2), (-2)^(n-#)*C(n, #)*C(n-#, #)/(#+1)]`
-/

namespace A307969.P13856889498557487086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (-2 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (Nat.choose ((n : ℤ) - (k : ℤ)).toNat k : ℚ) / (k + 1 : ℚ)

end

end A307969.P13856889498557487086

namespace A307969

/-- `∑{#}[floor(n/2), (-2)^(n-#)*C(n, #)*C(n-#, #)/(#+1)]` -/
def P13856889498557487086.Spec : Prop :=
  ∀ n, P13856889498557487086.a n = (A307969 n : ℚ)

end A307969

/-! ## A307969.P8798418934943744931

`∑{#}[n, (-1)^(n-#)*C(n, #)*A091593(#)]`
-/

namespace A307969.P8798418934943744931
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A091593 k : ℚ)

end

end A307969.P8798418934943744931

namespace A307969

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A091593(#)]` -/
def P8798418934943744931.Spec : Prop :=
  ∀ n, P8798418934943744931.a n = (A307969 n : ℚ)

end A307969

/-! ## A307969.P16794747009448972440

`A307968(∑[n+3])`
-/

namespace A307969.P16794747009448972440
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307968 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A307969.P16794747009448972440

namespace A307969

/-- `A307968(∑[n+3])` -/
def P16794747009448972440.Spec : Prop :=
  ∀ n, P16794747009448972440.a n = A307969 n

end A307969

/-! ## A307969.P10684399408542690332

`A336709(∑[n+2])`
-/

namespace A307969.P10684399408542690332
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336709 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A307969.P10684399408542690332

namespace A307969

/-- `A336709(∑[n+2])` -/
def P10684399408542690332.Spec : Prop :=
  ∀ n, P10684399408542690332.a n = A307969 n

end A307969

/-!
# A307970: G.f. A(x) satisfies: A(x) = 1 + x + x^2 + x^3*A(x)^2.

The programs for A307970, there is no canonical definition to state claims against.
-/

/-! ## A307970.P10271788056821394986

`A000194(floor(sqrt(A273001(n))))`
-/

namespace A307970.P10271788056821394986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (Int.sqrt (A273001 n)).toNat

end

end A307970.P10271788056821394986

/-! ## A307970.P6293554050491675213

`A000196(A354648(n)+A046741(n))`
-/

namespace A307970.P6293554050491675213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A354648 n + A046741 n).toNat

end

end A307970.P6293554050491675213

/-! ## A307970.P7106667555566643933

`A118168(A346075(n+1))`
-/

namespace A307970.P7106667555566643933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118168 (A346075 (n + 1)).toNat

end

end A307970.P7106667555566643933

/-! ## A307970.P16958962676224206274

`A083023(A145267(n))`
-/

namespace A307970.P16958962676224206274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083023 (A145267 n).toNat

end

end A307970.P16958962676224206274

/-! ## A307970.P890398713807394568

`A056556(A205799(n))`
-/

namespace A307970.P890398713807394568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056556 (A205799 n).toNat

end

end A307970.P890398713807394568

/-!
# A307971: G.f. A(x) satisfies: A(x) = 1 + x + x^2 + x^3 + x^4*A(x)^2.

The programs for A307971, there is no canonical definition to state claims against.
-/

/-! ## A307971.P16348718060422017048

`A000196(A036592(n))-A011731(A309301(n))`
-/

namespace A307971.P16348718060422017048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A036592 n).toNat - A011731 (A309301 n).toNat

end

end A307971.P16348718060422017048

/-!
# A307972: G.f. A(x) satisfies: A(x) = 1 + x + x^2 + x^3 + x^4 + x^5*A(x)^2.

The programs for A307972, there is no canonical definition to state claims against.
-/

/-! ## A307972.P13344441129870144051

`A346074(A015070(n)-1+n)`
-/

namespace A307972.P13344441129870144051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346074 (A015070 n - 1 + (n : ℤ)).toNat

end

end A307972.P13344441129870144051

/-!
# A307973: Numbers beginning with a vowel in Hindi.

The programs for A307973, there is no canonical definition to state claims against.
-/

/-! ## A307973.P797397607676724336

`lt[A138150(n+1), A138532(n+2)]`
-/

namespace A307973.P797397607676724336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138150 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138532 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A307973.P797397607676724336

/-! ## A307973.P293981636433290161

`lt[A182936(A144677(n)), A138532(n+2)]`
-/

namespace A307973.P293981636433290161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182936 (A144677 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138532 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A307973.P293981636433290161

/-! ## A307973.P5352033550331651934

`lt[A060510(A319480(n+2)), A138532(n+2)]`
-/

namespace A307973.P5352033550331651934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060510 (A319480 (n + 2)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138532 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A307973.P5352033550331651934

/-! ## A307973.P18207922382147194290

`lt[A333382(A375126(n)), A138532(n+2)]`
-/

namespace A307973.P18207922382147194290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333382 (A375126 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138532 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A307973.P18207922382147194290

/-! ## A307973.P13973127450718613136

`lt[A035195(A297794(n+1)), A138532(n+2)]`
-/

namespace A307973.P13973127450718613136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035195 (A297794 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138532 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A307973.P13973127450718613136

/-!
# A307975: G.f. A(x) satisfies: A(x) = x * exp(Sum_{k>=1} (A(x^k) + sigma(k)*x^k)/k).

The programs for A307975, there is no canonical definition to state claims against.
-/

/-! ## A307975.P8974925236296302856

`A066490(∑[A101850(n)])`
-/

namespace A307975.P8974925236296302856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101850 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066490 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A307975.P8974925236296302856

/-! ## A307975.P8823379948068953251

`A074286(A117758(n)%A071363(n+1))`
-/

namespace A307975.P8823379948068953251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074286 (Int.tmod (A117758 n) (A071363 (n + 1))).toNat

end

end A307975.P8823379948068953251

/-! ## A307975.P13671854530409686599

`Δ[ceil(sqrt(A231672(n!)))]`
-/

namespace A307975.P13671854530409686599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A231672 (Nat.factorial n) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A307975.P13671854530409686599

/-!
# A307976: G.f. A(x) satisfies: A(x) = x * exp(Sum_{k>=1} (A(x^k) + sigma_2(k)*x^k)/k).

The programs for A307976, there is no canonical definition to state claims against.
-/

/-! ## A307976.P14828625552226397281

`Δ[A137588(A084136(n))]`
-/

namespace A307976.P14828625552226397281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137588 (A084136 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A307976.P14828625552226397281

/-! ## A307976.P13168788266128788008

`A123621(A360272(n+1))`
-/

namespace A307976.P13168788266128788008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123621 (A360272 (n + 1)).toNat

end

end A307976.P13168788266128788008

/-!
# A307978: Expansion of e.g.f. exp((sinh(x) - sin(x))/2).

The programs for A307978, there is no canonical definition to state claims against.
-/

/-! ## A307978.P14059394993807477729

`and(A009227(n), A271006(A087051(n)))`
-/

namespace A307978.P14059394993807477729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A009227 n) (A271006 (A087051 n).toNat)

end

end A307978.P14059394993807477729

/-! ## A307978.P13309502758925491925

`A365911(n)/A123398(A183566(n+11))`
-/

namespace A307978.P13309502758925491925
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A365911 n : ℚ) / (A123398 (A183566 (n + 11)).toNat : ℚ)

end

end A307978.P13309502758925491925

/-! ## A307978.P13745097331839941565

`A046521(n+2)*A339659(A324886(n+2))`
-/

namespace A307978.P13745097331839941565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046521 (n + 2) * A339659 (A324886 (n + 2)).toNat

end

end A307978.P13745097331839941565

/-!
# A307979: Expansion of e.g.f. exp((cosh(x) - cos(x))/2) (even powers only).

The programs for A307979, there is no canonical definition to state claims against.
-/

/-! ## A307979.P4516933686786731949

`A004526(ceil(n^n/n!)+n^n)`
-/

namespace A307979.P4516933686786731949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (⌈(n ^ n : ℚ) / (Nat.factorial n : ℚ)⌉ + (n ^ n : ℤ)).toNat

end

end A307979.P4516933686786731949

/-! ## A307979.P13891785582936741527

`A247063(or(1, A400553(n)))`
-/

namespace A307979.P13891785582936741527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247063 (Int.lor 1 (A400553 n)).toNat

end

end A307979.P13891785582936741527

/-!
# A307980: Numbers k whose number of divisors is the square of the number of decimal digits of k.

The programs for A307980, the canonical program `A307980.P14907760515223499407` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A307980 has offset 1).

The definition of A307980 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 792 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A307980.P14907760515223499407

`eq[(2*A055642(n))², A145154(n)]`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A307980

/-- `eq[(2*A055642(n))², A145154(n)]` -/
def P14907760515223499407.Spec : Prop :=
  ∀ n, (P14907760515223499407.a n : ℤ) = A307980 (n + 1)

theorem P14907760515223499407.correct : P14907760515223499407.Spec := by
  intro n
  simp only [A307980, Nat.add_sub_cancel]

end A307980

/-! ## A307980.P3706822662030316557

`eq[A055642(n)², A000005(abs(1-n)+1)]`
-/

namespace A307980.P3706822662030316557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A307980.P3706822662030316557

namespace A307980

/-- `eq[A055642(n)², A000005(abs(1-n)+1)]` -/
def P3706822662030316557.Spec : Prop :=
  ∀ n, (P3706822662030316557.a n : ℤ) = A307980 (n + 1)

end A307980

/-! ## A307980.P16941659905326804872

`eq[A055642(n+1)², A000005(n+1)]+1`
-/

namespace A307980.P16941659905326804872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A307980.P16941659905326804872

namespace A307980

/-- `eq[A055642(n+1)², A000005(n+1)]+1` -/
def P16941659905326804872.Spec : Prop :=
  ∀ n, (P16941659905326804872.a n : ℤ) = A307980 (n + 1)

end A307980

/-! ## A307980.P2229404558064916756

`eq[A055642(n)², A002265(A145154(n))]`
-/

namespace A307980.P2229404558064916756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A145154 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A307980.P2229404558064916756

namespace A307980

/-- `eq[A055642(n)², A002265(A145154(n))]` -/
def P2229404558064916756.Spec : Prop :=
  ∀ n, (P2229404558064916756.a n : ℤ) = A307980 (n + 1)

end A307980

/-! ## A307980.P13786852442794343849

`eq[A032741(n)+1, A004218(n+1)²]`
-/

namespace A307980.P13786852442794343849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004218 (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A307980.P13786852442794343849

namespace A307980

/-- `eq[A032741(n)+1, A004218(n+1)²]` -/
def P13786852442794343849.Spec : Prop :=
  ∀ n, (P13786852442794343849.a n : ℤ) = A307980 (n + 1)

end A307980

/-! ## A307980.P16027088185573051150

`eq[A004218(n+1)², A000005(A028310(n))]`
-/

namespace A307980.P16027088185573051150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004218 (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A307980.P16027088185573051150

namespace A307980

/-- `eq[A004218(n+1)², A000005(A028310(n))]` -/
def P16027088185573051150.Spec : Prop :=
  ∀ n, (P16027088185573051150.a n : ℤ) = A307980 (n + 1)

end A307980

/-! ## A307980.P3809263693134364307

`eq[A055642(n)², A277692(2*n+1)]`
-/

namespace A307980.P3809263693134364307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277692 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A307980.P3809263693134364307

namespace A307980

/-- `eq[A055642(n)², A277692(2*n+1)]` -/
def P3809263693134364307.Spec : Prop :=
  ∀ n, (P3809263693134364307.a n : ℤ) = A307980 (n + 1)

end A307980

/-! ## A307980.P12373485748493915008

`eq[A055642(n)², A183063(A004277(n))]`
-/

namespace A307980.P12373485748493915008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183063 (A004277 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A307980.P12373485748493915008

namespace A307980

/-- `eq[A055642(n)², A183063(A004277(n))]` -/
def P12373485748493915008.Spec : Prop :=
  ∀ n, (P12373485748493915008.a n : ℤ) = A307980 (n + 1)

end A307980

/-! ## A307980.P4045972075254554043

`eq[A277692(2*n+1)/A055642(n+1), A055642(n+1)]`
-/

namespace A307980.P4045972075254554043
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A277692 (2 * n + 1) : ℚ) / (A055642 (n + 1) : ℚ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℚ)) n

end

end A307980.P4045972075254554043

namespace A307980

/-- `eq[A277692(2*n+1)/A055642(n+1), A055642(n+1)]` -/
def P4045972075254554043.Spec : Prop :=
  ∀ n, (P4045972075254554043.a n : ℤ) = A307980 (n + 1)

end A307980

/-!
# A307984: a(n) is the number of Q-bases which can be built from the set {log(1),...,log(n)}.

The programs for A307984, there is no canonical definition to state claims against.
-/

/-! ## A307984.P2137894305389915265

`A370585(A055644(n)+1)`
-/

namespace A307984.P2137894305389915265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370585 (A055644 n + 1).toNat

end

end A307984.P2137894305389915265

/-! ## A307984.P17156332403569191980

`A370585(A055644(n+1))`
-/

namespace A307984.P17156332403569191980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370585 (A055644 (n + 1)).toNat

end

end A307984.P17156332403569191980

/-! ## A307984.P5504513399956414371

`A307998(A002815(n+1))`
-/

namespace A307984.P5504513399956414371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307998 (A002815 (n + 1)).toNat

end

end A307984.P5504513399956414371

/-! ## A307984.P11664615869920014404

`A370585(A043320(n+1))`
-/

namespace A307984.P11664615869920014404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370585 (A043320 (n + 1)).toNat

end

end A307984.P11664615869920014404

/-!
# A307985: Number of integer-sided triangles with perimeter n and sides a, b, and c such that a <= b <= c and b|n.

The programs for A307985, the canonical program `A307985.P15172283354558167699` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A307985 has offset 1).

The definition of A307985 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A307985.P11664642098634093971

`ogf(x^2/(1-x^3-x^6+x^9))`
-/

namespace A307985.P11664642098634093971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1] [1, 0, 0, -1, 0, 0, -1, 0, 0, 1] n

end

end A307985.P11664642098634093971

namespace A307985

/-- `ogf(x^2/(1-x^3-x^6+x^9))` -/
def P11664642098634093971.Spec : Prop :=
  ∀ n, P11664642098634093971.a n = A307985 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11664642098634093971.correct : P11664642098634093971.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A307985, Nat.add_sub_cancel, A307985.P11664642098634093971.a, A307985.P15172283354558167699.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A307985

/-! ## A307985.P15172283354558167699

`a(n-3)+a(n-6)-a(n-9)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=0, a(4)=0, a(5)=1, a(6)=0, a(7)=0, a(8)=2`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A307985

/-- `a(n-3)+a(n-6)-a(n-9)` -/
def P15172283354558167699.Spec : Prop :=
  ∀ n, P15172283354558167699.a n = A307985 (n + 1)

theorem P15172283354558167699.correct : P15172283354558167699.Spec := by
  intro n
  simp only [A307985, Nat.add_sub_cancel]

end A307985

/-! ## A307985.P6860856584594851061

`ceil(Δ[(floor(n/3)/2)²])`
-/

namespace A307985.P6860856584594851061
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((⌊(n : ℚ) / 3⌋ : ℚ) / 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f1 (n + 1) - f1 n⌉

end

end A307985.P6860856584594851061

namespace A307985

/-- `ceil(Δ[(floor(n/3)/2)²])` -/
def P6860856584594851061.Spec : Prop :=
  ∀ n, P6860856584594851061.a n = A307985 (n + 1)

end A307985

/-! ## A307985.P8002482693465628997

`C(n, 2)%3*ceil(n/6)`
-/

namespace A307985.P8002482693465628997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.choose n 2 % 3 : ℕ) : ℤ) * ⌈(n : ℚ) / 6⌉

end

end A307985.P8002482693465628997

namespace A307985

/-- `C(n, 2)%3*ceil(n/6)` -/
def P8002482693465628997.Spec : Prop :=
  ∀ n, P8002482693465628997.a n = A307985 (n + 1)

end A307985

/-! ## A307985.P4542028590647144709

`round(C(n+1, 3)%(n+1)/2)`
-/

namespace A307985.P4542028590647144709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((Nat.choose (n + 1) 3 % (n + 1) : ℕ) : ℚ) / 2)

end

end A307985.P4542028590647144709

namespace A307985

/-- `round(C(n+1, 3)%(n+1)/2)` -/
def P4542028590647144709.Spec : Prop :=
  ∀ n, P4542028590647144709.a n = A307985 (n + 1)

end A307985

/-! ## A307985.P17892913211298484035

`round(gcd(n+1, (n+1)%3)/6)`
-/

namespace A307985.P17892913211298484035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.gcd (n + 1) ((n + 1) % 3) : ℚ) / 6)

end

end A307985.P17892913211298484035

namespace A307985

/-- `round(gcd(n+1, (n+1)%3)/6)` -/
def P17892913211298484035.Spec : Prop :=
  ∀ n, P17892913211298484035.a n = A307985 (n + 1)

end A307985

/-! ## A307985.P2113829961884069359

`round(∑[∑[n+1]]%(n+1)/2)`
-/

namespace A307985.P2113829961884069359
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((((∑ j ∈ Finset.range (n + 1), f1 j) % (n + 1) : ℕ) : ℚ) / 2)

end

end A307985.P2113829961884069359

namespace A307985

/-- `round(∑[∑[n+1]]%(n+1)/2)` -/
def P2113829961884069359.Spec : Prop :=
  ∀ n, P2113829961884069359.a n = A307985 (n + 1)

end A307985

/-! ## A307985.P7663700700863863932

`round(xor(1, n)/6)*Δ[floor(n/3)]`
-/

namespace A307985.P7663700700863863932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.xor 1 n : ℚ) / 6) * (f1 (n + 1) - f1 n)

end

end A307985.P7663700700863863932

namespace A307985

/-- `round(xor(1, n)/6)*Δ[floor(n/3)]` -/
def P7663700700863863932.Spec : Prop :=
  ∀ n, P7663700700863863932.a n = A307985 (n + 1)

end A307985

/-! ## A307985.P17146657153569544220

`round(A175676(n+1)/2)`
-/

namespace A307985.P17146657153569544220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A175676 (n + 1) : ℚ) / 2)

end

end A307985.P17146657153569544220

namespace A307985

/-- `round(A175676(n+1)/2)` -/
def P17146657153569544220.Spec : Prop :=
  ∀ n, P17146657153569544220.a n = A307985 (n + 1)

end A307985

/-! ## A307985.P16419361586036504670

`Δ[floor((A008620(n)/2)²)]`
-/

namespace A307985.P16419361586036504670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((A008620 n : ℚ) / 2) ^ 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A307985.P16419361586036504670

namespace A307985

/-- `Δ[floor((A008620(n)/2)²)]` -/
def P16419361586036504670.Spec : Prop :=
  ∀ n, P16419361586036504670.a n = A307985 (n + 1)

end A307985

/-! ## A307985.P17657799115451071375

`A142150(A267806(n))`
-/

namespace A307985.P17657799115451071375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 (A267806 n).toNat

end

end A307985.P17657799115451071375

namespace A307985

/-- `A142150(A267806(n))` -/
def P17657799115451071375.Spec : Prop :=
  ∀ n, P17657799115451071375.a n = A307985 (n + 1)

end A307985

/-! ## A307985.P9727928377453052080

`A175676(A028242(n)+1)`
-/

namespace A307985.P9727928377453052080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175676 (A028242 n + 1).toNat

end

end A307985.P9727928377453052080

namespace A307985

/-- `A175676(A028242(n)+1)` -/
def P9727928377453052080.Spec : Prop :=
  ∀ n, P9727928377453052080.a n = A307985 (n + 1)

end A307985

/-! ## A307985.P836676481798662032

`A110654(A175676(n+1))`
-/

namespace A307985.P836676481798662032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A175676 (n + 1)).toNat

end

end A307985.P836676481798662032

namespace A307985

/-- `A110654(A175676(n+1))` -/
def P836676481798662032.Spec : Prop :=
  ∀ n, P836676481798662032.a n = A307985 (n + 1)

end A307985

/-! ## A307985.P17308379259087216601

`A022003(n)*A103221(n)`
-/

namespace A307985.P17308379259087216601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022003 n * A103221 n

end

end A307985.P17308379259087216601

namespace A307985

/-- `A022003(n)*A103221(n)` -/
def P17308379259087216601.Spec : Prop :=
  ∀ n, P17308379259087216601.a n = A307985 (n + 1)

end A307985

/-! ## A307985.P17704108921638097512

`A022003(n)*A117910(n)`
-/

namespace A307985.P17704108921638097512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022003 n * A117910 n

end

end A307985.P17704108921638097512

namespace A307985

/-- `A022003(n)*A117910(n)` -/
def P17704108921638097512.Spec : Prop :=
  ∀ n, P17704108921638097512.a n = A307985 (n + 1)

end A307985

/-! ## A307985.P3691677380356833449

`A008615(n)%A003417(n)`
-/

namespace A307985.P3691677380356833449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008615 n) (A003417 n)

end

end A307985.P3691677380356833449

namespace A307985

/-- `A008615(n)%A003417(n)` -/
def P3691677380356833449.Spec : Prop :=
  ∀ n, P3691677380356833449.a n = A307985 (n + 1)

end A307985

/-! ## A307985.P15274419122398043588

`A074378(n)%A003417(n)`
-/

namespace A307985.P15274419122398043588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A074378 n) (A003417 n)

end

end A307985.P15274419122398043588

namespace A307985

/-- `A074378(n)%A003417(n)` -/
def P15274419122398043588.Spec : Prop :=
  ∀ n, P15274419122398043588.a n = A307985 (n + 1)

end A307985

/-! ## A307985.P7813637722125100272

`A139593(n)%A003417(n)`
-/

namespace A307985.P7813637722125100272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A139593 n) (A003417 n)

end

end A307985.P7813637722125100272

namespace A307985

/-- `A139593(n)%A003417(n)` -/
def P7813637722125100272.Spec : Prop :=
  ∀ n, P7813637722125100272.a n = A307985 (n + 1)

end A307985

/-! ## A307985.P15585135134253525512

`A397988(n)%A003417(n)`
-/

namespace A307985.P15585135134253525512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A397988 n) (A003417 n)

end

end A307985.P15585135134253525512

namespace A307985

/-- `A397988(n)%A003417(n)` -/
def P15585135134253525512.Spec : Prop :=
  ∀ n, P15585135134253525512.a n = A307985 (n + 1)

end A307985

/-! ## A307985.P862525635515000229

`Δ[A002620(A002264(n)+1)]`
-/

namespace A307985.P862525635515000229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (A002264 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A307985.P862525635515000229

namespace A307985

/-- `Δ[A002620(A002264(n)+1)]` -/
def P862525635515000229.Spec : Prop :=
  ∀ n, P862525635515000229.a n = A307985 (n + 1)

end A307985

/-!
# A307987: Number of integer-sided triangles with perimeter n and at least one nonsquarefree side.

The programs for A307987, there is no canonical definition to state claims against.
-/

/-! ## A307987.P17235252950069209750

`A005044(n+1)-A308061(n+1)`
-/

namespace A307987.P17235252950069209750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005044 (n + 1) - A308061 (n + 1)

end

end A307987.P17235252950069209750

/-! ## A307987.P6331399178545498752

`Δ[A026810(1+n)]-A308061(n+1)`
-/

namespace A307987.P6331399178545498752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026810 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A308061 (n + 1)

end

end A307987.P6331399178545498752

/-! ## A307987.P7866178728346717035

`A308067(n+1)+A308068(n+1)-A308061(n+1)`
-/

namespace A307987.P7866178728346717035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308067 (n + 1) + (A308068 (n + 1) - A308061 (n + 1))

end

end A307987.P7866178728346717035

/-! ## A307987.P7025591457548341756

`A005044(n+1)-A308116(n+1)/(n+1)`
-/

namespace A307987.P7025591457548341756
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005044 (n + 1) : ℚ) - (A308116 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A307987.P7025591457548341756

/-! ## A307987.P17166142450742317205

`(A308089(n+1)-A308116(n+1))/(n+1)`
-/

namespace A307987.P17166142450742317205
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A308089 (n + 1) - A308116 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A307987.P17166142450742317205

/-! ## A307987.P3831646547837365174

`A005044(n+1)-(A308118(n+1)+A308117(n+1))`
-/

namespace A307987.P3831646547837365174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005044 (n + 1) - (A308118 (n + 1) + A308117 (n + 1))

end

end A307987.P3831646547837365174

/-! ## A307987.P14191681998050117515

`A337086(n+1)+A337087(n+1)-A308061(n+1)`
-/

namespace A307987.P14191681998050117515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337086 (n + 1) + (A337087 (n + 1) - A308061 (n + 1))

end

end A307987.P14191681998050117515

/-!
# A307989: a(n) = n - pi(2*n) + pi(n-1), where pi is the prime counting function.

The programs for A307989, the canonical program `A307989.P9420988974038816448` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A307989 has offset 1).

The definition of A307989 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A035250, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A307989.P9420988974038816448

`n+1-A035250(n+1)`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A307989

/-- `n+1-A035250(n+1)` -/
def P9420988974038816448.Spec : Prop :=
  ∀ n, P9420988974038816448.a n = A307989 (n + 1)

theorem P9420988974038816448.correct : P9420988974038816448.Spec := by
  intro n
  simp only [A307989, Nat.add_sub_cancel]

end A307989

/-! ## A307989.P1215819811434407814

`row(C(A075084(1+n), 2))`
-/

namespace A307989.P1215819811434407814
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose (A075084 (1 + n)).toNat 2)

end

end A307989.P1215819811434407814

namespace A307989

/-- `row(C(A075084(1+n), 2))` -/
def P1215819811434407814.Spec : Prop :=
  ∀ n, (P1215819811434407814.a n : ℤ) = A307989 (n + 1)

end A307989

/-! ## A307989.P12331436086050347651

`1-A035250(1+n)+n`
-/

namespace A307989.P12331436086050347651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A035250 (1 + n) + (n : ℤ)

end

end A307989.P12331436086050347651

namespace A307989

/-- `1-A035250(1+n)+n` -/
def P12331436086050347651.Spec : Prop :=
  ∀ n, P12331436086050347651.a n = A307989 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P12331436086050347651.correct : P12331436086050347651.Spec := by
  intro n
  simp only [A307989, Nat.add_sub_cancel, A307989.P12331436086050347651.a, A307989.P9420988974038816448.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A307989

/-! ## A307989.P5214871815853839014

`ceil(A226983(n+1)+n/2)`
-/

namespace A307989.P5214871815853839014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A226983 (n + 1) : ℚ) + (n : ℚ) / 2⌉

end

end A307989.P5214871815853839014

namespace A307989

/-- `ceil(A226983(n+1)+n/2)` -/
def P5214871815853839014.Spec : Prop :=
  ∀ n, P5214871815853839014.a n = A307989 (n + 1)

end A307989

/-! ## A307989.P14865738224662505843

`(A075084(n+1)-1)%(n+1)`
-/

namespace A307989.P14865738224662505843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A075084 (n + 1) - 1) (n + 1 : ℤ)

end

end A307989.P14865738224662505843

namespace A307989

/-- `(A075084(n+1)-1)%(n+1)` -/
def P14865738224662505843.Spec : Prop :=
  ∀ n, P14865738224662505843.a n = A307989 (n + 1)

end A307989

/-! ## A307989.P18420098234473923430

`A376759(n+1)-C(C(2, ∑{e}[n+1, #]), 2)`
-/

namespace A307989.P18420098234473923430
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376759 (n + 1) - (Nat.choose (Nat.choose 2 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) 2 : ℤ)

end

end A307989.P18420098234473923430

namespace A307989

/-- `A376759(n+1)-C(C(2, ∑{e}[n+1, #]), 2)` -/
def P18420098234473923430.Spec : Prop :=
  ∀ n, P18420098234473923430.a n = A307989 (n + 1)

end A307989

/-! ## A307989.P11910338801372516540

`(abs(A056171(2*n+1)-n)+1)%(n+1)`
-/

namespace A307989.P11910338801372516540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (|A056171 (2 * n + 1) - (n : ℤ)| + 1) (n + 1 : ℤ)

end

end A307989.P11910338801372516540

namespace A307989

/-- `(abs(A056171(2*n+1)-n)+1)%(n+1)` -/
def P11910338801372516540.Spec : Prop :=
  ∀ n, P11910338801372516540.a n = A307989 (n + 1)

end A307989

/-! ## A307989.P2573378976177465253

`A095117(n)-∑[A101264(n)]`
-/

namespace A307989.P2573378976177465253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101264 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095117 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A307989.P2573378976177465253

namespace A307989

/-- `A095117(n)-∑[A101264(n)]` -/
def P2573378976177465253.Spec : Prop :=
  ∀ n, P2573378976177465253.a n = A307989 (n + 1)

end A307989

/-! ## A307989.P14878645380267207624

`A075084(n+1)+A057428(n)`
-/

namespace A307989.P14878645380267207624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075084 (n + 1) + A057428 n

end

end A307989.P14878645380267207624

namespace A307989

/-- `A075084(n+1)+A057428(n)` -/
def P14878645380267207624.Spec : Prop :=
  ∀ n, P14878645380267207624.a n = A307989 (n + 1)

end A307989

/-! ## A307989.P12361157469730674884

`A226983(n+1)+A110654(n)`
-/

namespace A307989.P12361157469730674884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226983 (n + 1) + A110654 n

end

end A307989.P12361157469730674884

namespace A307989

/-- `A226983(n+1)+A110654(n)` -/
def P12361157469730674884.Spec : Prop :=
  ∀ n, P12361157469730674884.a n = A307989 (n + 1)

end A307989

/-! ## A307989.P14662078484595698504

`A230980(n)+A210469(n+1)`
-/

namespace A307989.P14662078484595698504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 n + A210469 (n + 1)

end

end A307989.P14662078484595698504

namespace A307989

/-- `A230980(n)+A210469(n+1)` -/
def P14662078484595698504.Spec : Prop :=
  ∀ n, P14662078484595698504.a n = A307989 (n + 1)

end A307989

/-! ## A307989.P6993820610066344036

`A075084(n+1)-A057427(n)`
-/

namespace A307989.P6993820610066344036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075084 (n + 1) - A057427 n

end

end A307989.P6993820610066344036

namespace A307989

/-- `A075084(n+1)-A057427(n)` -/
def P6993820610066344036.Spec : Prop :=
  ∀ n, P6993820610066344036.a n = A307989 (n + 1)

end A307989

/-! ## A307989.P17019314971996841553

`A307912(n+1)+A066247(n+1)`
-/

namespace A307989.P17019314971996841553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307912 (n + 1) + A066247 (n + 1)

end

end A307989.P17019314971996841553

namespace A307989

/-- `A307912(n+1)+A066247(n+1)` -/
def P17019314971996841553.Spec : Prop :=
  ∀ n, P17019314971996841553.a n = A307989 (n + 1)

end A307989

/-! ## A307989.P3623246644173745393

`A014684(n+1)-A108954(n+1)`
-/

namespace A307989.P3623246644173745393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014684 (n + 1) - A108954 (n + 1)

end

end A307989.P3623246644173745393

namespace A307989

/-- `A014684(n+1)-A108954(n+1)` -/
def P3623246644173745393.Spec : Prop :=
  ∀ n, P3623246644173745393.a n = A307989 (n + 1)

end A307989

/-! ## A307989.P12361847785834959635

`A064427(n+1)-A099802(n+1)`
-/

namespace A307989.P12361847785834959635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064427 (n + 1) - A099802 (n + 1)

end

end A307989.P12361847785834959635

namespace A307989

/-- `A064427(n+1)-A099802(n+1)` -/
def P12361847785834959635.Spec : Prop :=
  ∀ n, P12361847785834959635.a n = A307989 (n + 1)

end A307989

/-! ## A307989.P11007984122561000559

`A226983(n+1)+n-A004526(n)`
-/

namespace A307989.P11007984122561000559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226983 (n + 1) + ((n : ℤ) - A004526 n)

end

end A307989.P11007984122561000559

namespace A307989

/-- `A226983(n+1)+n-A004526(n)` -/
def P11007984122561000559.Spec : Prop :=
  ∀ n, P11007984122561000559.a n = A307989 (n + 1)

end A307989

/-! ## A307989.P14809149450871525624

`A064427(n+1)-A000720(2*(n+1))`
-/

namespace A307989.P14809149450871525624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064427 (n + 1) - A000720 (2 * (n + 1))

end

end A307989.P14809149450871525624

namespace A307989

/-- `A064427(n+1)-A000720(2*(n+1))` -/
def P14809149450871525624.Spec : Prop :=
  ∀ n, P14809149450871525624.a n = A307989 (n + 1)

end A307989

/-! ## A307989.P17720827978616601704

`n+1-A028310(A056171(2*n+1))`
-/

namespace A307989.P17720827978616601704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A028310 (A056171 (2 * n + 1)).toNat

end

end A307989.P17720827978616601704

namespace A307989

/-- `n+1-A028310(A056171(2*n+1))` -/
def P17720827978616601704.Spec : Prop :=
  ∀ n, P17720827978616601704.a n = A307989 (n + 1)

end A307989

/-! ## A307989.P4765282024250200910

`n-(A057428(n)+A056171(2*n+1))`
-/

namespace A307989.P4765282024250200910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (A057428 n + A056171 (2 * n + 1))

end

end A307989.P4765282024250200910

namespace A307989

/-- `n-(A057428(n)+A056171(2*n+1))` -/
def P4765282024250200910.Spec : Prop :=
  ∀ n, P4765282024250200910.a n = A307989 (n + 1)

end A307989

/-! ## A307989.P8043672948746560977

`(n*A035250(n+1))%A000027(n+1)`
-/

namespace A307989.P8043672948746560977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) * A035250 (n + 1)) (A000027 (n + 1))

end

end A307989.P8043672948746560977

namespace A307989

/-- `(n*A035250(n+1))%A000027(n+1)` -/
def P8043672948746560977.Spec : Prop :=
  ∀ n, P8043672948746560977.a n = A307989 (n + 1)

end A307989

/-!
# A307990: Number of partitions of n into 2 distinct nonadjacent prime parts.

The programs for A307990, the canonical program `A307990.P15422792997599984927` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A307990 has offset 1).

The definition of A307990 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A307990.P15422792997599984927

`A117929(n+1)-char[A001043(n+1)-1]`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A307990

/-- `A117929(n+1)-char[A001043(n+1)-1]` -/
def P15422792997599984927.Spec : Prop :=
  ∀ n, P15422792997599984927.a n = A307990 (n + 1)

theorem P15422792997599984927.correct : P15422792997599984927.Spec := by
  intro n
  simp only [A307990, Nat.add_sub_cancel]

end A307990

/-! ## A307990.P17411719996051634129

`A073490(A010066(n)+A001678(n))`
-/

namespace A307990.P17411719996051634129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073490 (A010066 n + A001678 n).toNat

end

end A307990.P17411719996051634129

namespace A307990

/-- `A073490(A010066(n)+A001678(n))` -/
def P17411719996051634129.Spec : Prop :=
  ∀ n, P17411719996051634129.a n = A307990 (n + 1)

end A307990

/-! ## A307990.P7008256544090265412

`A007968(and(A180001(n+1), A303815(n)))`
-/

namespace A307990.P7008256544090265412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007968 (Int.land (A180001 (n + 1)) (A303815 n)).toNat

end

end A307990.P7008256544090265412

namespace A307990

/-- `A007968(and(A180001(n+1), A303815(n)))` -/
def P7008256544090265412.Spec : Prop :=
  ∀ n, P7008256544090265412.a n = A307990 (n + 1)

end A307990

/-! ## A307990.P10417163246119240895

`A124766(A358831(n)%A151880(n))`
-/

namespace A307990.P10417163246119240895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124766 (Int.tmod (A358831 n) (A151880 n)).toNat

end

end A307990.P10417163246119240895

namespace A307990

/-- `A124766(A358831(n)%A151880(n))` -/
def P10417163246119240895.Spec : Prop :=
  ∀ n, P10417163246119240895.a n = A307990 (n + 1)

end A307990

/-! ## A307990.P9905825522087145406

`A124761(A064722(n+1)+A028364(n))`
-/

namespace A307990.P9905825522087145406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124761 (A064722 (n + 1) + A028364 n).toNat

end

end A307990.P9905825522087145406

namespace A307990

/-- `A124761(A064722(n+1)+A028364(n))` -/
def P9905825522087145406.Spec : Prop :=
  ∀ n, P9905825522087145406.a n = A307990 (n + 1)

end A307990

/-!
# A307994: G.f. A(x) satisfies: A(x) = x + x^2 + x^3 + x^4 * (1 + A(x) + A(x^2) + A(x^3) + ...).

The programs for A307994, there is no canonical definition to state claims against.
-/

/-! ## A307994.P14826623505312920402

`A185679(A006206(n+1)^gcd(2, n+1))`
-/

namespace A307994.P14826623505312920402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185679 (A006206 (n + 1) ^ Nat.gcd 2 (n + 1)).toNat

end

end A307994.P14826623505312920402

/-! ## A307994.P16039704712192942144

`A081604(A058278(n)^A000034(n))`
-/

namespace A307994.P16039704712192942144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081604 (SequenceMachineLib.roundAway ((A058278 n : ℚ) ^ (A000034 n : ℤ))).toNat

end

end A307994.P16039704712192942144

/-!
# A307996: Expansion of e.g.f. exp(1 - exp(x)*(1 - 2*x)).

The programs for A307996, there is no canonical definition to state claims against.
-/

/-! ## A307996.P3914466261589855554

`A024417(2*A182969(n))`
-/

namespace A307996.P3914466261589855554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024417 (2 * A182969 n).toNat

end

end A307996.P3914466261589855554

/-! ## A307996.P9349857520796110865

`A066888(6*A111529(n))`
-/

namespace A307996.P9349857520796110865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066888 (6 * A111529 n).toNat

end

end A307996.P9349857520796110865

/-!
# A307997: a(n) is the sum of A023896(k) over the totatives of n.

The programs for A307997, there is no canonical definition to state claims against.
-/

/-! ## A307997.P2950010964047794804

`∑{#}[n, (#+1)*A143620(C(n+1, 2)+#+1)]`
-/

namespace A307997.P2950010964047794804
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 1 : ℤ) * A143620 (Nat.choose (n + 1) 2 + (k + 1))

end

end A307997.P2950010964047794804

/-! ## A307997.P11296666003054993231

`ceil(A333291(1+n)/2)`
-/

namespace A307997.P11296666003054993231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A333291 (1 + n) : ℚ) / 2⌉

end

end A307997.P11296666003054993231

/-! ## A307997.P12151132952764531793

`round(A333291(n+1)/2)`
-/

namespace A307997.P12151132952764531793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A333291 (n + 1) : ℚ) / 2)

end

end A307997.P12151132952764531793

/-! ## A307997.P15226359439055966952

`A014682(A333291(n+1)+1)`
-/

namespace A307997.P15226359439055966952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A333291 (n + 1) + 1).toNat

end

end A307997.P15226359439055966952

/-! ## A307997.P11900753844937519875

`A246425(A333291(n+1))`
-/

namespace A307997.P11900753844937519875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246425 (A333291 (n + 1)).toNat

end

end A307997.P11900753844937519875

/-!
# A307998: Irregular triangle read by rows, n > 0 and k = 0..PrimePi(n): T(n, k) is the number of Q-linearly independent subsets of { log(1), ..., log(n) } with k elements (where PrimePi corresponds to A000720, the prime-counting function).

The programs for A307998, there is no canonical definition to state claims against.
-/

/-! ## A307998.P11828085642708484091

`A047040(lt[A179462(n+5), A249255(n+1)])`
-/

namespace A307998.P11828085642708484091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179462 (n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249255 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047040 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A307998.P11828085642708484091

/-! ## A307998.P12007661401764344898

`A023996(n)+A007895(A184955(n))`
-/

namespace A307998.P12007661401764344898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023996 n + A007895 (A184955 n).toNat

end

end A307998.P12007661401764344898

/-! ## A307998.P11605696825073066043

`A355147(∑[A254609(n)!])`
-/

namespace A307998.P11605696825073066043
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A254609 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355147 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A307998.P11605696825073066043

/-! ## A307998.P13526242510458581334

`A023996(A184955(n)²+n)`
-/

namespace A307998.P13526242510458581334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023996 (A184955 n ^ 2 + (n : ℤ)).toNat

end

end A307998.P13526242510458581334

/-!
# A307999: G.f. A(x) satisfies: 1 = Sum_{n>=0} x^n * (1 - (-1)^n*A(x))^(n+1), where A(0) = 0.

The programs for A307999, there is no canonical definition to state claims against.
-/

/-! ## A307999.P12473835307185406869

`A329358(∑[∏[∏[2-n²%3]-1]])`
-/

namespace A307999.P12473835307185406869
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ((n ^ 2 % 3 : ℕ) : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f3 j - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329358 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A307999.P12473835307185406869

/-! ## A307999.P3200471810012786197

`a(n-2)*A162779(a(n-2))` with `a(0)=1, a(1)=3, a(2)=5`
-/

namespace A307999.P3200471810012786197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 5] fun n a =>
  a (n - 2) * A162779 (a (n - 2)).toNat

end

end A307999.P3200471810012786197

