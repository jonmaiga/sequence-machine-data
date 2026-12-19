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
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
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
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A101300: Second-smallest prime larger than n.

The programs for A101300, the canonical program `A101300.P7599830743545042440` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101300 has offset 0).

The definition of A101300 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A151800, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A101300.P7599830743545042440

`A151800(A151800(n))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A101300

/-- `A151800(A151800(n))` -/
def P7599830743545042440.Spec : Prop :=
  ∀ n, P7599830743545042440.a n = A101300 n

theorem P7599830743545042440.correct : P7599830743545042440.Spec := by
  intro n
  simp only [A101300]

end A101300

/-! ## A101300.P2530860153623183318

`A105161(n)+n`
-/

namespace A101300.P2530860153623183318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105161 n + (n : ℤ)

end

end A101300.P2530860153623183318

namespace A101300

/-- `A105161(n)+n` -/
def P2530860153623183318.Spec : Prop :=
  ∀ n, P2530860153623183318.a n = A101300 n

end A101300

/-! ## A101300.P14546982901754298192

`fp[A078773(n+1)]+1`
-/

namespace A101300.P14546982901754298192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078773 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A101300.P14546982901754298192

namespace A101300

/-- `fp[A078773(n+1)]+1` -/
def P14546982901754298192.Spec : Prop :=
  ∀ n, (P14546982901754298192.a n : ℤ) = A101300 n

end A101300

/-! ## A101300.P3123024316389152590

`A000040(2+∑[∑{p}[n, val(#, n)]])`
-/

namespace A101300.P3123024316389152590
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.valuation p n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (2 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A101300.P3123024316389152590

namespace A101300

/-- `A000040(2+∑[∑{p}[n, val(#, n)]])` -/
def P3123024316389152590.Spec : Prop :=
  ∀ n, P3123024316389152590.a n = A101300 n

end A101300

/-! ## A101300.P11264044942674964955

`A067792(Δ[A117842(n)])`
-/

namespace A101300.P11264044942674964955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117842 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067792 (f1 (n + 1) - f1 n).toNat

end

end A101300.P11264044942674964955

namespace A101300

/-- `A067792(Δ[A117842(n)])` -/
def P11264044942674964955.Spec : Prop :=
  ∀ n, P11264044942674964955.a n = A101300 n

end A101300

/-! ## A101300.P10345330758772957677

`A065091(A230980(n)+1)`
-/

namespace A101300.P10345330758772957677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A230980 n + 1).toNat

end

end A101300.P10345330758772957677

namespace A101300

/-- `A065091(A230980(n)+1)` -/
def P10345330758772957677.Spec : Prop :=
  ∀ n, P10345330758772957677.a n = A101300 n

end A101300

/-! ## A101300.P2573405021441846469

`A006093(A230980(n)+2)+1`
-/

namespace A101300.P2573405021441846469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (A230980 n + 2).toNat + 1

end

end A101300.P2573405021441846469

namespace A101300

/-- `A006093(A230980(n)+2)+1` -/
def P2573405021441846469.Spec : Prop :=
  ∀ n, P2573405021441846469.a n = A101300 n

end A101300

/-! ## A101300.P361078254939124524

`A082500(2*(A230980(n)+2))`
-/

namespace A101300.P361078254939124524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082500 (2 * (A230980 n + 2)).toNat

end

end A101300.P361078254939124524

namespace A101300

/-- `A082500(2*(A230980(n)+2))` -/
def P361078254939124524.Spec : Prop :=
  ∀ n, P361078254939124524.a n = A101300 n

end A101300

/-! ## A101300.P10730489260821592030

`A003961(A151800(n))`
-/

namespace A101300.P10730489260821592030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A151800 n).toNat

end

end A101300.P10730489260821592030

namespace A101300

/-- `A003961(A151800(n))` -/
def P10730489260821592030.Spec : Prop :=
  ∀ n, P10730489260821592030.a n = A101300 n

end A101300

/-! ## A101300.P12944845961435912649

`A066169(A007918(n+1))`
-/

namespace A101300.P12944845961435912649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066169 (A007918 (n + 1)).toNat

end

end A101300.P12944845961435912649

namespace A101300

/-- `A066169(A007918(n+1))` -/
def P12944845961435912649.Spec : Prop :=
  ∀ n, P12944845961435912649.a n = A101300 n

end A101300

/-! ## A101300.P3044865187006630632

`A007918(A007918(n+1)+1)`
-/

namespace A101300.P3044865187006630632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007918 (A007918 (n + 1) + 1).toNat

end

end A101300.P3044865187006630632

namespace A101300

/-- `A007918(A007918(n+1)+1)` -/
def P3044865187006630632.Spec : Prop :=
  ∀ n, P3044865187006630632.a n = A101300 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3044865187006630632.correct : P3044865187006630632.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101300] [A101300.P3044865187006630632.a, A101300.P7599830743545042440.a] [A007918, A007918.P9623913995348804173.f2, A007918.P9623913995348804173.f1, A007918.P9623913995348804173.a, A151800, A151800.P4570031678714564115.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a]

end A101300

/-! ## A101300.P16483987310775635353

`A045966(A136548(n+1))`
-/

namespace A101300.P16483987310775635353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045966 (A136548 (n + 1)).toNat

end

end A101300.P16483987310775635353

namespace A101300

/-- `A045966(A136548(n+1))` -/
def P16483987310775635353.Spec : Prop :=
  ∀ n, P16483987310775635353.a n = A101300 n

end A101300

/-! ## A101300.P14968644251809467763

`A084754(A152948(n+1))`
-/

namespace A101300.P14968644251809467763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084754 (A152948 (n + 1)).toNat

end

end A101300.P14968644251809467763

namespace A101300

/-- `A084754(A152948(n+1))` -/
def P14968644251809467763.Spec : Prop :=
  ∀ n, P14968644251809467763.a n = A101300 n

end A101300

/-!
# A101301: The sum of the first n primes, minus n.

The programs for A101301, the canonical program `A101301.P12618163721935666644` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101301 has offset 1).

The definition of A101301 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A101301.P12618163721935666644

`A007504(n+1)-(n+1)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A101301

/-- `A007504(n+1)-(n+1)` -/
def P12618163721935666644.Spec : Prop :=
  ∀ n, P12618163721935666644.a n = A101301 (n + 1)

theorem P12618163721935666644.correct : P12618163721935666644.Spec := by
  intro n
  simp only [A101301, Nat.add_sub_cancel]

end A101301

/-! ## A101301.P4307616430520070075

`∑[∑[A075526(n)]]`
-/

namespace A101301.P4307616430520070075
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075526 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101301.P4307616430520070075

namespace A101301

/-- `∑[∑[A075526(n)]]` -/
def P4307616430520070075.Spec : Prop :=
  ∀ n, P4307616430520070075.a n = A101301 (n + 1)

end A101301

/-! ## A101301.P10313265332834846828

`∑[A006093(1+n)]`
-/

namespace A101301.P10313265332834846828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101301.P10313265332834846828

namespace A101301

/-- `∑[A006093(1+n)]` -/
def P10313265332834846828.Spec : Prop :=
  ∀ n, P10313265332834846828.a n = A101301 (n + 1)

end A101301

/-! ## A101301.P2064807470482843665

`2*A005521(n)-1`
-/

namespace A101301.P2064807470482843665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A005521 n - 1

end

end A101301.P2064807470482843665

namespace A101301

/-- `2*A005521(n)-1` -/
def P2064807470482843665.Spec : Prop :=
  ∀ n, P2064807470482843665.a n = A101301 (n + 1)

end A101301

/-! ## A101301.P2863229439952696286

`A237589(n+1)-n`
-/

namespace A101301.P2863229439952696286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237589 (n + 1) - (n : ℤ)

end

end A101301.P2863229439952696286

namespace A101301

/-- `A237589(n+1)-n` -/
def P2863229439952696286.Spec : Prop :=
  ∀ n, P2863229439952696286.a n = A101301 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2863229439952696286.correct : P2863229439952696286.Spec := by
  intro n
  simp only [A101301, Nat.add_sub_cancel, A101301.P2863229439952696286.a, A101301.P12618163721935666644.a, A007504, A007504.P14310834286015847203.a, A237589, A237589.P15064465826932885110.a, A014284, A014284.P18183547548072881472.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A101301

/-! ## A101301.P5135497932691727088

`∑[sqrt(A005722(n+1))]`
-/

namespace A101301.P5135497932691727088
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A005722 (n + 1) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101301.P5135497932691727088

namespace A101301

/-- `∑[sqrt(A005722(n+1))]` -/
def P5135497932691727088.Spec : Prop :=
  ∀ n, P5135497932691727088.a n = (A101301 (n + 1) : ℝ)

end A101301

/-! ## A101301.P16229558312583691570

`∑[Δ[A007504(n)]-1]`
-/

namespace A101301.P16229558312583691570
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101301.P16229558312583691570

namespace A101301

/-- `∑[Δ[A007504(n)]-1]` -/
def P16229558312583691570.Spec : Prop :=
  ∀ n, P16229558312583691570.a n = A101301 (n + 1)

end A101301

/-! ## A101301.P1606486677247084081

`∑[p?[A259153(n)]-1]`
-/

namespace A101301.P1606486677247084081
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259153 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101301.P1606486677247084081

namespace A101301

/-- `∑[p?[A259153(n)]-1]` -/
def P1606486677247084081.Spec : Prop :=
  ∀ n, P1606486677247084081.a n = A101301 (n + 1)

end A101301

/-! ## A101301.P10606971538617995704

`∑[A040976(n+1)+1]`
-/

namespace A101301.P10606971538617995704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101301.P10606971538617995704

namespace A101301

/-- `∑[A040976(n+1)+1]` -/
def P10606971538617995704.Spec : Prop :=
  ∀ n, P10606971538617995704.a n = A101301 (n + 1)

end A101301

/-! ## A101301.P10143011636555922137

`∑[A000040(n+1)-1]`
-/

namespace A101301.P10143011636555922137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101301.P10143011636555922137

namespace A101301

/-- `∑[A000040(n+1)-1]` -/
def P10143011636555922137.Spec : Prop :=
  ∀ n, P10143011636555922137.a n = A101301 (n + 1)

end A101301

/-! ## A101301.P17341820249371504663

`∑[A086801(n+1)+2]`
-/

namespace A101301.P17341820249371504663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086801 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101301.P17341820249371504663

namespace A101301

/-- `∑[A086801(n+1)+2]` -/
def P17341820249371504663.Spec : Prop :=
  ∀ n, P17341820249371504663.a n = A101301 (n + 1)

end A101301

/-! ## A101301.P2984901175589416550

`∑[A008864(n+1)-2]`
-/

namespace A101301.P2984901175589416550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101301.P2984901175589416550

namespace A101301

/-- `∑[A008864(n+1)-2]` -/
def P2984901175589416550.Spec : Prop :=
  ∀ n, P2984901175589416550.a n = A101301 (n + 1)

end A101301

/-! ## A101301.P1251343857940322429

`∑[A028815(n+1)-2]`
-/

namespace A101301.P1251343857940322429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028815 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101301.P1251343857940322429

namespace A101301

/-- `∑[A028815(n+1)-2]` -/
def P1251343857940322429.Spec : Prop :=
  ∀ n, P1251343857940322429.a n = A101301 (n + 1)

end A101301

/-! ## A101301.P11205078345467276360

`∑[A039915(n+1)]-2`
-/

namespace A101301.P11205078345467276360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039915 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A101301.P11205078345467276360

namespace A101301

/-- `∑[A039915(n+1)]-2` -/
def P11205078345467276360.Spec : Prop :=
  ∀ n, P11205078345467276360.a n = A101301 (n + 1)

end A101301

/-! ## A101301.P18275010974034206137

`∑[A052147(n+1)-3]`
-/

namespace A101301.P18275010974034206137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052147 (n + 1) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101301.P18275010974034206137

namespace A101301

/-- `∑[A052147(n+1)-3]` -/
def P18275010974034206137.Spec : Prop :=
  ∀ n, P18275010974034206137.a n = A101301 (n + 1)

end A101301

/-! ## A101301.P12157685886943106894

`∑[A037168(n+1)/2]`
-/

namespace A101301.P12157685886943106894
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A037168 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101301.P12157685886943106894

namespace A101301

/-- `∑[A037168(n+1)/2]` -/
def P12157685886943106894.Spec : Prop :=
  ∀ n, P12157685886943106894.a n = (A101301 (n + 1) : ℚ)

end A101301

/-! ## A101301.P14147775988001959660

`∑[A113935(n+1)-4]`
-/

namespace A101301.P14147775988001959660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113935 (n + 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101301.P14147775988001959660

namespace A101301

/-- `∑[A113935(n+1)-4]` -/
def P14147775988001959660.Spec : Prop :=
  ∀ n, P14147775988001959660.a n = A101301 (n + 1)

end A101301

/-! ## A101301.P17503523071058145534

`∑[A175221(n+1)-5]`
-/

namespace A101301.P17503523071058145534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175221 (n + 1) - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101301.P17503523071058145534

namespace A101301

/-- `∑[A175221(n+1)-5]` -/
def P17503523071058145534.Spec : Prop :=
  ∀ n, P17503523071058145534.a n = A101301 (n + 1)

end A101301

/-! ## A101301.P11460047699655204367

`A103976(n+1)+n+1`
-/

namespace A101301.P11460047699655204367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103976 (n + 1) + (n + 1 : ℤ)

end

end A101301.P11460047699655204367

namespace A101301

/-- `A103976(n+1)+n+1` -/
def P11460047699655204367.Spec : Prop :=
  ∀ n, P11460047699655204367.a n = A101301 (n + 1)

end A101301

/-! ## A101301.P13048485473445613376

`-∑[1-A000040(2*n-(n-1))]`
-/

namespace A101301.P13048485473445613376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A000040 ((2 * n : ℤ) - ((n : ℤ) - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A101301.P13048485473445613376

namespace A101301

/-- `-∑[1-A000040(2*n-(n-1))]` -/
def P13048485473445613376.Spec : Prop :=
  ∀ n, P13048485473445613376.a n = A101301 (n + 1)

end A101301

/-!
# A101302: Primes of the form Sum_{k=1..n} phi(prime(k)).

The programs for A101302, there is no canonical definition to state claims against.
-/

/-! ## A101302.P15241086496209860818

`p?[∑[p?[comp[n²]]-1]]`
-/

namespace A101302.P15241086496209860818
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ x) n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (SequenceMachineLib.nth (fun j => (f3 j).Prime) n) : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A101302.P15241086496209860818

/-! ## A101302.P10012576189114530141

`p?[∑[p?[Δ[n²]]]-n]`
-/

namespace A101302.P10012576189114530141
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f4 (n + 1) : ℤ) - (f4 n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A101302.P10012576189114530141

/-! ## A101302.P18410556893739797793

`p?[A101301(n+1)]`
-/

namespace A101302.P18410556893739797793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101301 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A101302.P18410556893739797793

/-! ## A101302.P16283350995877355329

`p?[A007504(n)-n]`
-/

namespace A101302.P16283350995877355329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A101302.P16283350995877355329

/-! ## A101302.P1308511328740498351

`p?[∑[A006093(n+1)]]`
-/

namespace A101302.P1308511328740498351
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A101302.P1308511328740498351

/-! ## A101302.P12704365081769020749

`p?[Δ[A160793(n+1)]]`
-/

namespace A101302.P12704365081769020749
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160793 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A101302.P12704365081769020749

/-! ## A101302.P17209750222785422780

`p?[∑[A028815(n)-2]]`
-/

namespace A101302.P17209750222785422780
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028815 n - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A101302.P17209750222785422780

/-! ## A101302.P10811494235578250880

`p?[∑[A068499(n+3)]]`
-/

namespace A101302.P10811494235578250880
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068499 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A101302.P10811494235578250880

/-! ## A101302.P16465855156216146543

`p?[A071148(n+1)-n]`
-/

namespace A101302.P16465855156216146543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071148 (n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A101302.P16465855156216146543

/-! ## A101302.P6627650997755136769

`p?[A237589(n+1)-n]`
-/

namespace A101302.P6627650997755136769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237589 (n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A101302.P6627650997755136769

/-!
# A101303: a(n) = sigma() [A000203] applied n times to prime(n).

The programs for A101303, there is no canonical definition to state claims against.
-/

/-! ## A101303.P14558489555076568245

`A062402(A370888(n+2)-A194923(n+1))`
-/

namespace A101303.P14558489555076568245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062402 (A370888 (n + 2) - A194923 (n + 1)).toNat

end

end A101303.P14558489555076568245

/-!
# A101304: a(n) = 2^(prime(n) + 1) + 1.

The programs for A101304, the canonical program `A101304.P7787651140492034789` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101304 has offset 1).

The definition of A101304 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A101304.anchor (n : ℕ) : (A101304 (n + 1) : ℚ) = (2 : ℚ) ^ (A000040 (n + 1) + 1 : ℤ) + 1` in `Proof.A101.A101304`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A101304.P7787651140492034789

`2^(A000040(n+1)+1)+1`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A101304

/-- `2^(A000040(n+1)+1)+1` -/
def P7787651140492034789.Spec : Prop :=
  ∀ n, P7787651140492034789.a n = (A101304 (n + 1) : ℚ)

end A101304

/-! ## A101304.P2465390110751511575

`1+2^(1+eq[1, ∑{e}[n, #]])`
-/

namespace A101304.P2465390110751511575
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 2 ^ (1 + SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A101304.P2465390110751511575

namespace A101304

/-- `1+2^(1+eq[1, ∑{e}[n, #]])` -/
def P2465390110751511575.Spec : Prop :=
  ∀ n, (P2465390110751511575.a n : ℤ) = A101304 (n + 1)

end A101304

/-! ## A101304.P17917199744909103218

`2^(record[∑{p}[n+2, #]]+1)+1`
-/

namespace A101304.P17917199744909103218
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1) + 1

end

end A101304.P17917199744909103218

namespace A101304

/-- `2^(record[∑{p}[n+2, #]]+1)+1` -/
def P17917199744909103218.Spec : Prop :=
  ∀ n, (P17917199744909103218.a n : ℤ) = A101304 (n + 1)

end A101304

/-! ## A101304.P17728964847456526914

`2*2^eq[n, ∏{d}[n, -#]]+1`
-/

namespace A101304.P17728964847456526914
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f3 n), (-(d : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * 2 ^ SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A101304.P17728964847456526914

namespace A101304

/-- `2*2^eq[n, ∏{d}[n, -#]]+1` -/
def P17728964847456526914.Spec : Prop :=
  ∀ n, (P17728964847456526914.a n : ℤ) = A101304 (n + 1)

end A101304

/-! ## A101304.P12374148112816233128

`2*2^eq[n+1, ∑{d}[n, #]]+1`
-/

namespace A101304.P12374148112816233128
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), d

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * 2 ^ SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A101304.P12374148112816233128

namespace A101304

/-- `2*2^eq[n+1, ∑{d}[n, #]]+1` -/
def P12374148112816233128.Spec : Prop :=
  ∀ n, (P12374148112816233128.a n : ℤ) = A101304 (n + 1)

end A101304

/-! ## A101304.P16671475620636280762

`2^eq[n, ∏{d}[n, -#]]+2^eq[n, ∏{d}[n, -#]]+1`
-/

namespace A101304.P16671475620636280762
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f3 n), (-(d : ℤ))

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f6 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f5 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f6 n), (-(d : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + (2 ^ SequenceMachineLib.nth (fun j => (f4 j : ℤ) = f5 j) n + 1)

end

end A101304.P16671475620636280762

namespace A101304

/-- `2^eq[n, ∏{d}[n, -#]]+2^eq[n, ∏{d}[n, -#]]+1` -/
def P16671475620636280762.Spec : Prop :=
  ∀ n, (P16671475620636280762.a n : ℤ) = A101304 (n + 1)

end A101304

/-! ## A101304.P12522905731673134291

`A279882(1+n)+2`
-/

namespace A101304.P12522905731673134291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279882 (1 + n) + 2

end

end A101304.P12522905731673134291

namespace A101304

/-- `A279882(1+n)+2` -/
def P12522905731673134291.Spec : Prop :=
  ∀ n, P12522905731673134291.a n = A101304 (n + 1)

end A101304

/-! ## A101304.P3914738507935204922

`A048578(eq[1, ∑{e}[n, #]])`
-/

namespace A101304.P3914738507935204922
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048578 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A101304.P3914738507935204922

namespace A101304

/-- `A048578(eq[1, ∑{e}[n, #]])` -/
def P3914738507935204922.Spec : Prop :=
  ∀ n, P3914738507935204922.a n = A101304 (n + 1)

end A101304

/-! ## A101304.P15292091004551449344

`Δ[2*A076793(n)]+1`
-/

namespace A101304.P15292091004551449344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A076793 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A101304.P15292091004551449344

namespace A101304

/-- `Δ[2*A076793(n)]+1` -/
def P15292091004551449344.Spec : Prop :=
  ∀ n, P15292091004551449344.a n = A101304 (n + 1)

end A101304

/-! ## A101304.P5257859983400025982

`1+2*A034785(n+1)`
-/

namespace A101304.P5257859983400025982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A034785 (n + 1)

end

end A101304.P5257859983400025982

namespace A101304

/-- `1+2*A034785(n+1)` -/
def P5257859983400025982.Spec : Prop :=
  ∀ n, P5257859983400025982.a n = A101304 (n + 1)

end A101304

/-!
# A101305: Begin with 0 and at each successive iteration append the next power of 10.

The programs for A101305, there is no canonical definition to state claims against.
-/

/-! ## A101305.P14942308383410721616

`(1+a(n-1)*10)*10^n` with `a(0)=0`
-/

namespace A101305.P14942308383410721616
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  (1 + a (n - 1) * 10) * 10 ^ n

end

end A101305.P14942308383410721616

/-! ## A101305.P10256125477102640960

`10^n*or(1, 10*a(n-1))` with `a(0)=0`
-/

namespace A101305.P10256125477102640960
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  10 ^ n * Nat.lor 1 (10 * a (n - 1))

end

end A101305.P10256125477102640960

/-! ## A101305.P11403020393343903006

`10^n*A076127(n)`
-/

namespace A101305.P11403020393343903006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 ^ n : ℤ) * A076127 n

end

end A101305.P11403020393343903006

/-!
# A101306: a(n) = Sum_{i=1..n} {last digit of prime(i)}.

The programs for A101306, the canonical program `A101306.P16946006981524181189` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101306 has offset 1).

The definition of A101306 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A101306.P16946006981524181189

`∑[A007652(1+n)]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A101306

/-- `∑[A007652(1+n)]` -/
def P16946006981524181189.Spec : Prop :=
  ∀ n, P16946006981524181189.a n = A101306 (n + 1)

theorem P16946006981524181189.correct : P16946006981524181189.Spec := by
  intro n
  simp only [A101306, Nat.add_sub_cancel]

end A101306

/-! ## A101306.P3139028242930917612

`∑[Δ[A007504(n)]%10]`
-/

namespace A101306.P3139028242930917612
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101306.P3139028242930917612

namespace A101306

/-- `∑[Δ[A007504(n)]%10]` -/
def P3139028242930917612.Spec : Prop :=
  ∀ n, P3139028242930917612.a n = A101306 (n + 1)

end A101306

/-! ## A101306.P3156018102855852422

`∑[5-A277097(1+n)]`
-/

namespace A101306.P3156018102855852422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - A277097 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101306.P3156018102855852422

namespace A101306

/-- `∑[5-A277097(1+n)]` -/
def P3156018102855852422.Spec : Prop :=
  ∀ n, P3156018102855852422.a n = A101306 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3156018102855852422.correct : P3156018102855852422.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101306] [A101306.P3156018102855852422.f1, A101306.P3156018102855852422.a, A101306.P16946006981524181189.f1, A101306.P16946006981524181189.a] [A007652, A007652.P8278837090424156821.a, A277097, A277097.P9767810022556960971.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A010879, A010879.P10561743211919002802.a]

end A101306

/-! ## A101306.P14997903378607589995

`∑[10-A072003(n+1)]`
-/

namespace A101306.P14997903378607589995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 - A072003 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101306.P14997903378607589995

namespace A101306

/-- `∑[10-A072003(n+1)]` -/
def P14997903378607589995.Spec : Prop :=
  ∀ n, P14997903378607589995.a n = A101306 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14997903378607589995.correct : P14997903378607589995.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101306] [A101306.P14997903378607589995.f1, A101306.P14997903378607589995.a, A101306.P16946006981524181189.f1, A101306.P16946006981524181189.a] [A007652, A007652.P8278837090424156821.a, A072003, A072003.P2879452219977842173.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A010879, A010879.P10561743211919002802.a]

end A101306

/-! ## A101306.P8246405024968187303

`∑[A000040(n+1)%10]`
-/

namespace A101306.P8246405024968187303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 1)) 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101306.P8246405024968187303

namespace A101306

/-- `∑[A000040(n+1)%10]` -/
def P8246405024968187303.Spec : Prop :=
  ∀ n, P8246405024968187303.a n = A101306 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8246405024968187303.correct : P8246405024968187303.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101306] [A101306.P8246405024968187303.f1, A101306.P8246405024968187303.a, A101306.P16946006981524181189.f1, A101306.P16946006981524181189.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A007652, A007652.P8278837090424156821.a, A010879, A010879.P10561743211919002802.a]

end A101306

/-! ## A101306.P3453053077442668435

`∑[A045532(n+1)%10]`
-/

namespace A101306.P3453053077442668435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A045532 (n + 1)) 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101306.P3453053077442668435

namespace A101306

/-- `∑[A045532(n+1)%10]` -/
def P3453053077442668435.Spec : Prop :=
  ∀ n, P3453053077442668435.a n = A101306 (n + 1)

end A101306

/-! ## A101306.P5043152213110038705

`∑[A080437(n+1)%10]`
-/

namespace A101306.P5043152213110038705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A080437 (n + 1)) 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101306.P5043152213110038705

namespace A101306

/-- `∑[A080437(n+1)%10]` -/
def P5043152213110038705.Spec : Prop :=
  ∀ n, P5043152213110038705.a n = A101306 (n + 1)

end A101306

/-! ## A101306.P10150466263242992970

`∑[(A006093(n+1)+1)%10]`
-/

namespace A101306.P10150466263242992970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006093 (n + 1) + 1) 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101306.P10150466263242992970

namespace A101306

/-- `∑[(A006093(n+1)+1)%10]` -/
def P10150466263242992970.Spec : Prop :=
  ∀ n, P10150466263242992970.a n = A101306 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10150466263242992970.correct : P10150466263242992970.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101306] [A101306.P10150466263242992970.f1, A101306.P10150466263242992970.a, A101306.P16946006981524181189.f1, A101306.P16946006981524181189.a] [A006093, A006093.P2906174024863549003.a, A007652, A007652.P8278837090424156821.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A010879, A010879.P10561743211919002802.a]

end A101306

/-! ## A101306.P3582045532364838993

`5*(n+1)-A184593(n+1)`
-/

namespace A101306.P3582045532364838993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * (n + 1) : ℤ) - A184593 (n + 1)

end

end A101306.P3582045532364838993

namespace A101306

/-- `5*(n+1)-A184593(n+1)` -/
def P3582045532364838993.Spec : Prop :=
  ∀ n, P3582045532364838993.a n = A101306 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3582045532364838993.correct : P3582045532364838993.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101306] [A101306.P3582045532364838993.a, A101306.P16946006981524181189.f1, A101306.P16946006981524181189.a] [A007652, A007652.P8278837090424156821.a, A184593, A184593.P16974756828968323041.f1, A184593.P16974756828968323041.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A010879, A010879.P10561743211919002802.a, A277097, A277097.P9767810022556960971.a]

end A101306

/-! ## A101306.P17991986912192299199

`∑[A010879(A110923(n+1))]`
-/

namespace A101306.P17991986912192299199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010879 (A110923 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101306.P17991986912192299199

namespace A101306

/-- `∑[A010879(A110923(n+1))]` -/
def P17991986912192299199.Spec : Prop :=
  ∀ n, P17991986912192299199.a n = A101306 (n + 1)

end A101306

/-! ## A101306.P7306182174765120514

`∑[A010879(A137589(n+1))]`
-/

namespace A101306.P7306182174765120514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010879 (A137589 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101306.P7306182174765120514

namespace A101306

/-- `∑[A010879(A137589(n+1))]` -/
def P7306182174765120514.Spec : Prop :=
  ∀ n, P7306182174765120514.a n = A101306 (n + 1)

end A101306

/-! ## A101306.P1431261038270037360

`A122754(n+1)-(A184593(n+1)+A184593(n+1))`
-/

namespace A101306.P1431261038270037360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122754 (n + 1) - (A184593 (n + 1) + A184593 (n + 1))

end

end A101306.P1431261038270037360

namespace A101306

/-- `A122754(n+1)-(A184593(n+1)+A184593(n+1))` -/
def P1431261038270037360.Spec : Prop :=
  ∀ n, P1431261038270037360.a n = A101306 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1431261038270037360.correct : P1431261038270037360.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101306] [A101306.P1431261038270037360.a, A101306.P16946006981524181189.f1, A101306.P16946006981524181189.a] [A007652, A007652.P8278837090424156821.a, A122754, A122754.P1087166714470174862.a, A184593, A184593.P16974756828968323041.f1, A184593.P16974756828968323041.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A010879, A010879.P10561743211919002802.a, A277097, A277097.P9767810022556960971.a]

end A101306

/-! ## A101306.P3563017397995339601

`∑[record[A006530(n+2)]%10]`
-/

namespace A101306.P3563017397995339601
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)) 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101306.P3563017397995339601

namespace A101306

/-- `∑[record[A006530(n+2)]%10]` -/
def P3563017397995339601.Spec : Prop :=
  ∀ n, P3563017397995339601.a n = A101306 (n + 1)

end A101306

/-! ## A101306.P9839165243035673681

`∑[record[A020639(n+2)]%10]`
-/

namespace A101306.P9839165243035673681
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)) 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101306.P9839165243035673681

namespace A101306

/-- `∑[record[A020639(n+2)]%10]` -/
def P9839165243035673681.Spec : Prop :=
  ∀ n, P9839165243035673681.a n = A101306 (n + 1)

end A101306

/-! ## A101306.P10245739628596396025

`∑[A006530(lt[n, A006530(n+2)]+2)%10]`
-/

namespace A101306.P10245739628596396025
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006530 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n + 2)) 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101306.P10245739628596396025

namespace A101306

/-- `∑[A006530(lt[n, A006530(n+2)]+2)%10]` -/
def P10245739628596396025.Spec : Prop :=
  ∀ n, P10245739628596396025.a n = A101306 (n + 1)

end A101306

/-! ## A101306.P651559241656066197

`∑[(lt[A000010(n+1), A020639(n+1)]+1)%10]`
-/

namespace A101306.P651559241656066197
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f2 j < f3 j) n + 1) % 10

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101306.P651559241656066197

namespace A101306

/-- `∑[(lt[A000010(n+1), A020639(n+1)]+1)%10]` -/
def P651559241656066197.Spec : Prop :=
  ∀ n, (P651559241656066197.a n : ℤ) = A101306 (n + 1)

end A101306

/-! ## A101306.P3307781976283497293

`∑[record[A162753(n)]%10]`
-/

namespace A101306.P3307781976283497293
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162753 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)) 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101306.P3307781976283497293

namespace A101306

/-- `∑[record[A162753(n)]%10]` -/
def P3307781976283497293.Spec : Prop :=
  ∀ n, P3307781976283497293.a n = A101306 (n + 1)

end A101306

/-! ## A101306.P15336381188189494820

`∑[A228355(A068670(n))]`
-/

namespace A101306.P15336381188189494820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228355 (A068670 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101306.P15336381188189494820

namespace A101306

/-- `∑[A228355(A068670(n))]` -/
def P15336381188189494820.Spec : Prop :=
  ∀ n, P15336381188189494820.a n = A101306 (n + 1)

end A101306

/-! ## A101306.P1532605831255848541

`∑[A063482(n+1)/A006530(A063482(n+1))]`
-/

namespace A101306.P1532605831255848541
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063482 (n + 1) : ℚ) / (A006530 (A063482 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101306.P1532605831255848541

namespace A101306

/-- `∑[A063482(n+1)/A006530(A063482(n+1))]` -/
def P1532605831255848541.Spec : Prop :=
  ∀ n, P1532605831255848541.a n = (A101306 (n + 1) : ℚ)

end A101306

/-! ## A101306.P5792671471196839317

`∑[record[A051698(n)]%10]`
-/

namespace A101306.P5792671471196839317
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051698 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)) 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101306.P5792671471196839317

namespace A101306

/-- `∑[record[A051698(n)]%10]` -/
def P5792671471196839317.Spec : Prop :=
  ∀ n, P5792671471196839317.a n = A101306 (n + 1)

end A101306

/-!
# A101308: Number of ordered trees with n edges and having no branches of length 2.

The programs for A101308, there is no canonical definition to state claims against.
-/

/-! ## A101308.P15874779622586697063

`A101307(A076921(n+1))`
-/

namespace A101308.P15874779622586697063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101307 (A076921 (n + 1)).toNat

end

end A101308.P15874779622586697063

/-! ## A101308.P7143177098730824961

`A184415(A055226(n))`
-/

namespace A101308.P7143177098730824961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184415 (A055226 n).toNat

end

end A101308.P7143177098730824961

/-! ## A101308.P6181832060277787164

`A321578(A212580(n))`
-/

namespace A101308.P6181832060277787164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321578 (A212580 n).toNat

end

end A101308.P6181832060277787164

/-! ## A101308.P16741686510375346774

`A378379(A191526(n+1))`
-/

namespace A101308.P16741686510375346774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378379 (A191526 (n + 1)).toNat

end

end A101308.P16741686510375346774

/-!
# A101309: Matrix logarithm of A047999 (Pascal's triangle mod 2).

The programs for A101309, the canonical program `A101309.P11105508438679129334` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101309 has offset 0).

The definition of A101309 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A101309.P16248524923027660952

`char[eq[2, A166453(n)]]`
-/

namespace A101309.P16248524923027660952
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166453 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A101309.P16248524923027660952

namespace A101309

/-- `char[eq[2, A166453(n)]]` -/
def P16248524923027660952.Spec : Prop :=
  ∀ n, (P16248524923027660952.a n : ℤ) = A101309 n

end A101309

/-! ## A101309.P15037203933818771266

`and(2, A117852(n))/2`
-/

namespace A101309.P15037203933818771266
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land 2 (A117852 n) : ℚ) / 2

end

end A101309.P15037203933818771266

namespace A101309

/-- `and(2, A117852(n))/2` -/
def P15037203933818771266.Spec : Prop :=
  ∀ n, P15037203933818771266.a n = (A101309 n : ℚ)

end A101309

/-! ## A101309.P11105508438679129334

`A014707(A166453(n))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A101309

/-- `A014707(A166453(n))` -/
def P11105508438679129334.Spec : Prop :=
  ∀ n, P11105508438679129334.a n = A101309 n

theorem P11105508438679129334.correct : P11105508438679129334.Spec := by
  intro n
  simp only [A101309]

end A101309

/-! ## A101309.P5499414054338638086

`A209229(A051933(n))`
-/

namespace A101309.P5499414054338638086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209229 (A051933 n).toNat

end

end A101309.P5499414054338638086

namespace A101309

/-- `A209229(A051933(n))` -/
def P5499414054338638086.Spec : Prop :=
  ∀ n, P5499414054338638086.a n = A101309 n

end A101309

/-! ## A101309.P7673805323824932604

`A020987(A166453(n)+1)`
-/

namespace A101309.P7673805323824932604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020987 (A166453 n + 1).toNat

end

end A101309.P7673805323824932604

namespace A101309

/-- `A020987(A166453(n)+1)` -/
def P7673805323824932604.Spec : Prop :=
  ∀ n, P7673805323824932604.a n = A101309 n

end A101309

/-! ## A101309.P8267205171204175914

`A185706(A166453(n)+1)`
-/

namespace A101309.P8267205171204175914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185706 (A166453 n + 1).toNat

end

end A101309.P8267205171204175914

namespace A101309

/-- `A185706(A166453(n)+1)` -/
def P8267205171204175914.Spec : Prop :=
  ∀ n, P8267205171204175914.a n = A101309 n

end A101309

/-! ## A101309.P16077444388613751142

`A251764(A166453(n)+1)`
-/

namespace A101309.P16077444388613751142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251764 (A166453 n + 1).toNat

end

end A101309.P16077444388613751142

namespace A101309

/-- `A251764(A166453(n)+1)` -/
def P16077444388613751142.Spec : Prop :=
  ∀ n, P16077444388613751142.a n = A101309 n

end A101309

/-! ## A101309.P4328409790067445800

`A048105(A166453(n)+2)`
-/

namespace A101309.P4328409790067445800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048105 (A166453 n + 2).toNat

end

end A101309.P4328409790067445800

namespace A101309

/-- `A048105(A166453(n)+2)` -/
def P4328409790067445800.Spec : Prop :=
  ∀ n, P4328409790067445800.a n = A101309 n

end A101309

/-! ## A101309.P5435159124119877123

`A151666(A166453(n)+2)`
-/

namespace A101309.P5435159124119877123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151666 (A166453 n + 2).toNat

end

end A101309.P5435159124119877123

namespace A101309

/-- `A151666(A166453(n)+2)` -/
def P5435159124119877123.Spec : Prop :=
  ∀ n, P5435159124119877123.a n = A101309 n

end A101309

/-! ## A101309.P15566119291774458575

`A025463(5*A166453(n))`
-/

namespace A101309.P15566119291774458575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025463 (5 * A166453 n).toNat

end

end A101309.P15566119291774458575

namespace A101309

/-- `A025463(5*A166453(n))` -/
def P15566119291774458575.Spec : Prop :=
  ∀ n, P15566119291774458575.a n = A101309 n

end A101309

/-! ## A101309.P15019547340112938361

`A302777(2^A051933(n))`
-/

namespace A101309.P15019547340112938361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302777 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A051933 n : ℤ))).toNat

end

end A101309.P15019547340112938361

namespace A101309

/-- `A302777(2^A051933(n))` -/
def P15019547340112938361.Spec : Prop :=
  ∀ n, P15019547340112938361.a n = A101309 n

end A101309

/-! ## A101309.P4902427583762607019

`A025464(val(A117852(n), 2))`
-/

namespace A101309.P4902427583762607019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025464 (SequenceMachineLib.valuation (A117852 n).toNat 2)

end

end A101309.P4902427583762607019

namespace A101309

/-- `A025464(val(A117852(n), 2))` -/
def P4902427583762607019.Spec : Prop :=
  ∀ n, P4902427583762607019.a n = A101309 n

end A101309

/-! ## A101309.P11332227914761460856

`A033683(val(A117852(n), 2))`
-/

namespace A101309.P11332227914761460856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033683 (SequenceMachineLib.valuation (A117852 n).toNat 2)

end

end A101309.P11332227914761460856

namespace A101309

/-- `A033683(val(A117852(n), 2))` -/
def P11332227914761460856.Spec : Prop :=
  ∀ n, P11332227914761460856.a n = A101309 n

end A101309

/-! ## A101309.P10162561045943517438

`A063524(val(A117852(n), 2))`
-/

namespace A101309.P10162561045943517438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 (SequenceMachineLib.valuation (A117852 n).toNat 2)

end

end A101309.P10162561045943517438

namespace A101309

/-- `A063524(val(A117852(n), 2))` -/
def P10162561045943517438.Spec : Prop :=
  ∀ n, P10162561045943517438.a n = A101309 n

end A101309

/-! ## A101309.P747967665405428469

`A106268(n)%A178474(n)`
-/

namespace A101309.P747967665405428469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A106268 n) (A178474 n)

end

end A101309.P747967665405428469

namespace A101309

/-- `A106268(n)%A178474(n)` -/
def P747967665405428469.Spec : Prop :=
  ∀ n, P747967665405428469.a n = A101309 n

end A101309

/-! ## A101309.P17972123867817871148

`∑{d}[A051933(n), A087003(#)]`
-/

namespace A101309.P17972123867817871148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051933 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A087003 d

end

end A101309.P17972123867817871148

namespace A101309

/-- `∑{d}[A051933(n), A087003(#)]` -/
def P17972123867817871148.Spec : Prop :=
  ∀ n, P17972123867817871148.a n = A101309 n

end A101309

/-! ## A101309.P343650899761814979

`A014317(val(A117852(n), 2)+11)`
-/

namespace A101309.P343650899761814979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014317 (SequenceMachineLib.valuation (A117852 n).toNat 2 + 11)

end

end A101309.P343650899761814979

namespace A101309

/-- `A014317(val(A117852(n), 2)+11)` -/
def P343650899761814979.Spec : Prop :=
  ∀ n, P343650899761814979.a n = A101309 n

end A101309

/-! ## A101309.P3322888254991084242

`A093658(n+1)%A114284(n)`
-/

namespace A101309.P3322888254991084242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A093658 (n + 1)) (A114284 n)

end

end A101309.P3322888254991084242

namespace A101309

/-- `A093658(n+1)%A114284(n)` -/
def P3322888254991084242.Spec : Prop :=
  ∀ n, P3322888254991084242.a n = A101309 n

end A101309

/-!
# A101310: Sum(prime(k)*10^(k),k=1..n).

The programs for A101310, there is no canonical definition to state claims against.
-/

/-! ## A101310.P2574729786976876118

`∑[10^n*A182986(n+1)]`
-/

namespace A101310.P2574729786976876118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 ^ n : ℤ) * A182986 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101310.P2574729786976876118

/-! ## A101310.P2966596582599075852

`∑[10^n*record[A008472(n+1)]]`
-/

namespace A101310.P2966596582599075852
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 ^ n : ℤ) * f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101310.P2966596582599075852

/-! ## A101310.P8512279164567566789

`∑[10^n*comp[A018252(n+1)]]`
-/

namespace A101310.P8512279164567566789
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 ^ n * SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101310.P8512279164567566789

/-! ## A101310.P17205039561008503226

`∑[A324050(n+1)*10^n]-1`
-/

namespace A101310.P17205039561008503226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324050 (n + 1) * (10 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A101310.P17205039561008503226

/-! ## A101310.P9779845590161847332

`∑[A001747(n+1)/2*10^n]-1`
-/

namespace A101310.P9779845590161847332
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001747 (n + 1) : ℚ) / 2 * (10 ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A101310.P9779845590161847332

/-!
# A101311: Decimal numbers n such that after possibly prefixing a leading 0 to n, the resulting number n' can be broken into 2 strings of the same length, n' = xy, such that x^2+y^2 = n.

The programs for A101311, there is no canonical definition to state claims against.
-/

/-! ## A101311.P3999793367934742589

`C(A368416(n+1), ceil(n/98))`
-/

namespace A101311.P3999793367934742589
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A368416 (n + 1)).toNat ⌈(n : ℚ) / 98⌉.toNat

end

end A101311.P3999793367934742589

/-! ## A101311.P12911300329214806076

`gcd(C(2, n+2), A178530(n+4))`
-/

namespace A101311.P12911300329214806076
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Nat.choose 2 (n + 2) : ℤ) (A178530 (n + 4))

end

end A101311.P12911300329214806076

/-! ## A101311.P14729319398936896359

`A178530((n+4)/ceil(2/(n+1)))`
-/

namespace A101311.P14729319398936896359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178530 (SequenceMachineLib.roundAway ((n + 4 : ℚ) / (⌈2 / (n + 1 : ℚ)⌉ : ℚ))).toNat

end

end A101311.P14729319398936896359

/-! ## A101311.P15317264991128606858

`A368416(n+1)^A178489(n)`
-/

namespace A101311.P15317264991128606858
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A368416 (n + 1) : ℚ) ^ (A178489 n : ℤ)

end

end A101311.P15317264991128606858

/-! ## A101311.P1999697914287758352

`A178530(n+4)^A178487(n)`
-/

namespace A101311.P1999697914287758352
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A178530 (n + 4) : ℚ) ^ (A178487 n : ℤ)

end

end A101311.P1999697914287758352

/-!
# A101312: Number of "Friday the 13ths" in year n (starting at 1901).

The programs for A101312, there is no canonical definition to state claims against.
-/

/-! ## A101312.P961199988559118295

`A245555(lcm(2, A005282(3*n+1)))`
-/

namespace A101312.P961199988559118295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245555 (Int.lcm 2 (A005282 (3 * n + 1)))

end

end A101312.P961199988559118295

/-! ## A101312.P3871160946928875618

`A227736(lcm(A043276(n+9), A318926(n+4)))`
-/

namespace A101312.P3871160946928875618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227736 (Int.lcm (A043276 (n + 9)) (A318926 (n + 4)))

end

end A101312.P3871160946928875618

/-! ## A101312.P6927456241695761756

`A399211(eq[3, A109925(3*n+1)]²)+1`
-/

namespace A101312.P6927456241695761756
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109925 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399211 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n ^ 2) + 1

end

end A101312.P6927456241695761756

/-! ## A101312.P6336410593958315666

`A269971(A121262(n)+A057054(n+1))`
-/

namespace A101312.P6336410593958315666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269971 (A121262 n + A057054 (n + 1)).toNat

end

end A101312.P6336410593958315666

/-! ## A101312.P1657959819236174054

`A040286(A040237(3*n+1)+A022390(n))`
-/

namespace A101312.P1657959819236174054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040286 (A040237 (3 * n + 1) + A022390 n).toNat

end

end A101312.P1657959819236174054

/-!
# A101313: Number of painted forests - exactly one of its trees is painted - on labeled vertex set [n].

The programs for A101313, there is no canonical definition to state claims against.
-/

/-! ## A101313.P7783601355957811607

`∑{#}[n, A105599(C(n+1, 2)+#+1)*(#+1)]`
-/

namespace A101313.P7783601355957811607
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A105599 (Nat.choose (n + 1) 2 + (k + 1)) * (k + 1 : ℤ)

end

end A101313.P7783601355957811607

/-!
# A101315: Primes p such that p+2, p^2 - 2p + 2, and p^2 - 2p + 4 are all prime.

The programs for A101315, there is no canonical definition to state claims against.
-/

/-! ## A101315.P5132401106128121726

`A001359(record[(n+1)/A099742(n+1)])`
-/

namespace A101315.P5132401106128121726
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A099742 (n + 1) : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))).toNat

end

end A101315.P5132401106128121726

/-! ## A101315.P8333407345583445939

`record[root(A001359(n+1), A099742(n+1))]`
-/

namespace A101315.P8333407345583445939
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A001359 (n + 1) : ℝ) ^ (1 / (A099742 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101315.P8333407345583445939

/-! ## A101315.P9391700912364977359

`p?[A014574(n+1)-A000010(A099742(n+1))]`
-/

namespace A101315.P9391700912364977359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (n + 1) - A000010 (A099742 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A101315.P9391700912364977359

/-! ## A101315.P6688521727884634735

`p?[A006512(n+1)-A088175(A099742(n+1))]`
-/

namespace A101315.P6688521727884634735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006512 (n + 1) - A088175 (A099742 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A101315.P6688521727884634735

/-! ## A101315.P7256783127278305224

`∩[A180644(n+1), A400684(n+1)]`
-/

namespace A101315.P7256783127278305224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180644 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400684 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A101315.P7256783127278305224

/-!
# A101317: Numbers n with >= 3 digits such that sum of external digits = sum of internal digits.

The programs for A101317, there is no canonical definition to state claims against.
-/

/-! ## A101317.P10094954208031224451

`11*eq[1, A273005(n)-dr(n)]`
-/

namespace A101317.P10094954208031224451
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273005 n - (SequenceMachineLib.digitalRoot (n : ℤ) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A101317.P10094954208031224451

/-! ## A101317.P16795748509473411606

`11*lt[A056142(n-9*floor(n/10)), n]`
-/

namespace A101317.P16795748509473411606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056142 ((n : ℤ) - 9 * ⌊(n : ℚ) / 10⌋).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11 * SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A101317.P16795748509473411606

/-! ## A101317.P5465655277186587744

`A360443(A214527(n+1))`
-/

namespace A101317.P5465655277186587744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360443 (A214527 (n + 1)).toNat

end

end A101317.P5465655277186587744

/-! ## A101317.P17071012252772409967

`∩[A168104(n), A240237(n)]`
-/

namespace A101317.P17071012252772409967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168104 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240237 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A101317.P17071012252772409967

/-! ## A101317.P1736445396753310725

`∩[A008593(n), A348139(n+1)]`
-/

namespace A101317.P1736445396753310725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008593 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348139 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A101317.P1736445396753310725

/-!
# A101318: Numbers n such that Sum_of_Digits modulo n <= 2.

The programs for A101318, there is no canonical definition to state claims against.
-/

/-! ## A101318.P4281800483322675910

`lt[A128936(n), A000217(n+1)]`
-/

namespace A101318.P4281800483322675910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128936 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A101318.P4281800483322675910

/-! ## A101318.P14768783925821793369

`lt[A070565(n)*A118880(n), A108773(n)]`
-/

namespace A101318.P14768783925821793369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070565 n * A118880 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108773 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A101318.P14768783925821793369

/-! ## A101318.P10973354871968257198

`lt[A307629(n), A004218(n+1)+A004216(n+1)]`
-/

namespace A101318.P10973354871968257198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307629 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004218 (n + 1) + A004216 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A101318.P10973354871968257198

/-! ## A101318.P10485121658124252139

`lt[A160942(n+1), A175884(n+1)+A118881(n)]`
-/

namespace A101318.P10485121658124252139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160942 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175884 (n + 1) + A118881 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A101318.P10485121658124252139

/-! ## A101318.P2596242768389249354

`lt[A007953(n)*A066568(n), A079667(2*n+1)]`
-/

namespace A101318.P2596242768389249354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n * A066568 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079667 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A101318.P2596242768389249354

/-!
# A101319: a(1) = 1; a(n) = (largest odd divisor of a(n-1))th smallest positive integer not yet in the sequence.

The programs for A101319, there is no canonical definition to state claims against.
-/

/-! ## A101319.P14037597096668834919

`fo[A100805(n+1)-1]+1`
-/

namespace A101319.P14037597096668834919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100805 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A101319.P14037597096668834919

/-!
# A101320: Numbers k such that 4*k-1, 8*k-1, 16*k-1, 32*k-1, 64*k-1 and 128*k-1 are all primes.

The programs for A101320, there is no canonical definition to state claims against.
-/

/-! ## A101320.P10537807353858091246

`∩[floor(A101994(n+1)/2), A101994(n+1)]`
-/

namespace A101320.P10537807353858091246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A101994 (n + 1) : ℚ) / 2⌋

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101994 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A101320.P10537807353858091246

/-!
# A101321: Table T(n,m) = 1 + n*m*(m+1)/2 read by antidiagonals: centered polygonal numbers.

The programs for A101321, the canonical program `A101321.P14393802291670128662` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101321 has offset 0).

The definition of A101321 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A101321.anchor (n : ℕ) : (A101321 n : ℚ) = 1 + ((SequenceMachineLib.triCol n : ℤ) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) : ℚ) / 2` in `Proof.A101.A101321`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A101321.P14393802291670128662

`1+col(n)*(row(n)-col(n))*(row(n)-col(n)+1)/2`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101321

/-- `1+col(n)*(row(n)-col(n))*(row(n)-col(n)+1)/2` -/
def P14393802291670128662.Spec : Prop :=
  ∀ n, P14393802291670128662.a n = (A101321 n : ℚ)

end A101321

/-! ## A101321.P2666424641705581923

`1+col(n)*C(row(n)-col(n)+1, 2)`
-/

namespace A101321.P2666424641705581923
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + SequenceMachineLib.triCol n * Nat.choose ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1).toNat 2

end

end A101321.P2666424641705581923

namespace A101321

/-- `1+col(n)*C(row(n)-col(n)+1, 2)` -/
def P2666424641705581923.Spec : Prop :=
  ∀ n, (P2666424641705581923.a n : ℤ) = A101321 n

end A101321

/-! ## A101321.P825396827354911956

`(T(n-1,k)+row(n)-(T(n-2,k-1)+col(n)))*col(n)+1` with `a(0)=1`
-/

namespace A101321.P825396827354911956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUp a n + (SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triUp2Left a n + (SequenceMachineLib.triCol n : ℤ))) * (SequenceMachineLib.triCol n : ℤ) + 1

end

end A101321.P825396827354911956

namespace A101321

/-- `(T(n-1,k)+row(n)-(T(n-2,k-1)+col(n)))*col(n)+1` -/
def P825396827354911956.Spec : Prop :=
  ∀ n, P825396827354911956.a n = A101321 n

end A101321

/-! ## A101321.P11584754352981100772

`1+A062707(n)`
-/

namespace A101321.P11584754352981100772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A062707 n

end

end A101321.P11584754352981100772

namespace A101321

/-- `1+A062707(n)` -/
def P11584754352981100772.Spec : Prop :=
  ∀ n, P11584754352981100772.a n = A101321 n

end A101321

/-! ## A101321.P14932357638612662208

`A134394(n+1)-(row(n)-col(n))`
-/

namespace A101321.P14932357638612662208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134394 (n + 1) - ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))

end

end A101321.P14932357638612662208

namespace A101321

/-- `A134394(n+1)-(row(n)-col(n))` -/
def P14932357638612662208.Spec : Prop :=
  ∀ n, P14932357638612662208.a n = A101321 n

end A101321

/-! ## A101321.P12142237743690850198

`C(A004736(n+1), 2)*col(n)+1`
-/

namespace A101321.P12142237743690850198
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A004736 (n + 1)).toNat 2 * SequenceMachineLib.triCol n + 1

end

end A101321.P12142237743690850198

namespace A101321

/-- `C(A004736(n+1), 2)*col(n)+1` -/
def P12142237743690850198.Spec : Prop :=
  ∀ n, (P12142237743690850198.a n : ℤ) = A101321 n

end A101321

/-! ## A101321.P12212753308817979565

`C(A025581(n)+1, 2)*col(n)+1`
-/

namespace A101321.P12212753308817979565
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A025581 n + 1).toNat 2 * SequenceMachineLib.triCol n + 1

end

end A101321.P12212753308817979565

namespace A101321

/-- `C(A025581(n)+1, 2)*col(n)+1` -/
def P12212753308817979565.Spec : Prop :=
  ∀ n, (P12212753308817979565.a n : ℤ) = A101321 n

end A101321

/-! ## A101321.P14506006254608136022

`1+A000217(row(n)-col(n))*col(n)`
-/

namespace A101321.P14506006254608136022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A000217 (SequenceMachineLib.triRow n - SequenceMachineLib.triCol n) * (SequenceMachineLib.triCol n : ℤ)

end

end A101321.P14506006254608136022

namespace A101321

/-- `1+A000217(row(n)-col(n))*col(n)` -/
def P14506006254608136022.Spec : Prop :=
  ∀ n, P14506006254608136022.a n = A101321 n

end A101321

/-! ## A101321.P6346006570174705492

`A134394(n+1)-A025581(n)`
-/

namespace A101321.P6346006570174705492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134394 (n + 1) - A025581 n

end

end A101321.P6346006570174705492

namespace A101321

/-- `A134394(n+1)-A025581(n)` -/
def P6346006570174705492.Spec : Prop :=
  ∀ n, P6346006570174705492.a n = A101321 n

end A101321

/-! ## A101321.P481290531679817601

`A128141(n+1)-A059036(n)`
-/

namespace A101321.P481290531679817601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128141 (n + 1) - A059036 n

end

end A101321.P481290531679817601

namespace A101321

/-- `A128141(n+1)-A059036(n)` -/
def P481290531679817601.Spec : Prop :=
  ∀ n, P481290531679817601.a n = A101321 n

end A101321

/-! ## A101321.P7079829804866662986

`A285192(n)+2-A080853(n)`
-/

namespace A101321.P7079829804866662986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285192 n + (2 - A080853 n)

end

end A101321.P7079829804866662986

namespace A101321

/-- `A285192(n)+2-A080853(n)` -/
def P7079829804866662986.Spec : Prop :=
  ∀ n, P7079829804866662986.a n = A101321 n

end A101321

/-! ## A101321.P10124937444298478180

`n-(A023443(n)-A062707(n))`
-/

namespace A101321.P10124937444298478180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (A023443 n - A062707 n)

end

end A101321.P10124937444298478180

namespace A101321

/-- `n-(A023443(n)-A062707(n))` -/
def P10124937444298478180.Spec : Prop :=
  ∀ n, P10124937444298478180.a n = A101321 n

end A101321

/-! ## A101321.P773179587686585417

`A086272(n+1)-A095832(n+1)`
-/

namespace A101321.P773179587686585417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086272 (n + 1) - A095832 (n + 1)

end

end A101321.P773179587686585417

namespace A101321

/-- `A086272(n+1)-A095832(n+1)` -/
def P773179587686585417.Spec : Prop :=
  ∀ n, P773179587686585417.a n = A101321 n

end A101321

/-! ## A101321.P3079472673544445227

`A128141(n+1)+1-A003991(n+1)`
-/

namespace A101321.P3079472673544445227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128141 (n + 1) + (1 - A003991 (n + 1))

end

end A101321.P3079472673544445227

namespace A101321

/-- `A128141(n+1)+1-A003991(n+1)` -/
def P3079472673544445227.Spec : Prop :=
  ∀ n, P3079472673544445227.a n = A101321 n

end A101321

/-! ## A101321.P14195848220697988584

`A134394(n+1)+1-A004736(n+1)`
-/

namespace A101321.P14195848220697988584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134394 (n + 1) + (1 - A004736 (n + 1))

end

end A101321.P14195848220697988584

namespace A101321

/-- `A134394(n+1)+1-A004736(n+1)` -/
def P14195848220697988584.Spec : Prop :=
  ∀ n, P14195848220697988584.a n = A101321 n

end A101321

/-! ## A101321.P2605854773415110892

`A104633(n+1)+1-A049777(n+1)`
-/

namespace A101321.P2605854773415110892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104633 (n + 1) + (1 - A049777 (n + 1))

end

end A101321.P2605854773415110892

namespace A101321

/-- `A104633(n+1)+1-A049777(n+1)` -/
def P2605854773415110892.Spec : Prop :=
  ∀ n, P2605854773415110892.a n = A101321 n

end A101321

/-! ## A101321.P11772446925366614304

`A213751(n+1)+1-A104634(n+1)`
-/

namespace A101321.P11772446925366614304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213751 (n + 1) + (1 - A104634 (n + 1))

end

end A101321.P11772446925366614304

namespace A101321

/-- `A213751(n+1)+1-A104634(n+1)` -/
def P11772446925366614304.Spec : Prop :=
  ∀ n, P11772446925366614304.a n = A101321 n

end A101321

/-! ## A101321.P13729373230014088109

`A004247(n)*A004736(n+1)/2+1`
-/

namespace A101321.P13729373230014088109
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004247 n * A004736 (n + 1) : ℚ) / 2 + 1

end

end A101321.P13729373230014088109

namespace A101321

/-- `A004247(n)*A004736(n+1)/2+1` -/
def P13729373230014088109.Spec : Prop :=
  ∀ n, P13729373230014088109.a n = (A101321 n : ℚ)

end A101321

/-! ## A101321.P16393694357922975783

`A244911(A061579(n))`
-/

namespace A101321.P16393694357922975783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244911 (A061579 n).toNat

end

end A101321.P16393694357922975783

namespace A101321

/-- `A244911(A061579(n))` -/
def P16393694357922975783.Spec : Prop :=
  ∀ n, P16393694357922975783.a n = A101321 n

end A101321

/-!
# A101322: a(n) = n - (least divisor of n >= the square root of n) + (greatest divisor of n <= the square root of n).

The programs for A101322, there is no canonical definition to state claims against.
-/

/-! ## A101322.P1131071387052436202

`n+1+A033676(n+1)-A033677(n+1)`
-/

namespace A101322.P1131071387052436202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + A033676 (n + 1) - A033677 (n + 1)

end

end A101322.P1131071387052436202

/-! ## A101322.P3444282339322973382

`1-A056737(n+1)+n`
-/

namespace A101322.P3444282339322973382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A056737 (n + 1) + (n : ℤ)

end

end A101322.P3444282339322973382

/-! ## A101322.P12028363574745358632

`1+a(n-1)-A163984(n)` with `a(0)=1`
-/

namespace A101322.P12028363574745358632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 + (a (n - 1) - A163984 n)

end

end A101322.P12028363574745358632

/-! ## A101322.P9210291715308615377

`1-(A056737(n-log2(1/2))-n)`
-/

namespace A101322.P9210291715308615377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (A056737 (SequenceMachineLib.roundAway ((n : ℝ) - Real.logb 2 ((1 : ℚ) / 2 : ℝ))).toNat - (n : ℤ))

end

end A101322.P9210291715308615377

/-! ## A101322.P15590341900346169223

`1-n%(A033677(n+1)+1)+n`
-/

namespace A101322.P15590341900346169223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.tmod (n : ℤ) (A033677 (n + 1) + 1) + (n : ℤ)

end

end A101322.P15590341900346169223

/-! ## A101322.P9071521145477595706

`1-Δ[A161416(round(sqrt(n²+1)))]+n`
-/

namespace A101322.P9071521145477595706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161416 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f1 (n + 1) - f1 n) + (n : ℤ)

end

end A101322.P9071521145477595706

/-! ## A101322.P2555388820678908860

`Δ[n²]-n-A056737(Δ[n²]-n)`
-/

namespace A101322.P2555388820678908860
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ) - A056737 ((f2 (n + 1) : ℤ) - (f2 n : ℤ) - (n : ℤ)).toNat

end

end A101322.P2555388820678908860

/-! ## A101322.P12097694086643536326

`1-sqrt(A323728(n+1)-2*(n+1))+n`
-/

namespace A101322.P12097694086643536326
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  1 - Real.sqrt (A323728 (n + 1) - (2 * (n + 1) : ℤ) : ℝ) + (n : ℝ)

end

end A101322.P12097694086643536326

/-! ## A101322.P14689623824299431953

`A024000(A056737(n+1))+n`
-/

namespace A101322.P14689623824299431953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024000 (A056737 (n + 1)).toNat + (n : ℤ)

end

end A101322.P14689623824299431953

/-! ## A101322.P13549005943872971606

`A398341(n+1)+A033676(n+1)`
-/

namespace A101322.P13549005943872971606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398341 (n + 1) + A033676 (n + 1)

end

end A101322.P13549005943872971606

/-! ## A101322.P3626500681248536809

`abs(A056737(n+1)+A001478(n+1))`
-/

namespace A101322.P3626500681248536809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A056737 (n + 1) + A001478 (n + 1)|

end

end A101322.P3626500681248536809

/-!
# A101323: Numbers n such that 2^n*(n+1)!-1 is prime.

The programs for A101323, there is no canonical definition to state claims against.
-/

/-! ## A101323.P18386669981213049944

`A336815(n)+A306548(A331330(n))`
-/

namespace A101323.P18386669981213049944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336815 n + A306548 (A331330 n).toNat

end

end A101323.P18386669981213049944

/-! ## A101323.P14188375012212101144

`A325323(n+1)+A010051(A168243(n))`
-/

namespace A101323.P14188375012212101144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325323 (n + 1) + A010051 (A168243 n).toNat

end

end A101323.P14188375012212101144

/-! ## A101323.P8630444158147277121

`A002024(∑[A130493(n+1)+A029575(n)])`
-/

namespace A101323.P8630444158147277121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130493 (n + 1) + A029575 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A101323.P8630444158147277121

/-!
# A101324: Primes p such that p+1=C(q)=q-th composite and q is prime.

The programs for A101324, the canonical program `A101324.P581730034148578791` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101324 has offset 1).

The definition of A101324 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A101324.P716297357766122785

`A227420(2+n)`
-/

namespace A101324.P716297357766122785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227420 (2 + n)

end

end A101324.P716297357766122785

namespace A101324

/-- `A227420(2+n)` -/
def P716297357766122785.Spec : Prop :=
  ∀ n, P716297357766122785.a n = A101324 (n + 1)

end A101324

/-! ## A101324.P581730034148578791

`p?[A078782(n+2)+1]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A101324

/-- `p?[A078782(n+2)+1]` -/
def P581730034148578791.Spec : Prop :=
  ∀ n, P581730034148578791.a n = A101324 (n + 1)

theorem P581730034148578791.correct : P581730034148578791.Spec := by
  intro n
  simp only [A101324, Nat.add_sub_cancel]

end A101324

/-! ## A101324.P2846622370436860788

`A064270(n+2)+A064269(n+2)`
-/

namespace A101324.P2846622370436860788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064270 (n + 2) + A064269 (n + 2)

end

end A101324.P2846622370436860788

namespace A101324

/-- `A064270(n+2)+A064269(n+2)` -/
def P2846622370436860788.Spec : Prop :=
  ∀ n, P2846622370436860788.a n = A101324 (n + 1)

end A101324

/-! ## A101324.P16670967169654088979

`A000040(A064269(2+n))`
-/

namespace A101324.P16670967169654088979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A064269 (2 + n)).toNat

end

end A101324.P16670967169654088979

namespace A101324

/-- `A000040(A064269(2+n))` -/
def P16670967169654088979.Spec : Prop :=
  ∀ n, P16670967169654088979.a n = A101324 (n + 1)

end A101324

/-! ## A101324.P3079123839351582027

`A008578(A064269(n+2)+1)`
-/

namespace A101324.P3079123839351582027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A064269 (n + 2) + 1).toNat

end

end A101324.P3079123839351582027

namespace A101324

/-- `A008578(A064269(n+2)+1)` -/
def P3079123839351582027.Spec : Prop :=
  ∀ n, P3079123839351582027.a n = A101324 (n + 1)

end A101324

/-! ## A101324.P6029093271814827022

`A002808(A064270(n+2))-1`
-/

namespace A101324.P6029093271814827022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (A064270 (n + 2)).toNat - 1

end

end A101324.P6029093271814827022

namespace A101324

/-- `A002808(A064270(n+2))-1` -/
def P6029093271814827022.Spec : Prop :=
  ∀ n, P6029093271814827022.a n = A101324 (n + 1)

end A101324

/-! ## A101324.P2954456059386881518

`p?[A018252(A004139(n+1))+1]`
-/

namespace A101324.P2954456059386881518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (A004139 (n + 1)).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A101324.P2954456059386881518

namespace A101324

/-- `p?[A018252(A004139(n+1))+1]` -/
def P2954456059386881518.Spec : Prop :=
  ∀ n, P2954456059386881518.a n = A101324 (n + 1)

end A101324

/-! ## A101324.P5077215245776033757

`p?[A018252(A065091(n+1))+1]`
-/

namespace A101324.P5077215245776033757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (A065091 (n + 1)).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A101324.P5077215245776033757

namespace A101324

/-- `p?[A018252(A065091(n+1))+1]` -/
def P5077215245776033757.Spec : Prop :=
  ∀ n, P5077215245776033757.a n = A101324 (n + 1)

end A101324

/-! ## A101324.P17957894243872916199

`p?[A002808(2*n+1)-A010051(2*n+1)]`
-/

namespace A101324.P17957894243872916199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (2 * n + 1) - A010051 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A101324.P17957894243872916199

namespace A101324

/-- `p?[A002808(2*n+1)-A010051(2*n+1)]` -/
def P17957894243872916199.Spec : Prop :=
  ∀ n, P17957894243872916199.a n = A101324 (n + 1)

end A101324

/-! ## A101324.P4827644637278449

`p?[A072022(p?[2*n+1])]`
-/

namespace A101324.P4827644637278449
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072022 (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A101324.P4827644637278449

namespace A101324

/-- `p?[A072022(p?[2*n+1])]` -/
def P4827644637278449.Spec : Prop :=
  ∀ n, P4827644637278449.a n = A101324 (n + 1)

end A101324

/-! ## A101324.P9045152436182505017

`p?[A072668(p?[2*n+1])]`
-/

namespace A101324.P9045152436182505017
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072668 (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A101324.P9045152436182505017

namespace A101324

/-- `p?[A072668(p?[2*n+1])]` -/
def P9045152436182505017.Spec : Prop :=
  ∀ n, P9045152436182505017.a n = A101324 (n + 1)

end A101324

/-! ## A101324.P14415965434447042388

`p?[A352447(p?[2*n+1])]`
-/

namespace A101324.P14415965434447042388
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352447 (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A101324.P14415965434447042388

namespace A101324

/-- `p?[A352447(p?[2*n+1])]` -/
def P14415965434447042388.Spec : Prop :=
  ∀ n, P14415965434447042388.a n = A101324 (n + 1)

end A101324

/-! ## A101324.P11680429937458160196

`p?[A361708(p?[2*n+1])]`
-/

namespace A101324.P11680429937458160196
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361708 (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A101324.P11680429937458160196

namespace A101324

/-- `p?[A361708(p?[2*n+1])]` -/
def P11680429937458160196.Spec : Prop :=
  ∀ n, P11680429937458160196.a n = A101324 (n + 1)

end A101324

/-! ## A101324.P6424081474973806830

`A072022(A064270(n+2))`
-/

namespace A101324.P6424081474973806830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072022 (A064270 (n + 2)).toNat

end

end A101324.P6424081474973806830

namespace A101324

/-- `A072022(A064270(n+2))` -/
def P6424081474973806830.Spec : Prop :=
  ∀ n, P6424081474973806830.a n = A101324 (n + 1)

end A101324

/-! ## A101324.P18362900187955080228

`p?[A072022(A000040(n+2))]`
-/

namespace A101324.P18362900187955080228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072022 (A000040 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A101324.P18362900187955080228

namespace A101324

/-- `p?[A072022(A000040(n+2))]` -/
def P18362900187955080228.Spec : Prop :=
  ∀ n, P18362900187955080228.a n = A101324 (n + 1)

end A101324

/-! ## A101324.P17771463113462327899

`p?[A060462(2*(n+1))+A005171(2*n+1)]`
-/

namespace A101324.P17771463113462327899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060462 (2 * (n + 1)) + A005171 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A101324.P17771463113462327899

namespace A101324

/-- `p?[A060462(2*(n+1))+A005171(2*n+1)]` -/
def P17771463113462327899.Spec : Prop :=
  ∀ n, P17771463113462327899.a n = A101324 (n + 1)

end A101324

/-!
# A101328: Recurring numbers in the count of consecutive composite numbers between balanced primes and their lower or upper prime neighbors.

The programs for A101328, the canonical program `A101328.P2073670304859432399` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101328 has offset 2).

The definition of A101328 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A101328.P2073670304859432399

`abs(1-6*n)`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101328

/-- `abs(1-6*n)` -/
def P2073670304859432399.Spec : Prop :=
  ∀ n, P2073670304859432399.a n = A101328 (n + 2)

theorem P2073670304859432399.correct : P2073670304859432399.Spec := by
  intro n
  simp only [A101328, Nat.add_sub_cancel]

end A101328

/-!
# A101330: Array read by antidiagonals: T(n, k) = Knuth's Fibonacci (or circle) product of n and k ("n o k"), n >= 1, k >= 1.

The programs for A101330, there is no canonical definition to state claims against.
-/

/-! ## A101330.P4729105410652414002

`A135090(eq[0, A103451(n)])`
-/

namespace A101330.P4729105410652414002
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103451 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135090 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A101330.P4729105410652414002

/-! ## A101330.P13584921127681908601

`filter[A135090(n), A095792(#)]`
-/

namespace A101330.P13584921127681908601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135090 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A095792 (f1 j).toNat = 1) n)

end

end A101330.P13584921127681908601

/-!
# A101332: a(n) = Knuth's Fibonacci (or circle) square "n o n".

The programs for A101332, the canonical program `A101332.P10972045064524485485` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101332 has offset 1).

The definition of A101332 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A101332.P10972045064524485485

`(1+n)*∑[A050141(1+n)]`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A101332

/-- `(1+n)*∑[A050141(1+n)]` -/
def P10972045064524485485.Spec : Prop :=
  ∀ n, P10972045064524485485.a n = A101332 (n + 1)

theorem P10972045064524485485.correct : P10972045064524485485.Spec := by
  intro n
  simp only [A101332, Nat.add_sub_cancel]

end A101332

/-! ## A101332.P125365047016635257

`(A050140(2+n)-1)*(n+1)`
-/

namespace A101332.P125365047016635257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A050140 (2 + n) - 1) * (n + 1 : ℤ)

end

end A101332.P125365047016635257

namespace A101332

/-- `(A050140(2+n)-1)*(n+1)` -/
def P125365047016635257.Spec : Prop :=
  ∀ n, P125365047016635257.a n = A101332 (n + 1)

end A101332

/-! ## A101332.P12826129270318942980

`(n+1)*(A284625(n+2)-3)`
-/

namespace A101332.P12826129270318942980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A284625 (n + 2) - 3)

end

end A101332.P12826129270318942980

namespace A101332

/-- `(n+1)*(A284625(n+2)-3)` -/
def P12826129270318942980.Spec : Prop :=
  ∀ n, P12826129270318942980.a n = A101332 (n + 1)

end A101332

/-! ## A101332.P8318866651571080450

`(n+1)*∑[2*A005614(n)+1]`
-/

namespace A101332.P8318866651571080450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A005614 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A101332.P8318866651571080450

namespace A101332

/-- `(n+1)*∑[2*A005614(n)+1]` -/
def P8318866651571080450.Spec : Prop :=
  ∀ n, P8318866651571080450.a n = A101332 (n + 1)

end A101332

/-! ## A101332.P6220292114526093167

`∑[ceil(a(A066628(n)))]*(n+1)` with `a(0)=3, a(1)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A101332.P6220292114526093167
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 1] fun n f1 =>
  f1 (A066628 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (n + 1)

end

end A101332.P6220292114526093167

namespace A101332

/-- `∑[ceil(a(A066628(n)))]*(n+1)` -/
def P6220292114526093167.Spec : Prop :=
  ∀ n, (P6220292114526093167.a n : ℤ) = A101332 (n + 1)

end A101332

/-! ## A101332.P11386683339253784480

`(n+1)*(A075317(n+2)-(n+2))`
-/

namespace A101332.P11386683339253784480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A075317 (n + 2) - (n + 2 : ℤ))

end

end A101332.P11386683339253784480

namespace A101332

/-- `(n+1)*(A075317(n+2)-(n+2))` -/
def P11386683339253784480.Spec : Prop :=
  ∀ n, P11386683339253784480.a n = A101332 (n + 1)

end A101332

/-! ## A101332.P10217524359122464612

`(n+1)*(A283233(n+2)-(n+3))`
-/

namespace A101332.P10217524359122464612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A283233 (n + 2) - (n + 3 : ℤ))

end

end A101332.P10217524359122464612

namespace A101332

/-- `(n+1)*(A283233(n+2)-(n+3))` -/
def P10217524359122464612.Spec : Prop :=
  ∀ n, P10217524359122464612.a n = A101332 (n + 1)

end A101332

/-! ## A101332.P8446538590973445047

`(2*A005206(n+1)+n+1)*(n+1)`
-/

namespace A101332.P8446538590973445047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * A005206 (n + 1) + (n + 1 : ℤ)) * (n + 1 : ℤ)

end

end A101332.P8446538590973445047

namespace A101332

/-- `(2*A005206(n+1)+n+1)*(n+1)` -/
def P8446538590973445047.Spec : Prop :=
  ∀ n, P8446538590973445047.a n = A101332 (n + 1)

end A101332

/-! ## A101332.P17195011592863732597

`(n+1)*A063732(A000201(n+2))`
-/

namespace A101332.P17195011592863732597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A063732 (A000201 (n + 2)).toNat

end

end A101332.P17195011592863732597

namespace A101332

/-- `(n+1)*A063732(A000201(n+2))` -/
def P17195011592863732597.Spec : Prop :=
  ∀ n, P17195011592863732597.a n = A101332 (n + 1)

end A101332

/-! ## A101332.P12701861249405290598

`(n+1)*A063732(A066096(n+2))`
-/

namespace A101332.P12701861249405290598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A063732 (A066096 (n + 2)).toNat

end

end A101332.P12701861249405290598

namespace A101332

/-- `(n+1)*A063732(A066096(n+2))` -/
def P12701861249405290598.Spec : Prop :=
  ∀ n, P12701861249405290598.a n = A101332 (n + 1)

end A101332

/-! ## A101332.P1670731455372897271

`A022342(n+2)²-A005206(n+1)²`
-/

namespace A101332.P1670731455372897271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022342 (n + 2) ^ 2 - A005206 (n + 1) ^ 2

end

end A101332.P1670731455372897271

namespace A101332

/-- `A022342(n+2)²-A005206(n+1)²` -/
def P1670731455372897271.Spec : Prop :=
  ∀ n, P1670731455372897271.a n = A101332 (n + 1)

end A101332

/-! ## A101332.P17723175599473351884

`(n+1)*∑[A000201(Δ[A000201(n+1)])]`
-/

namespace A101332.P17723175599473351884
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000201 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000201 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A101332.P17723175599473351884

namespace A101332

/-- `(n+1)*∑[A000201(Δ[A000201(n+1)])]` -/
def P17723175599473351884.Spec : Prop :=
  ∀ n, P17723175599473351884.a n = A101332 (n + 1)

end A101332

/-! ## A101332.P13006596452665359286

`(n+1)*∑[A133512(Δ[A005206(n)]+1)]`
-/

namespace A101332.P13006596452665359286
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005206 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133512 (f2 (n + 1) - f2 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A101332.P13006596452665359286

namespace A101332

/-- `(n+1)*∑[A133512(Δ[A005206(n)]+1)]` -/
def P13006596452665359286.Spec : Prop :=
  ∀ n, P13006596452665359286.a n = A101332 (n + 1)

end A101332

/-! ## A101332.P11122860618016383355

`A371388(n+2)-(A022342(n+2)+A000201(n+2))`
-/

namespace A101332.P11122860618016383355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371388 (n + 2) - (A022342 (n + 2) + A000201 (n + 2))

end

end A101332.P11122860618016383355

namespace A101332

/-- `A371388(n+2)-(A022342(n+2)+A000201(n+2))` -/
def P11122860618016383355.Spec : Prop :=
  ∀ n, P11122860618016383355.a n = A101332 (n + 1)

end A101332

/-!
# A101333: A081254-A072762.

The programs for A101333, there is no canonical definition to state claims against.
-/

/-! ## A101333.P13319811462576645116

`floor(5*2^n/3)-A072762(n+2)`
-/

namespace A101333.P13319811462576645116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊5 * ((2 ^ n : ℚ) / 3)⌋ - A072762 (n + 2)

end

end A101333.P13319811462576645116

/-! ## A101333.P13017672021152601278

`and(A000975(n), A118255(n+2))`
-/

namespace A101333.P13017672021152601278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000975 n) (A118255 (n + 2))

end

end A101333.P13017672021152601278

/-! ## A101333.P12808293267212685608

`A118255(n+2)-A081253(n+1)`
-/

namespace A101333.P12808293267212685608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118255 (n + 2) - A081253 (n + 1)

end

end A101333.P12808293267212685608

/-! ## A101333.P13262050272706312211

`and(A081254(n+1), A118255(n+2))`
-/

namespace A101333.P13262050272706312211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A081254 (n + 1)) (A118255 (n + 2))

end

end A101333.P13262050272706312211

/-! ## A101333.P4287085064129005876

`xor(A072762(n+2), A081254(n+1))`
-/

namespace A101333.P4287085064129005876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A072762 (n + 2)) (A081254 (n + 1))

end

end A101333.P4287085064129005876

/-!
# A101334: a(n) = n^n - (n+1)^(n-1).

The programs for A101334, the canonical program `A101334.P5724577027891316913` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101334 has offset 0).

The definition of A101334 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A101334.anchor (n : ℕ) : (A101334 n : ℚ) = (n ^ n : ℚ) - (n + 1 : ℚ) ^ ((n : ℤ) - 1 : ℤ)` in `Proof.A101.A101334`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A101334.P5724577027891316913

`n^n-(n+1)^(n-1)`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101334

/-- `n^n-(n+1)^(n-1)` -/
def P5724577027891316913.Spec : Prop :=
  ∀ n, P5724577027891316913.a n = (A101334 n : ℚ)

end A101334

/-! ## A101334.P17242648417559978693

`abs(A000272(n+1)-A000312(n))`
-/

namespace A101334.P17242648417559978693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000272 (n + 1) - A000312 n|

end

end A101334.P17242648417559978693

namespace A101334

/-- `abs(A000272(n+1)-A000312(n))` -/
def P17242648417559978693.Spec : Prop :=
  ∀ n, P17242648417559978693.a n = A101334 n

end A101334

/-! ## A101334.P11402713449200067657

`A055861(n)%A055869(round(sqrt(n²+1)))`
-/

namespace A101334.P11402713449200067657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A055861 n) (A055869 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat)

end

end A101334.P11402713449200067657

namespace A101334

/-- `A055861(n)%A055869(round(sqrt(n²+1)))` -/
def P11402713449200067657.Spec : Prop :=
  ∀ n, P11402713449200067657.a n = A101334 n

end A101334

/-! ## A101334.P1171462545689911836

`A053506(n+1)%A055869(round(sqrt(n²+1)))`
-/

namespace A101334.P1171462545689911836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A053506 (n + 1)) (A055869 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat)

end

end A101334.P1171462545689911836

namespace A101334

/-- `A053506(n+1)%A055869(round(sqrt(n²+1)))` -/
def P1171462545689911836.Spec : Prop :=
  ∀ n, P1171462545689911836.a n = A101334 n

end A101334

/-! ## A101334.P2311801521786271338

`(A053506(n+1)+A000312(n))%A000169(n+1)`
-/

namespace A101334.P2311801521786271338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A053506 (n + 1) + A000312 n) (A000169 (n + 1))

end

end A101334.P2311801521786271338

namespace A101334

/-- `(A053506(n+1)+A000312(n))%A000169(n+1)` -/
def P2311801521786271338.Spec : Prop :=
  ∀ n, P2311801521786271338.a n = A101334 n

end A101334

/-!
# A101335: Let n = d_1 d_2 ... d_k in base 10 and f(n) = Sum_{i=1..k} d_i^k; sequence gives numbers n such that n != f(n) but n = f(f(n)).

The programs for A101335, there is no canonical definition to state claims against.
-/

/-! ## A101335.P376274839733009725

`A262615(record[A344531(n)+1])`
-/

namespace A101335.P376274839733009725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344531 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262615 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A101335.P376274839733009725

/-! ## A101335.P6808462461260993731

`A264958(record[A344531(n)+1])`
-/

namespace A101335.P6808462461260993731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344531 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264958 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A101335.P6808462461260993731

/-!
# A101337: Sum of (each digit of n raised to the power (number of digits in n)).

The programs for A101337, the canonical program `A101337.P15264390236450479127` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101337 has offset 1).

The definition of A101337 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A101337.P15264390236450479127

`∑{digits}[1+n, #^A055642(n)]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A101337

/-- `∑{digits}[1+n, #^A055642(n)]` -/
def P15264390236450479127.Spec : Prop :=
  ∀ n, P15264390236450479127.a n = (A101337 (n + 1) : ℚ)

end A101337

/-! ## A101337.P1216251246747810341

`∑{digits}[n+1, #^dr(A348783(n))]`
-/

namespace A101337.P1216251246747810341
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x ^ SequenceMachineLib.digitalRoot (A348783 n)).sum

end

end A101337.P1216251246747810341

namespace A101337

/-- `∑{digits}[n+1, #^dr(A348783(n))]` -/
def P1216251246747810341.Spec : Prop :=
  ∀ n, (P1216251246747810341.a n : ℤ) = A101337 (n + 1)

end A101337

/-! ## A101337.P11574997519882849218

`∑{digits}[A048376(n+1), #^A004216(n+1)]`
-/

namespace A101337.P11574997519882849218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048376 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => (x : ℚ) ^ (A004216 (n + 1) : ℤ)).sum

end

end A101337.P11574997519882849218

namespace A101337

/-- `∑{digits}[A048376(n+1), #^A004216(n+1)]` -/
def P11574997519882849218.Spec : Prop :=
  ∀ n, P11574997519882849218.a n = (A101337 (n + 1) : ℚ)

end A101337

/-! ## A101337.P11876768225550866798

`∑{digits}[n+1, #^A276502(n+1)]`
-/

namespace A101337.P11876768225550866798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => (x : ℚ) ^ (A276502 (n + 1) : ℤ)).sum

end

end A101337.P11876768225550866798

namespace A101337

/-- `∑{digits}[n+1, #^A276502(n+1)]` -/
def P11876768225550866798.Spec : Prop :=
  ∀ n, P11876768225550866798.a n = (A101337 (n + 1) : ℚ)

end A101337

/-! ## A101337.P4567243080736629694

`gcd(A003132(n+1), A007954(A051022(n+1)))`
-/

namespace A101337.P4567243080736629694
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003132 (n + 1)) (A007954 (A051022 (n + 1)).toNat)

end

end A101337.P4567243080736629694

namespace A101337

/-- `gcd(A003132(n+1), A007954(A051022(n+1)))` -/
def P4567243080736629694.Spec : Prop :=
  ∀ n, (P4567243080736629694.a n : ℤ) = A101337 (n + 1)

end A101337

/-!
# A101338: Antidiagonal sums in A101321.

The programs for A101338, the canonical program `A101338.P18232808018276030738` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101338 has offset 0).

The definition of A101338 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A101338.P18232808018276030738

`ogf((1-3x+4x^2-x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101338

/-- `ogf((1-3x+4x^2-x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P18232808018276030738.Spec : Prop :=
  ∀ n, P18232808018276030738.a n = A101338 n

theorem P18232808018276030738.correct : P18232808018276030738.Spec := by
  intro n
  simp only [A101338]

end A101338

/-! ## A101338.P10530776329656726949

`n^4/24+n^3/12-n²/24+11*n/12+1`
-/

namespace A101338.P10530776329656726949
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 4 : ℚ) / 24 + (n ^ 3 : ℚ) / 12 - (n ^ 2 : ℚ) / 24 + (11 * n : ℚ) / 12 + 1

end

end A101338.P10530776329656726949

namespace A101338

/-- `n^4/24+n^3/12-n²/24+11*n/12+1` -/
def P10530776329656726949.Spec : Prop :=
  ∀ n, P10530776329656726949.a n = (A101338 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10530776329656726949.correct : P10530776329656726949.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A101338, Nat.add_sub_cancel, A101338.P10530776329656726949.a, A101338.P18232808018276030738.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A101338

/-! ## A101338.P6059482840344258085

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=9, a(4)=20`
-/

namespace A101338.P6059482840344258085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4, 9, 20] fun n a =>
  5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)

end

end A101338.P6059482840344258085

namespace A101338

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P6059482840344258085.Spec : Prop :=
  ∀ n, P6059482840344258085.a n = A101338 n

/-- Found by the tactic `generating_function`. -/
theorem P6059482840344258085.correct : P6059482840344258085.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A101338, Nat.add_sub_cancel, A101338.P6059482840344258085.a, A101338.P18232808018276030738.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A101338

/-! ## A101338.P696003087422869972

`∑[1+∑[C(n, 2)]]`
-/

namespace A101338.P696003087422869972
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101338.P696003087422869972

namespace A101338

/-- `∑[1+∑[C(n, 2)]]` -/
def P696003087422869972.Spec : Prop :=
  ∀ n, (P696003087422869972.a n : ℤ) = A101338 n

/-- Found by the tactic `generating_function`. -/
theorem P696003087422869972.correct : P696003087422869972.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A101338, Nat.add_sub_cancel, A101338.P696003087422869972.f2, A101338.P696003087422869972.f1, A101338.P696003087422869972.a, A101338.P18232808018276030738.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A101338

/-! ## A101338.P4500568233108310382

`∑[∑{#}[3, C(n, #)]-n]`
-/

namespace A101338.P4500568233108310382
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ k ∈ Finset.range (f2 n + 1), Nat.choose n k : ℕ) : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101338.P4500568233108310382

namespace A101338

/-- `∑[∑{#}[3, C(n, #)]-n]` -/
def P4500568233108310382.Spec : Prop :=
  ∀ n, P4500568233108310382.a n = A101338 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4500568233108310382.correct : P4500568233108310382.Spec := by
  sequence_tactic Tactics.keepers_merged [A101338] [A101338.P4500568233108310382.f2, A101338.P4500568233108310382.f1, A101338.P4500568233108310382.a, A101338.P18232808018276030738.a] []

end A101338

/-! ## A101338.P3740059886532986575

`1+C(2+n, 4)+n`
-/

namespace A101338.P3740059886532986575
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + (Nat.choose (2 + n) 4 + n)

end

end A101338.P3740059886532986575

namespace A101338

/-- `1+C(2+n, 4)+n` -/
def P3740059886532986575.Spec : Prop :=
  ∀ n, (P3740059886532986575.a n : ℤ) = A101338 n

/-- Found by the tactic `generating_function`. -/
theorem P3740059886532986575.correct : P3740059886532986575.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A101338, Nat.add_sub_cancel, A101338.P3740059886532986575.a, A101338.P18232808018276030738.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A101338

/-! ## A101338.P12936491531159874680

`∑[a(n-1)+∑[n]-n]` with `a(0)=1`
-/

namespace A101338.P12936491531159874680
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + (((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101338.P12936491531159874680

namespace A101338

/-- `∑[a(n-1)+∑[n]-n]` -/
def P12936491531159874680.Spec : Prop :=
  ∀ n, P12936491531159874680.a n = A101338 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12936491531159874680.correct : P12936491531159874680.Spec := by
  sequence_tactic Tactics.keepers_merged [A101338] [A101338.P12936491531159874680.f2, A101338.P12936491531159874680.f1, A101338.P12936491531159874680.a, A101338.P18232808018276030738.a] []

end A101338

/-! ## A101338.P12258548878361067958

`∑[∑[n]-(n-a(n-1))]` with `a(0)=1`
-/

namespace A101338.P12258548878361067958
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - ((n : ℤ) - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101338.P12258548878361067958

namespace A101338

/-- `∑[∑[n]-(n-a(n-1))]` -/
def P12258548878361067958.Spec : Prop :=
  ∀ n, P12258548878361067958.a n = A101338 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12258548878361067958.correct : P12258548878361067958.Spec := by
  sequence_tactic Tactics.keepers_merged [A101338] [A101338.P12258548878361067958.f2, A101338.P12258548878361067958.f1, A101338.P12258548878361067958.a, A101338.P18232808018276030738.a] []

end A101338

/-! ## A101338.P2979979985057022585

`∑[A000125(n)-n]`
-/

namespace A101338.P2979979985057022585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000125 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101338.P2979979985057022585

namespace A101338

/-- `∑[A000125(n)-n]` -/
def P2979979985057022585.Spec : Prop :=
  ∀ n, P2979979985057022585.a n = A101338 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P2979979985057022585.correct : P2979979985057022585.Spec := by
  sequence_tactic Tactics.window7_closers_references [A101338] [A101338.P2979979985057022585.f1, A101338.P2979979985057022585.a, A101338.P18232808018276030738.a] [A000125, A000125.P10762125132202112265.a]

end A101338

/-! ## A101338.P14915709723248779962

`∑[A121968(n+1)-n²]`
-/

namespace A101338.P14915709723248779962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121968 (n + 1) - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101338.P14915709723248779962

namespace A101338

/-- `∑[A121968(n+1)-n²]` -/
def P14915709723248779962.Spec : Prop :=
  ∀ n, P14915709723248779962.a n = A101338 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P14915709723248779962.correct : P14915709723248779962.Spec := by
  sequence_tactic Tactics.window7_closers_references [A101338] [A101338.P14915709723248779962.f1, A101338.P14915709723248779962.a, A101338.P18232808018276030738.a] [A121968, A121968.P10566213458025629875.a]

end A101338

/-! ## A101338.P15371270043115367380

`∑[A011826(n+1)-(n+1)]`
-/

namespace A101338.P15371270043115367380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011826 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101338.P15371270043115367380

namespace A101338

/-- `∑[A011826(n+1)-(n+1)]` -/
def P15371270043115367380.Spec : Prop :=
  ∀ n, P15371270043115367380.a n = A101338 n

end A101338

/-! ## A101338.P12153587237344800437

`∑[A050407(n+2)]`
-/

namespace A101338.P12153587237344800437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050407 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101338.P12153587237344800437

namespace A101338

/-- `∑[A050407(n+2)]` -/
def P12153587237344800437.Spec : Prop :=
  ∀ n, P12153587237344800437.a n = A101338 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12153587237344800437.correct : P12153587237344800437.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A101338, Nat.add_sub_cancel, A101338.P12153587237344800437.f1, A101338.P12153587237344800437.a, A101338.P18232808018276030738.a, A050407, A050407.P1701616867197434212.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -3, 4, -1] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A101338

/-! ## A101338.P17816688994298784800

`∑[A051631(∑[n+3])]`
-/

namespace A101338.P17816688994298784800
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051631 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101338.P17816688994298784800

namespace A101338

/-- `∑[A051631(∑[n+3])]` -/
def P17816688994298784800.Spec : Prop :=
  ∀ n, P17816688994298784800.a n = A101338 n

end A101338

/-! ## A101338.P13122008057059052282

`∑[∑[A165007(2*n+1)]]`
-/

namespace A101338.P13122008057059052282
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165007 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101338.P13122008057059052282

namespace A101338

/-- `∑[∑[A165007(2*n+1)]]` -/
def P13122008057059052282.Spec : Prop :=
  ∀ n, P13122008057059052282.a n = A101338 n

end A101338

/-!
# A101339: a(n) = prime(n)^prime(n)-prime(n).

The programs for A101339, the canonical program `A101339.P16362891644694875472` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101339 has offset 1).

The definition of A101339 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A101339.anchor (n : ℕ) : (A101339 (n + 1) : ℚ) = (A000040 (n + 1) : ℚ) ^ (A000040 (n + 1) : ℤ) - (A000040 (n + 1) : ℚ)` in `Proof.A101.A101339`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A101339.P9413652513648766075

`A061190(A000040(n+1))`
-/

namespace A101339.P9413652513648766075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061190 (A000040 (n + 1)).toNat

end

end A101339.P9413652513648766075

namespace A101339

/-- `A061190(A000040(n+1))` -/
def P9413652513648766075.Spec : Prop :=
  ∀ n, P9413652513648766075.a n = A101339 (n + 1)

end A101339

/-! ## A101339.P16362891644694875472

`A000040(n+1)^A000040(n+1)-A000040(n+1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A101339

/-- `A000040(n+1)^A000040(n+1)-A000040(n+1)` -/
def P16362891644694875472.Spec : Prop :=
  ∀ n, P16362891644694875472.a n = (A101339 (n + 1) : ℚ)

end A101339

/-! ## A101339.P3273721197648761537

`record[∑{p}[n+2, #^#-#]]`
-/

namespace A101339.P3273721197648761537
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), ((p ^ p : ℤ) - (p : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101339.P3273721197648761537

namespace A101339

/-- `record[∑{p}[n+2, #^#-#]]` -/
def P3273721197648761537.Spec : Prop :=
  ∀ n, P3273721197648761537.a n = A101339 (n + 1)

end A101339

/-! ## A101339.P9127663569356345837

`record[∏{p}[n+2, #^#-#]]`
-/

namespace A101339.P9127663569356345837
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), ((p ^ p : ℤ) - (p : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101339.P9127663569356345837

namespace A101339

/-- `record[∏{p}[n+2, #^#-#]]` -/
def P9127663569356345837.Spec : Prop :=
  ∀ n, P9127663569356345837.a n = A101339 (n + 1)

end A101339

/-! ## A101339.P16956205742679943935

`record[(n+2)^A006530(n+2)-(n+2)]`
-/

namespace A101339.P16956205742679943935
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) ^ (A006530 (n + 2) : ℤ) - (n + 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101339.P16956205742679943935

namespace A101339

/-- `record[(n+2)^A006530(n+2)-(n+2)]` -/
def P16956205742679943935.Spec : Prop :=
  ∀ n, P16956205742679943935.a n = (A101339 (n + 1) : ℚ)

end A101339

/-!
# A101340: a(n) = p^p + p, with p = prime(n).

The programs for A101340, the canonical program `A101340.P17215631478577904943` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101340 has offset 1).

The definition of A101340 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A101340.P17215631478577904943

`A051674(n+1)+A000040(n+1)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A101340

/-- `A051674(n+1)+A000040(n+1)` -/
def P17215631478577904943.Spec : Prop :=
  ∀ n, P17215631478577904943.a n = A101340 (n + 1)

theorem P17215631478577904943.correct : P17215631478577904943.Spec := by
  intro n
  simp only [A101340, Nat.add_sub_cancel]

end A101340

/-! ## A101340.P3305755888855278572

`record[∑{p}[n+2, #^#+#]]`
-/

namespace A101340.P3305755888855278572
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), (p ^ p + p)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101340.P3305755888855278572

namespace A101340

/-- `record[∑{p}[n+2, #^#+#]]` -/
def P3305755888855278572.Spec : Prop :=
  ∀ n, (P3305755888855278572.a n : ℤ) = A101340 (n + 1)

end A101340

/-! ## A101340.P1497360255865063022

`record[∏{p}[n+2, #^#+#]]`
-/

namespace A101340.P1497360255865063022
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (p ^ p + p)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101340.P1497360255865063022

namespace A101340

/-- `record[∏{p}[n+2, #^#+#]]` -/
def P1497360255865063022.Spec : Prop :=
  ∀ n, (P1497360255865063022.a n : ℤ) = A101340 (n + 1)

end A101340

/-! ## A101340.P17953468136540345900

`record[(n+2)^A006530(n+2)+n+2]`
-/

namespace A101340.P17953468136540345900
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) ^ (A006530 (n + 2) : ℤ) + (n + 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101340.P17953468136540345900

namespace A101340

/-- `record[(n+2)^A006530(n+2)+n+2]` -/
def P17953468136540345900.Spec : Prop :=
  ∀ n, P17953468136540345900.a n = (A101340 (n + 1) : ℚ)

end A101340

/-! ## A101340.P14400865517436301361

`A066108(record[A006530(n+2)])`
-/

namespace A101340.P14400865517436301361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066108 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A101340.P14400865517436301361

namespace A101340

/-- `A066108(record[A006530(n+2)])` -/
def P14400865517436301361.Spec : Prop :=
  ∀ n, P14400865517436301361.a n = A101340 (n + 1)

end A101340

/-!
# A101342: Fibonacci-Mersenne numbers: a(n) = Fibonacci(2^n-1).

The programs for A101342, the canonical program `A101342.P15224144118822873792` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101342 has offset 0).

The definition of A101342 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(2^n-1)` (program `A101342.P15224144118822873792`, by `A101342.P15224144118822873792.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A101342.P15224144118822873792

`A000045(2^n-1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A101342

/-- `A000045(2^n-1)` -/
def P15224144118822873792.Spec : Prop :=
  ∀ n, P15224144118822873792.a n = A101342 n

theorem P15224144118822873792.correct : P15224144118822873792.Spec := by
  intro n
  simp only [A101342]

end A101342

/-! ## A101342.P6056053722795927074

`A212804(2^n)`
-/

namespace A101342.P6056053722795927074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (2 ^ n)

end

end A101342.P6056053722795927074

namespace A101342

/-- `A212804(2^n)` -/
def P6056053722795927074.Spec : Prop :=
  ∀ n, P6056053722795927074.a n = A101342 n

end A101342

/-! ## A101342.P3540319654354638112

`A103609(∑[2^n])`
-/

namespace A101342.P3540319654354638112
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103609 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A101342.P3540319654354638112

namespace A101342

/-- `A103609(∑[2^n])` -/
def P3540319654354638112.Spec : Prop :=
  ∀ n, P3540319654354638112.a n = A101342 n

end A101342

/-! ## A101342.P12035808125985850629

`A129982(∑[2^n])`
-/

namespace A101342.P12035808125985850629
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129982 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A101342.P12035808125985850629

namespace A101342

/-- `A129982(∑[2^n])` -/
def P12035808125985850629.Spec : Prop :=
  ∀ n, P12035808125985850629.a n = A101342 n

end A101342

/-! ## A101342.P1288269862046427653

`A303427(∑[2^n])`
-/

namespace A101342.P1288269862046427653
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303427 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A101342.P1288269862046427653

namespace A101342

/-- `A303427(∑[2^n])` -/
def P1288269862046427653.Spec : Prop :=
  ∀ n, P1288269862046427653.a n = A101342 n

end A101342

/-!
# A101343: Triangle read by rows: nonzero coefficients of the polynomials F_n(x) which express derivatives of tan(z) in terms of powers of tan(z).

The programs for A101343, there is no canonical definition to state claims against.
-/

/-! ## A101343.P15262622162755101668

`A009223(A003080(n)+A000035(n))`
-/

namespace A101343.P15262622162755101668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009223 (A003080 n + A000035 n).toNat

end

end A101343.P15262622162755101668

/-! ## A101343.P15496242764455567048

`and(A000005(A000246(n)), A049313(n+1))`
-/

namespace A101343.P15496242764455567048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000005 (A000246 n).toNat) (A049313 (n + 1))

end

end A101343.P15496242764455567048

/-! ## A101343.P6467852605595993414

`A014673(n+1)*A201159(A357629(n+1)!)`
-/

namespace A101343.P6467852605595993414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014673 (n + 1) * A201159 (Nat.factorial (A357629 (n + 1)).toNat)

end

end A101343.P6467852605595993414

/-!
# A101344: Number of primes between prime(n) and 3prime(n).

The programs for A101344, the canonical program `A101344.P7650550059139729787` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101344 has offset 1).

The definition of A101344 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A101344.P7650550059139729787

`A000720(3*A000040(n+1))-(n+1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A101344

/-- `A000720(3*A000040(n+1))-(n+1)` -/
def P7650550059139729787.Spec : Prop :=
  ∀ n, P7650550059139729787.a n = A101344 (n + 1)

theorem P7650550059139729787.correct : P7650550059139729787.Spec := by
  intro n
  simp only [A101344, Nat.add_sub_cancel]

end A101344

/-! ## A101344.P2896731679698347622

`A020901(1+n)-(n+1)`
-/

namespace A101344.P2896731679698347622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020901 (1 + n) - (n + 1 : ℤ)

end

end A101344.P2896731679698347622

namespace A101344

/-- `A020901(1+n)-(n+1)` -/
def P2896731679698347622.Spec : Prop :=
  ∀ n, P2896731679698347622.a n = A101344 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2896731679698347622.correct : P2896731679698347622.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101344] [A101344.P2896731679698347622.a, A101344.P7650550059139729787.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A020901, A020901.P13099463135205159022.a]

end A101344

/-! ## A101344.P449000288785090144

`A298864(n+1)-2*(n+1)`
-/

namespace A101344.P449000288785090144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298864 (n + 1) - (2 * (n + 1) : ℤ)

end

end A101344.P449000288785090144

namespace A101344

/-- `A298864(n+1)-2*(n+1)` -/
def P449000288785090144.Spec : Prop :=
  ∀ n, P449000288785090144.a n = A101344 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P449000288785090144.correct : P449000288785090144.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101344] [A101344.P449000288785090144.a, A101344.P7650550059139729787.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A298864, A298864.P249616327635384555.a, A020901, A020901.P13099463135205159022.a]

end A101344

/-! ## A101344.P12458010654797118262

`A000720(3*p?[round(8*n/7)])-(n+1)`
-/

namespace A101344.P12458010654797118262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (3 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat - (n + 1 : ℤ)

end

end A101344.P12458010654797118262

namespace A101344

/-- `A000720(3*p?[round(8*n/7)])-(n+1)` -/
def P12458010654797118262.Spec : Prop :=
  ∀ n, P12458010654797118262.a n = A101344 (n + 1)

end A101344

/-! ## A101344.P8938461591438372788

`A000720(A001748(n+1))-(n+1)`
-/

namespace A101344.P8938461591438372788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A001748 (n + 1)).toNat - (n + 1 : ℤ)

end

end A101344.P8938461591438372788

namespace A101344

/-- `A000720(A001748(n+1))-(n+1)` -/
def P8938461591438372788.Spec : Prop :=
  ∀ n, P8938461591438372788.a n = A101344 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8938461591438372788.correct : P8938461591438372788.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101344] [A101344.P8938461591438372788.a, A101344.P7650550059139729787.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001748, A001748.P16019639290970068825.a]

end A101344

/-! ## A101344.P2922197513988210872

`A000720(A370009(n+1))-(n+2)`
-/

namespace A101344.P2922197513988210872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A370009 (n + 1)).toNat - (n + 2 : ℤ)

end

end A101344.P2922197513988210872

namespace A101344

/-- `A000720(A370009(n+1))-(n+2)` -/
def P2922197513988210872.Spec : Prop :=
  ∀ n, P2922197513988210872.a n = A101344 (n + 1)

end A101344

/-! ## A101344.P13669636965776045806

`A037037(p?[xor(1, n)])-1`
-/

namespace A101344.P13669636965776045806
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037037 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)) - 1

end

end A101344.P13669636965776045806

namespace A101344

/-- `A037037(p?[xor(1, n)])-1` -/
def P13669636965776045806.Spec : Prop :=
  ∀ n, P13669636965776045806.a n = A101344 (n + 1)

end A101344

/-! ## A101344.P13280899406792585439

`A074990(A000040(n+1))`
-/

namespace A101344.P13280899406792585439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074990 (A000040 (n + 1)).toNat

end

end A101344.P13280899406792585439

namespace A101344

/-- `A074990(A000040(n+1))` -/
def P13280899406792585439.Spec : Prop :=
  ∀ n, P13280899406792585439.a n = A101344 (n + 1)

end A101344

/-! ## A101344.P642555093582630095

`A037037(p?[A128054(n)])-1`
-/

namespace A101344.P642555093582630095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037037 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat - 1

end

end A101344.P642555093582630095

namespace A101344

/-- `A037037(p?[A128054(n)])-1` -/
def P642555093582630095.Spec : Prop :=
  ∀ n, P642555093582630095.a n = A101344 (n + 1)

end A101344

/-! ## A101344.P3029571983926989113

`A037037(record[A006530(n+2)])-1`
-/

namespace A101344.P3029571983926989113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037037 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat - 1

end

end A101344.P3029571983926989113

namespace A101344

/-- `A037037(record[A006530(n+2)])-1` -/
def P3029571983926989113.Spec : Prop :=
  ∀ n, P3029571983926989113.a n = A101344 (n + 1)

end A101344

/-! ## A101344.P10410307832976285276

`A037037(record[A014963(n+2)])-1`
-/

namespace A101344.P10410307832976285276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037037 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat - 1

end

end A101344.P10410307832976285276

namespace A101344

/-- `A037037(record[A014963(n+2)])-1` -/
def P10410307832976285276.Spec : Prop :=
  ∀ n, P10410307832976285276.a n = A101344 (n + 1)

end A101344

/-! ## A101344.P15977476201507313543

`A033270(3*A000040(n+1))-n`
-/

namespace A101344.P15977476201507313543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033270 (3 * A000040 (n + 1)).toNat - (n : ℤ)

end

end A101344.P15977476201507313543

namespace A101344

/-- `A033270(3*A000040(n+1))-n` -/
def P15977476201507313543.Spec : Prop :=
  ∀ n, P15977476201507313543.a n = A101344 (n + 1)

end A101344

/-!
# A101345: a(n) = Knuth's Fibonacci (or circle) product "2 o n".

The programs for A101345, the canonical program `A101345.P11977815776574156688` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101345 has offset 1).

The definition of A101345 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A101345.P11977815776574156688

`floor(ϕ^3*(n+2))-3-floor(2*ϕ*(n+2))+2*floor(ϕ*(n+2))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101345

/-- `floor(ϕ^3*(n+2))-3-floor(2*ϕ*(n+2))+2*floor(ϕ*(n+2))` -/
def P11977815776574156688.Spec : Prop :=
  ∀ n, P11977815776574156688.a n = A101345 (n + 1)

theorem P11977815776574156688.correct : P11977815776574156688.Spec := by
  intro n
  simp only [A101345, Nat.add_sub_cancel]

end A101345

/-! ## A101345.P18407176201133880769

`∑[runs[floor((n+2)/ϕ)]*2+1]`
-/

namespace A101345.P18407176201133880769
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 2 : ℝ) / Real.goldenRatio⌋

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n) * 2 + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101345.P18407176201133880769

namespace A101345

/-- `∑[runs[floor((n+2)/ϕ)]*2+1]` -/
def P18407176201133880769.Spec : Prop :=
  ∀ n, (P18407176201133880769.a n : ℤ) = A101345 (n + 1)

end A101345

/-! ## A101345.P7722940617695616652

`∑[2+Δ[ceil((n+1)*ϕ²)]!/2]`
-/

namespace A101345.P7722940617695616652
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) * Real.goldenRatio ^ 2⌉

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 + (Nat.factorial (f2 (n + 1) - f2 n).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101345.P7722940617695616652

namespace A101345

/-- `∑[2+Δ[ceil((n+1)*ϕ²)]!/2]` -/
def P7722940617695616652.Spec : Prop :=
  ∀ n, P7722940617695616652.a n = (A101345 (n + 1) : ℚ)

end A101345

/-! ## A101345.P6626374942410558889

`∑[A194584(1+n)]`
-/

namespace A101345.P6626374942410558889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194584 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101345.P6626374942410558889

namespace A101345

/-- `∑[A194584(1+n)]` -/
def P6626374942410558889.Spec : Prop :=
  ∀ n, P6626374942410558889.a n = A101345 (n + 1)

end A101345

/-! ## A101345.P14864384786960147571

`∑[ceil(5/A003842(n))]`
-/

namespace A101345.P14864384786960147571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈5 / (A003842 n : ℚ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101345.P14864384786960147571

namespace A101345

/-- `∑[ceil(5/A003842(n))]` -/
def P14864384786960147571.Spec : Prop :=
  ∀ n, P14864384786960147571.a n = A101345 (n + 1)

end A101345

/-! ## A101345.P7597035381573270517

`abs(1-A134859(2+n))`
-/

namespace A101345.P7597035381573270517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A134859 (2 + n)|

end

end A101345.P7597035381573270517

namespace A101345

/-- `abs(1-A134859(2+n))` -/
def P7597035381573270517.Spec : Prop :=
  ∀ n, P7597035381573270517.a n = A101345 (n + 1)

end A101345

/-! ## A101345.P7308956943207164920

`∑[A050141(n+1)+2]`
-/

namespace A101345.P7308956943207164920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050141 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101345.P7308956943207164920

namespace A101345

/-- `∑[A050141(n+1)+2]` -/
def P7308956943207164920.Spec : Prop :=
  ∀ n, P7308956943207164920.a n = A101345 (n + 1)

end A101345

/-! ## A101345.P7940156287791205660

`∑[2*A014675(n)+1]`
-/

namespace A101345.P7940156287791205660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A014675 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101345.P7940156287791205660

namespace A101345

/-- `∑[2*A014675(n)+1]` -/
def P7940156287791205660.Spec : Prop :=
  ∀ n, P7940156287791205660.a n = A101345 (n + 1)

end A101345

/-! ## A101345.P623188234758159100

`∑[A000040(Δ[floor((n+1)*ϕ²)])]`
-/

namespace A101345.P623188234758159100
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * Real.goldenRatio ^ 2⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101345.P623188234758159100

namespace A101345

/-- `∑[A000040(Δ[floor((n+1)*ϕ²)])]` -/
def P623188234758159100.Spec : Prop :=
  ∀ n, P623188234758159100.a n = A101345 (n + 1)

end A101345

/-! ## A101345.P16226548935185825215

`∑[A000045(Δ[floor((n+1)/ϕ)]+4)]`
-/

namespace A101345.P16226548935185825215
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / Real.goldenRatio⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (f2 (n + 1) - f2 n + 4).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101345.P16226548935185825215

namespace A101345

/-- `∑[A000045(Δ[floor((n+1)/ϕ)]+4)]` -/
def P16226548935185825215.Spec : Prop :=
  ∀ n, P16226548935185825215.a n = A101345 (n + 1)

end A101345

/-! ## A101345.P2661989696047825111

`∑[A007318(8*Δ[floor(ϕ*(n+1))])]`
-/

namespace A101345.P2661989696047825111
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n + 1 : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (8 * (f2 (n + 1) - f2 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101345.P2661989696047825111

namespace A101345

/-- `∑[A007318(8*Δ[floor(ϕ*(n+1))])]` -/
def P2661989696047825111.Spec : Prop :=
  ∀ n, P2661989696047825111.a n = A101345 (n + 1)

end A101345

/-! ## A101345.P2294965622845842807

`∪[A101642(n+1), A035338(n)]`
-/

namespace A101345.P2294965622845842807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101642 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035338 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A101345.P2294965622845842807

namespace A101345

/-- `∪[A101642(n+1), A035338(n)]` -/
def P2294965622845842807.Spec : Prop :=
  ∀ n, (P2294965622845842807.a n : ℤ) = A101345 (n + 1)

end A101345

/-! ## A101345.P2015484023576064858

`A022413(A026273(n+1))`
-/

namespace A101345.P2015484023576064858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022413 (A026273 (n + 1)).toNat

end

end A101345.P2015484023576064858

namespace A101345

/-- `A022413(A026273(n+1))` -/
def P2015484023576064858.Spec : Prop :=
  ∀ n, P2015484023576064858.a n = A101345 (n + 1)

end A101345

/-! ## A101345.P2007948355981824027

`A004937(A022342(n+2))`
-/

namespace A101345.P2007948355981824027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004937 (A022342 (n + 2)).toNat

end

end A101345.P2007948355981824027

namespace A101345

/-- `A004937(A022342(n+2))` -/
def P2007948355981824027.Spec : Prop :=
  ∀ n, P2007948355981824027.a n = A101345 (n + 1)

end A101345

/-! ## A101345.P7564386839161695078

`A026274(A026273(n+1)+1)`
-/

namespace A101345.P7564386839161695078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026274 (A026273 (n + 1) + 1).toNat

end

end A101345.P7564386839161695078

namespace A101345

/-- `A026274(A026273(n+1)+1)` -/
def P7564386839161695078.Spec : Prop :=
  ∀ n, P7564386839161695078.a n = A101345 (n + 1)

end A101345

/-! ## A101345.P5979325167955762326

`A184659(A000201(n+2)-1)`
-/

namespace A101345.P5979325167955762326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184659 (A000201 (n + 2) - 1).toNat

end

end A101345.P5979325167955762326

namespace A101345

/-- `A184659(A000201(n+2)-1)` -/
def P5979325167955762326.Spec : Prop :=
  ∀ n, P5979325167955762326.a n = A101345 (n + 1)

end A101345

/-! ## A101345.P13769130921704470550

`A184733(A000201(n+2)-1)`
-/

namespace A101345.P13769130921704470550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184733 (A000201 (n + 2) - 1).toNat

end

end A101345.P13769130921704470550

namespace A101345

/-- `A184733(A000201(n+2)-1)` -/
def P13769130921704470550.Spec : Prop :=
  ∀ n, P13769130921704470550.a n = A101345 (n + 1)

end A101345

/-! ## A101345.P7695639533567951324

`A247426(A000201(n+2)-1)`
-/

namespace A101345.P7695639533567951324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247426 (A000201 (n + 2) - 1).toNat

end

end A101345.P7695639533567951324

namespace A101345

/-- `A247426(A000201(n+2)-1)` -/
def P7695639533567951324.Spec : Prop :=
  ∀ n, P7695639533567951324.a n = A101345 (n + 1)

end A101345

/-! ## A101345.P5855912855784771734

`A003258(A026274(n+1))`
-/

namespace A101345.P5855912855784771734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003258 (A026274 (n + 1)).toNat

end

end A101345.P5855912855784771734

namespace A101345

/-- `A003258(A026274(n+1))` -/
def P5855912855784771734.Spec : Prop :=
  ∀ n, P5855912855784771734.a n = A101345 (n + 1)

end A101345

/-!
# A101346: a(n) = binomial(2^n, n-1).

The programs for A101346, the canonical program `A101346.P1632442445681403035` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101346 has offset 1).

The definition of A101346 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(2^(n+1), n)` (program `A101346.P1632442445681403035`, by `A101346.P1632442445681403035.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A101346.P1632442445681403035

`C(2^(n+1), n)`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101346

/-- `C(2^(n+1), n)` -/
def P1632442445681403035.Spec : Prop :=
  ∀ n, (P1632442445681403035.a n : ℤ) = A101346 (n + 1)

theorem P1632442445681403035.correct : P1632442445681403035.Spec := by
  intro n
  simp only [A101346, Nat.add_sub_cancel]

end A101346

/-! ## A101346.P8455254239640211194

`record[C(A055248(n+1), col(n))]`
-/

namespace A101346.P8455254239640211194
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A055248 (n + 1)).toNat (SequenceMachineLib.triCol n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101346.P8455254239640211194

namespace A101346

/-- `record[C(A055248(n+1), col(n))]` -/
def P8455254239640211194.Spec : Prop :=
  ∀ n, (P8455254239640211194.a n : ℤ) = A101346 (n + 1)

end A101346

/-! ## A101346.P8486043675840161755

`A136501(∑[2*(2*n+1)])`
-/

namespace A101346.P8486043675840161755
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136501 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A101346.P8486043675840161755

namespace A101346

/-- `A136501(∑[2*(2*n+1)])` -/
def P8486043675840161755.Spec : Prop :=
  ∀ n, P8486043675840161755.a n = A101346 (n + 1)

end A101346

/-! ## A101346.P7402665889213794880

`A136505(n+1)-A014070(n+1)`
-/

namespace A101346.P7402665889213794880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136505 (n + 1) - A014070 (n + 1)

end

end A101346.P7402665889213794880

namespace A101346

/-- `A136505(n+1)-A014070(n+1)` -/
def P7402665889213794880.Spec : Prop :=
  ∀ n, P7402665889213794880.a n = A101346 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7402665889213794880.correct : P7402665889213794880.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101346] [A101346.P7402665889213794880.a, A101346.P1632442445681403035.a] [A014070, A014070.P14941075198158148012.a, A136505, A136505.P12006293940165409054.a]

end A101346

/-! ## A101346.P5978964603808117273

`A345135(2^(n+1)+n)`
-/

namespace A101346.P5978964603808117273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345135 (2 ^ (n + 1) + n)

end

end A101346.P5978964603808117273

namespace A101346

/-- `A345135(2^(n+1)+n)` -/
def P5978964603808117273.Spec : Prop :=
  ∀ n, P5978964603808117273.a n = A101346 (n + 1)

end A101346

/-!
# A101348: Arises from a particular cyclic transformation of the floretion - .5'i - .5i' - .5'ij' - .5'ik' + .5'ji' + .5'ki'.

The programs for A101348, the canonical program `A101348.P11946240456356224351` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101348 has offset 0).

The definition of A101348 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A101348.P3344567341686297486

`ogf((x+x^3-x^4-2x^5+2x^6-x^7+2x^8-x^9+x^10)/(1-x-x^3+x^4+2x^6-2x^7-2x^9+2x^10+x^12-x^13-x^15+x^16))`
-/

namespace A101348.P3344567341686297486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, 1, -1, -2, 2, -1, 2, -1, 1] [1, -1, 0, -1, 1, 0, 2, -2, 0, -2, 2, 0, 1, -1, 0, -1, 1] n

end

end A101348.P3344567341686297486

namespace A101348

/-- `ogf((x+x^3-x^4-2x^5+2x^6-x^7+2x^8-x^9+x^10)/(1-x-x^3+x^4+2x^6-2x^7-2x^9+2x^10+x^12-x^13-x^15+x^16))` -/
def P3344567341686297486.Spec : Prop :=
  ∀ n, P3344567341686297486.a n = A101348 n

end A101348

/-! ## A101348.P4735370494289868941

`(floor(n/3)+1)*A000035(ceil(xor(1, n+1)/6))`
-/

namespace A101348.P4735370494289868941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (⌊(n : ℚ) / 3⌋ + 1) * A000035 ⌈(Nat.xor 1 (n + 1) : ℚ) / 6⌉.toNat

end

end A101348.P4735370494289868941

namespace A101348

/-- `(floor(n/3)+1)*A000035(ceil(xor(1, n+1)/6))` -/
def P4735370494289868941.Spec : Prop :=
  ∀ n, P4735370494289868941.a n = A101348 n

end A101348

/-! ## A101348.P11946240456356224351

`Δ[A001399(n)]%2*A008620(n)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A101348

/-- `Δ[A001399(n)]%2*A008620(n)` -/
def P11946240456356224351.Spec : Prop :=
  ∀ n, P11946240456356224351.a n = A101348 n

theorem P11946240456356224351.correct : P11946240456356224351.Spec := by
  intro n
  simp only [A101348]

end A101348

/-! ## A101348.P2591422030585633166

`A063197(n+1)%2*A008620(n)`
-/

namespace A101348.P2591422030585633166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A063197 (n + 1)) 2 * A008620 n

end

end A101348.P2591422030585633166

namespace A101348

/-- `A063197(n+1)%2*A008620(n)` -/
def P2591422030585633166.Spec : Prop :=
  ∀ n, P2591422030585633166.a n = A101348 n

end A101348

/-! ## A101348.P14687484302393498096

`A063204(n+1)%2*A008620(n)`
-/

namespace A101348.P14687484302393498096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A063204 (n + 1)) 2 * A008620 n

end

end A101348.P14687484302393498096

namespace A101348

/-- `A063204(n+1)%2*A008620(n)` -/
def P14687484302393498096.Spec : Prop :=
  ∀ n, P14687484302393498096.a n = A101348 n

end A101348

/-! ## A101348.P16806385409858775052

`A092353(n+1)%2*A008620(n)`
-/

namespace A101348.P16806385409858775052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A092353 (n + 1)) 2 * A008620 n

end

end A101348.P16806385409858775052

namespace A101348

/-- `A092353(n+1)%2*A008620(n)` -/
def P16806385409858775052.Spec : Prop :=
  ∀ n, P16806385409858775052.a n = A101348 n

end A101348

/-! ## A101348.P12488055281496579323

`lcm(∑[char[3*n]], A112690(n+2))`
-/

namespace A101348.P12488055281496579323
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (A112690 (n + 2))

end

end A101348.P12488055281496579323

namespace A101348

/-- `lcm(∑[char[3*n]], A112690(n+2))` -/
def P12488055281496579323.Spec : Prop :=
  ∀ n, (P12488055281496579323.a n : ℤ) = A101348 n

end A101348

/-! ## A101348.P11981831765961436614

`and(1, A103221(n+1))*A103221(2*n)`
-/

namespace A101348.P11981831765961436614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A103221 (n + 1)) * A103221 (2 * n)

end

end A101348.P11981831765961436614

namespace A101348

/-- `and(1, A103221(n+1))*A103221(2*n)` -/
def P11981831765961436614.Spec : Prop :=
  ∀ n, P11981831765961436614.a n = A101348 n

end A101348

/-! ## A101348.P9358514414260147849

`A000035(A103221(n+1))*A103221(2*n)`
-/

namespace A101348.P9358514414260147849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A103221 (n + 1)).toNat * A103221 (2 * n)

end

end A101348.P9358514414260147849

namespace A101348

/-- `A000035(A103221(n+1))*A103221(2*n)` -/
def P9358514414260147849.Spec : Prop :=
  ∀ n, P9358514414260147849.a n = A101348 n

end A101348

/-! ## A101348.P12115672712888064046

`ceil(xor(1, n+1)/6)%2*A011960(2*n+3)`
-/

namespace A101348.P12115672712888064046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌈(Nat.xor 1 (n + 1) : ℚ) / 6⌉ 2 * A011960 (2 * n + 3)

end

end A101348.P12115672712888064046

namespace A101348

/-- `ceil(xor(1, n+1)/6)%2*A011960(2*n+3)` -/
def P12115672712888064046.Spec : Prop :=
  ∀ n, P12115672712888064046.a n = A101348 n

end A101348

/-! ## A101348.P15348949020388104287

`A028289(2*(n+1))%2*A008620(n)`
-/

namespace A101348.P15348949020388104287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A028289 (2 * (n + 1))) 2 * A008620 n

end

end A101348.P15348949020388104287

namespace A101348

/-- `A028289(2*(n+1))%2*A008620(n)` -/
def P15348949020388104287.Spec : Prop :=
  ∀ n, P15348949020388104287.a n = A101348 n

end A101348

/-! ## A101348.P2431192134173480224

`lcm(Δ[A291984(2*n+1)], A291983(2*n+1))`
-/

namespace A101348.P2431192134173480224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291984 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (f1 (n + 1) - f1 n) (A291983 (2 * n + 1))

end

end A101348.P2431192134173480224

namespace A101348

/-- `lcm(Δ[A291984(2*n+1)], A291983(2*n+1))` -/
def P2431192134173480224.Spec : Prop :=
  ∀ n, (P2431192134173480224.a n : ℤ) = A101348 n

end A101348

/-! ## A101348.P13564432091873340257

`∑[char[3*n]]*A000035(A033183(6*(n+1)))`
-/

namespace A101348.P13564432091873340257
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A000035 (A033183 (6 * (n + 1))).toNat

end

end A101348.P13564432091873340257

namespace A101348

/-- `∑[char[3*n]]*A000035(A033183(6*(n+1)))` -/
def P13564432091873340257.Spec : Prop :=
  ∀ n, P13564432091873340257.a n = A101348 n

end A101348

/-! ## A101348.P2417536214996921893

`A008620(n)*A131735(A052938(n)²)`
-/

namespace A101348.P2417536214996921893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 n * A131735 (A052938 n ^ 2).toNat

end

end A101348.P2417536214996921893

namespace A101348

/-- `A008620(n)*A131735(A052938(n)²)` -/
def P2417536214996921893.Spec : Prop :=
  ∀ n, P2417536214996921893.a n = A101348 n

end A101348

/-! ## A101348.P17877763681663493218

`A008620(n)*A131532(A052905(n))`
-/

namespace A101348.P17877763681663493218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 n * A131532 (A052905 n).toNat

end

end A101348.P17877763681663493218

namespace A101348

/-- `A008620(n)*A131532(A052905(n))` -/
def P17877763681663493218.Spec : Prop :=
  ∀ n, P17877763681663493218.a n = A101348 n

end A101348

/-!
# A101349: Numbers of cubes between prime(n) and prime(n+1).

The programs for A101349, the canonical program `A101349.P933140769858785562` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101349 has offset 1).

The definition of A101349 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A101349.P17738046509933593287

`floor((A000040(n+2)-1)^(1/3))-floor(A000040(n+1)^(1/3))`
-/

namespace A101349.P17738046509933593287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000040 (n + 2) - 1 : ℝ) ^ ((1 : ℚ) / 3 : ℝ)⌋ - ⌊(A000040 (n + 1) : ℝ) ^ ((1 : ℚ) / 3 : ℝ)⌋

end

end A101349.P17738046509933593287

namespace A101349

/-- `floor((A000040(n+2)-1)^(1/3))-floor(A000040(n+1)^(1/3))` -/
def P17738046509933593287.Spec : Prop :=
  ∀ n, P17738046509933593287.a n = A101349 (n + 1)

end A101349

/-! ## A101349.P933140769858785562

`A048766(A000040(n+2)-1)-A048766(A000040(n+1))`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A101349

/-- `A048766(A000040(n+2)-1)-A048766(A000040(n+1))` -/
def P933140769858785562.Spec : Prop :=
  ∀ n, P933140769858785562.a n = A101349 (n + 1)

theorem P933140769858785562.correct : P933140769858785562.Spec := by
  intro n
  simp only [A101349, Nat.add_sub_cancel]

end A101349

/-! ## A101349.P12232971852003228282

`char[∑[A060199(n)]-1]`
-/

namespace A101349.P12232971852003228282
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060199 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A101349.P12232971852003228282

namespace A101349

/-- `char[∑[A060199(n)]-1]` -/
def P12232971852003228282.Spec : Prop :=
  ∀ n, (P12232971852003228282.a n : ℤ) = A101349 (n + 1)

end A101349

/-! ## A101349.P2053025049980369656

`Δ[fp[A038098(n+1)]]`
-/

namespace A101349.P2053025049980369656
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038098 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A101349.P2053025049980369656

namespace A101349

/-- `Δ[fp[A038098(n+1)]]` -/
def P2053025049980369656.Spec : Prop :=
  ∀ n, P2053025049980369656.a n = A101349 (n + 1)

end A101349

/-! ## A101349.P17757614847590360386

`Δ[A263846(n+1)]`
-/

namespace A101349.P17757614847590360386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263846 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A101349.P17757614847590360386

namespace A101349

/-- `Δ[A263846(n+1)]` -/
def P17757614847590360386.Spec : Prop :=
  ∀ n, P17757614847590360386.a n = A101349 (n + 1)

end A101349

/-! ## A101349.P15399011527041035830

`Δ[floor(root(A000040(n+1), 3))]`
-/

namespace A101349.P15399011527041035830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000040 (n + 1) : ℝ) ^ (1 / (3 : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A101349.P15399011527041035830

namespace A101349

/-- `Δ[floor(root(A000040(n+1), 3))]` -/
def P15399011527041035830.Spec : Prop :=
  ∀ n, P15399011527041035830.a n = A101349 (n + 1)

end A101349

/-! ## A101349.P7987132793624636061

`Δ[floor(root(A006093(n+1), 3))]`
-/

namespace A101349.P7987132793624636061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A006093 (n + 1) : ℝ) ^ (1 / (3 : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A101349.P7987132793624636061

namespace A101349

/-- `Δ[floor(root(A006093(n+1), 3))]` -/
def P7987132793624636061.Spec : Prop :=
  ∀ n, P7987132793624636061.a n = A101349 (n + 1)

end A101349

/-! ## A101349.P14554833286159563414

`Δ[floor(root(A001248(n+1), 6))]`
-/

namespace A101349.P14554833286159563414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A001248 (n + 1) : ℝ) ^ (1 / (6 : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A101349.P14554833286159563414

namespace A101349

/-- `Δ[floor(root(A001248(n+1), 6))]` -/
def P14554833286159563414.Spec : Prop :=
  ∀ n, P14554833286159563414.a n = A101349 (n + 1)

end A101349

/-! ## A101349.P13118666736921252481

`Δ[ceil(root(A000040(4/2+n-1), 3))]`
-/

namespace A101349.P13118666736921252481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A000040 (SequenceMachineLib.roundAway ((4 : ℚ) / 2 + ((n : ℤ) - 1 : ℚ))).toNat : ℝ) ^ (1 / (3 : ℝ))⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A101349.P13118666736921252481

namespace A101349

/-- `Δ[ceil(root(A000040(4/2+n-1), 3))]` -/
def P13118666736921252481.Spec : Prop :=
  ∀ n, P13118666736921252481.a n = A101349 (n + 1)

end A101349

/-! ## A101349.P16875412755246865431

`A263846(n+2)-A263846(n+1)`
-/

namespace A101349.P16875412755246865431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263846 (n + 2) - A263846 (n + 1)

end

end A101349.P16875412755246865431

namespace A101349

/-- `A263846(n+2)-A263846(n+1)` -/
def P16875412755246865431.Spec : Prop :=
  ∀ n, P16875412755246865431.a n = A101349 (n + 1)

end A101349

/-! ## A101349.P4689644932391004494

`Δ[floor(root(p?[xor(1, n)], 3))]`
-/

namespace A101349.P4689644932391004494
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℝ) ^ (1 / (3 : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A101349.P4689644932391004494

namespace A101349

/-- `Δ[floor(root(p?[xor(1, n)], 3))]` -/
def P4689644932391004494.Spec : Prop :=
  ∀ n, P4689644932391004494.a n = A101349 (n + 1)

end A101349

/-! ## A101349.P6108385910026657047

`char[A000720((n+1)^3)-1]`
-/

namespace A101349.P6108385910026657047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 ((n + 1) ^ 3) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A101349.P6108385910026657047

namespace A101349

/-- `char[A000720((n+1)^3)-1]` -/
def P6108385910026657047.Spec : Prop :=
  ∀ n, (P6108385910026657047.a n : ℤ) = A101349 (n + 1)

end A101349

/-! ## A101349.P7339435361473560082

`Δ[A048766(A000040(n+1))]`
-/

namespace A101349.P7339435361473560082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A000040 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A101349.P7339435361473560082

namespace A101349

/-- `Δ[A048766(A000040(n+1))]` -/
def P7339435361473560082.Spec : Prop :=
  ∀ n, P7339435361473560082.a n = A101349 (n + 1)

end A101349

/-! ## A101349.P1306118329249163455

`Δ[A048766(A006093(n+1))]`
-/

namespace A101349.P1306118329249163455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A006093 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A101349.P1306118329249163455

namespace A101349

/-- `Δ[A048766(A006093(n+1))]` -/
def P1306118329249163455.Spec : Prop :=
  ∀ n, P1306118329249163455.a n = A101349 (n + 1)

end A101349

/-! ## A101349.P2802530468428471447

`Δ[A048766(A014686(n+1))]`
-/

namespace A101349.P2802530468428471447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A014686 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A101349.P2802530468428471447

namespace A101349

/-- `Δ[A048766(A014686(n+1))]` -/
def P2802530468428471447.Spec : Prop :=
  ∀ n, P2802530468428471447.a n = A101349 (n + 1)

end A101349

/-! ## A101349.P10458427761202426585

`Δ[A048766(A039915(n+1))]`
-/

namespace A101349.P10458427761202426585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A039915 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A101349.P10458427761202426585

namespace A101349

/-- `Δ[A048766(A039915(n+1))]` -/
def P10458427761202426585.Spec : Prop :=
  ∀ n, P10458427761202426585.a n = A101349 (n + 1)

end A101349

/-! ## A101349.P16220535345406809994

`char[A033270((n+2)^3)]`
-/

namespace A101349.P16220535345406809994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033270 ((n + 2) ^ 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A101349.P16220535345406809994

namespace A101349

/-- `char[A033270((n+2)^3)]` -/
def P16220535345406809994.Spec : Prop :=
  ∀ n, (P16220535345406809994.a n : ℤ) = A101349 (n + 1)

end A101349

/-! ## A101349.P4625269779502996237

`Δ[A104147(n)]`
-/

namespace A101349.P4625269779502996237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104147 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A101349.P4625269779502996237

namespace A101349

/-- `Δ[A104147(n)]` -/
def P4625269779502996237.Spec : Prop :=
  ∀ n, P4625269779502996237.a n = A101349 (n + 1)

end A101349

/-! ## A101349.P13915953381658120201

`A001222(ceil(ratio[A104147(n)]))`
-/

namespace A101349.P13915953381658120201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104147 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 ⌈(f1 (n + 1) : ℚ) / (f1 n : ℚ)⌉.toNat

end

end A101349.P13915953381658120201

namespace A101349

/-- `A001222(ceil(ratio[A104147(n)]))` -/
def P13915953381658120201.Spec : Prop :=
  ∀ n, P13915953381658120201.a n = A101349 (n + 1)

end A101349

/-! ## A101349.P15501895090260863200

`A104147(n+1)-A104147(n)`
-/

namespace A101349.P15501895090260863200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104147 (n + 1) - A104147 n

end

end A101349.P15501895090260863200

namespace A101349

/-- `A104147(n+1)-A104147(n)` -/
def P15501895090260863200.Spec : Prop :=
  ∀ n, P15501895090260863200.a n = A101349 (n + 1)

end A101349

/-!
# A101351: a(n) = 2^n-1 + Fibonacci(n).

The programs for A101351, the canonical program `A101351.P5049263771825807542` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101351 has offset 1).

The definition of A101351 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^(n+1)-1+A000045(n+1)` (program `A101351.P5049263771825807542`, by `A101351.P5049263771825807542.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A101351.P6596756901450621976

`ogf((2-4x+x^2)/(1-4x+4x^2+x^3-2x^4))`
-/

namespace A101351.P6596756901450621976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -4, 1] [1, -4, 4, 1, -2] n

end

end A101351.P6596756901450621976

namespace A101351

/-- `ogf((2-4x+x^2)/(1-4x+4x^2+x^3-2x^4))` -/
def P6596756901450621976.Spec : Prop :=
  ∀ n, P6596756901450621976.a n = A101351 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6596756901450621976.correct : P6596756901450621976.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101351] [A101351.P6596756901450621976.a, A101351.P5049263771825807542.a] [A000045, A000045.P11838749114346432762.a]

end A101351

/-! ## A101351.P5049263771825807542

`2^(n+1)-1+A000045(n+1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A101351

/-- `2^(n+1)-1+A000045(n+1)` -/
def P5049263771825807542.Spec : Prop :=
  ∀ n, P5049263771825807542.a n = A101351 (n + 1)

theorem P5049263771825807542.correct : P5049263771825807542.Spec := by
  intro n
  simp only [A101351, Nat.add_sub_cancel]

end A101351

/-! ## A101351.P7271349714224022844

`4*a(n-1)-4*a(n-2)-a(n-3)+2*a(n-4)` with `a(0)=2, a(1)=4, a(2)=9, a(3)=18`
-/

namespace A101351.P7271349714224022844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4, 9, 18] fun n a =>
  4 * a (n - 1) - 4 * a (n - 2) - a (n - 3) + 2 * a (n - 4)

end

end A101351.P7271349714224022844

namespace A101351

/-- `4*a(n-1)-4*a(n-2)-a(n-3)+2*a(n-4)` -/
def P7271349714224022844.Spec : Prop :=
  ∀ n, P7271349714224022844.a n = A101351 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7271349714224022844.correct : P7271349714224022844.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101351] [A101351.P7271349714224022844.a, A101351.P5049263771825807542.a] [A000045, A000045.P11838749114346432762.a]

end A101351

/-! ## A101351.P866533763500982688

`((1+sqrt(5))^(n+1)-(1-sqrt(5))^(n+1))/(2^(n+1)*sqrt(5))+2^(n+1)-1`
-/

namespace A101351.P866533763500982688
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((1 + Real.sqrt (5 : ℝ)) ^ (n + 1) - (1 - Real.sqrt (5 : ℝ)) ^ (n + 1)) / ((2 ^ (n + 1) : ℝ) * Real.sqrt (5 : ℝ)) + (2 ^ (n + 1) : ℝ) - 1

end

end A101351.P866533763500982688

namespace A101351

/-- `((1+sqrt(5))^(n+1)-(1-sqrt(5))^(n+1))/(2^(n+1)*sqrt(5))+2^(n+1)-1` -/
def P866533763500982688.Spec : Prop :=
  ∀ n, P866533763500982688.a n = (A101351 (n + 1) : ℝ)

end A101351

/-! ## A101351.P12669600659216218750

`∑[ogf((2-4x+x^2)/(1-3x+x^2+2x^3))]`
-/

namespace A101351.P12669600659216218750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -4, 1] [1, -3, 1, 2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101351.P12669600659216218750

namespace A101351

/-- `∑[ogf((2-4x+x^2)/(1-3x+x^2+2x^3))]` -/
def P12669600659216218750.Spec : Prop :=
  ∀ n, P12669600659216218750.a n = A101351 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12669600659216218750.correct : P12669600659216218750.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101351] [A101351.P12669600659216218750.f1, A101351.P12669600659216218750.a, A101351.P5049263771825807542.a] [A000045, A000045.P11838749114346432762.a]

end A101351

/-! ## A101351.P16526526908410234976

`∑[Δ[A000045(n)]+2^n]`
-/

namespace A101351.P16526526908410234976
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + (2 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101351.P16526526908410234976

namespace A101351

/-- `∑[Δ[A000045(n)]+2^n]` -/
def P16526526908410234976.Spec : Prop :=
  ∀ n, P16526526908410234976.a n = A101351 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16526526908410234976.correct : P16526526908410234976.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101351] [A101351.P16526526908410234976.f2, A101351.P16526526908410234976.f1, A101351.P16526526908410234976.a, A101351.P5049263771825807542.a] [A000045, A000045.P11838749114346432762.a]

end A101351

/-! ## A101351.P7325452592291498090

`∑[A027934(n)+A000032(n)]`
-/

namespace A101351.P7325452592291498090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027934 n + A000032 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101351.P7325452592291498090

namespace A101351

/-- `∑[A027934(n)+A000032(n)]` -/
def P7325452592291498090.Spec : Prop :=
  ∀ n, P7325452592291498090.a n = A101351 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7325452592291498090.correct : P7325452592291498090.Spec := by
  sequence_tactic Tactics.window7_closers_references [A101351] [A101351.P7325452592291498090.f1, A101351.P7325452592291498090.a, A101351.P5049263771825807542.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A027934, A027934.P16798785412658734534.a]

end A101351

/-! ## A101351.P7759808355187513127

`∑[A212804(n)+∑[A011782(n)]]`
-/

namespace A101351.P7759808355187513127
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101351.P7759808355187513127

namespace A101351

/-- `∑[A212804(n)+∑[A011782(n)]]` -/
def P7759808355187513127.Spec : Prop :=
  ∀ n, P7759808355187513127.a n = A101351 (n + 1)

end A101351

/-! ## A101351.P9405224978782596018

`Δ[A101352(n)]`
-/

namespace A101351.P9405224978782596018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101352 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A101351.P9405224978782596018

namespace A101351

/-- `Δ[A101352(n)]` -/
def P9405224978782596018.Spec : Prop :=
  ∀ n, P9405224978782596018.a n = A101351 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9405224978782596018.correct : P9405224978782596018.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101351] [A101351.P9405224978782596018.f1, A101351.P9405224978782596018.a, A101351.P5049263771825807542.a] [A000045, A000045.P11838749114346432762.a, A101352, A101352.P10892623346305252618.a]

end A101351

/-! ## A101351.P1807668812219413426

`xor(A027934(n), A153893(n))`
-/

namespace A101351.P1807668812219413426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A027934 n) (A153893 n)

end

end A101351.P1807668812219413426

namespace A101351

/-- `xor(A027934(n), A153893(n))` -/
def P1807668812219413426.Spec : Prop :=
  ∀ n, P1807668812219413426.a n = A101351 (n + 1)

end A101351

/-!
# A101352: Partial sums of A101351.

The programs for A101352, the canonical program `A101352.P10892623346305252618` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101352 has offset 0).

The definition of A101352 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A101352.P10892623346305252618

`A000045(n+2)+2^(n+1)-n-3`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A101352

/-- `A000045(n+2)+2^(n+1)-n-3` -/
def P10892623346305252618.Spec : Prop :=
  ∀ n, P10892623346305252618.a n = A101352 n

theorem P10892623346305252618.correct : P10892623346305252618.Spec := by
  intro n
  simp only [A101352]

end A101352

/-! ## A101352.P16599577483540774806

`ogf((2x-4x^2+x^3)/(1-5x+8x^2-3x^3-3x^4+2x^5))`
-/

namespace A101352.P16599577483540774806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -4, 1] [1, -5, 8, -3, -3, 2] n

end

end A101352.P16599577483540774806

namespace A101352

/-- `ogf((2x-4x^2+x^3)/(1-5x+8x^2-3x^3-3x^4+2x^5))` -/
def P16599577483540774806.Spec : Prop :=
  ∀ n, P16599577483540774806.a n = A101352 n

end A101352

/-! ## A101352.P5903269112439424572

`∑[round(ϕ^n/sqrt(5))+2^n-1]`
-/

namespace A101352.P5903269112439424572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.goldenRatio ^ n / Real.sqrt (5 : ℝ)) + ((2 ^ n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101352.P5903269112439424572

namespace A101352

/-- `∑[round(ϕ^n/sqrt(5))+2^n-1]` -/
def P5903269112439424572.Spec : Prop :=
  ∀ n, P5903269112439424572.a n = A101352 n

end A101352

/-! ## A101352.P10543662595786334617

`A101353(n)-(n+1)`
-/

namespace A101352.P10543662595786334617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101353 n - (n + 1 : ℤ)

end

end A101352.P10543662595786334617

namespace A101352

/-- `A101353(n)-(n+1)` -/
def P10543662595786334617.Spec : Prop :=
  ∀ n, P10543662595786334617.a n = A101352 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10543662595786334617.correct : P10543662595786334617.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101352] [A101352.P10543662595786334617.a, A101352.P10892623346305252618.a] [A000045, A000045.P11838749114346432762.a, A101353, A101353.P1735995123571446378.a]

end A101352

/-! ## A101352.P11882106960921852010

`∑[A117591(n)]-(1+n)`
-/

namespace A101352.P11882106960921852010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117591 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (1 + n : ℤ)

end

end A101352.P11882106960921852010

namespace A101352

/-- `∑[A117591(n)]-(1+n)` -/
def P11882106960921852010.Spec : Prop :=
  ∀ n, P11882106960921852010.a n = A101352 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11882106960921852010.correct : P11882106960921852010.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101352] [A101352.P11882106960921852010.f1, A101352.P11882106960921852010.a, A101352.P10892623346305252618.a] [A000045, A000045.P11838749114346432762.a, A117591, A117591.P16275801565193355413.a]

end A101352

/-! ## A101352.P3595830560080860415

`A052956(n+1)-(n+3)`
-/

namespace A101352.P3595830560080860415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052956 (n + 1) - (n + 3 : ℤ)

end

end A101352.P3595830560080860415

namespace A101352

/-- `A052956(n+1)-(n+3)` -/
def P3595830560080860415.Spec : Prop :=
  ∀ n, P3595830560080860415.a n = A101352 n

/-- Found by the tactic `unfold_references`. -/
theorem P3595830560080860415.correct : P3595830560080860415.Spec := by
  intro n
  simp only [A101352, Nat.add_sub_cancel, A101352.P3595830560080860415.a, A101352.P10892623346305252618.a, A000045, A000045.P11838749114346432762.a, A052956, A052956.P1299835803407177782.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A101352

/-! ## A101352.P7160869792703782053

`A000071(n+2)+∑[2^n-1]`
-/

namespace A101352.P7160869792703782053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 2) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101352.P7160869792703782053

namespace A101352

/-- `A000071(n+2)+∑[2^n-1]` -/
def P7160869792703782053.Spec : Prop :=
  ∀ n, P7160869792703782053.a n = A101352 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7160869792703782053.correct : P7160869792703782053.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101352] [A101352.P7160869792703782053.f1, A101352.P7160869792703782053.a, A101352.P10892623346305252618.a] [A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a]

end A101352

/-! ## A101352.P6115769681228526044

`2*a(n-1)+n+1-A000045(n-1)` with `a(0)=0`
-/

namespace A101352.P6115769681228526044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 * a (n - 1) + ((n + 1 : ℤ) - A000045 (n - 1))

end

end A101352.P6115769681228526044

namespace A101352

/-- `2*a(n-1)+n+1-A000045(n-1)` -/
def P6115769681228526044.Spec : Prop :=
  ∀ n, P6115769681228526044.a n = A101352 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6115769681228526044.correct : P6115769681228526044.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101352] [A101352.P6115769681228526044.a, A101352.P10892623346305252618.a] [A000045, A000045.P11838749114346432762.a]

end A101352

/-! ## A101352.P14878941322270173590

`∑[A000045(n)]+∑[A000225(n)]`
-/

namespace A101352.P14878941322270173590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A101352.P14878941322270173590

namespace A101352

/-- `∑[A000045(n)]+∑[A000225(n)]` -/
def P14878941322270173590.Spec : Prop :=
  ∀ n, P14878941322270173590.a n = A101352 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14878941322270173590.correct : P14878941322270173590.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101352] [A101352.P14878941322270173590.f1, A101352.P14878941322270173590.f2, A101352.P14878941322270173590.a, A101352.P10892623346305252618.a] [A000045, A000045.P11838749114346432762.a, A000225, A000225.P6535533121115206393.a]

end A101352

/-! ## A101352.P9069080712282713660

`∑[A155559(n)+A000045(n)]-n`
-/

namespace A101352.P9069080712282713660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155559 n + A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A101352.P9069080712282713660

namespace A101352

/-- `∑[A155559(n)+A000045(n)]-n` -/
def P9069080712282713660.Spec : Prop :=
  ∀ n, P9069080712282713660.a n = A101352 n

end A101352

/-! ## A101352.P12099051718068037595

`A000295(n+1)+A000071(n+2)`
-/

namespace A101352.P12099051718068037595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000295 (n + 1) + A000071 (n + 2)

end

end A101352.P12099051718068037595

namespace A101352

/-- `A000295(n+1)+A000071(n+2)` -/
def P12099051718068037595.Spec : Prop :=
  ∀ n, P12099051718068037595.a n = A101352 n

/-- Found by the tactic `unfold_references`. -/
theorem P12099051718068037595.correct : P12099051718068037595.Spec := by
  intro n
  simp only [A101352, Nat.add_sub_cancel, A101352.P12099051718068037595.a, A101352.P10892623346305252618.a, A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a, A000295, A000295.P9955939544913215267.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A101352

/-! ## A101352.P4250148423571909274

`∑[A000079(n)]-∑[1-A000045(n)]`
-/

namespace A101352.P4250148423571909274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ∑ j ∈ Finset.range (n + 1), f2 j

end

end A101352.P4250148423571909274

namespace A101352

/-- `∑[A000079(n)]-∑[1-A000045(n)]` -/
def P4250148423571909274.Spec : Prop :=
  ∀ n, P4250148423571909274.a n = A101352 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4250148423571909274.correct : P4250148423571909274.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101352] [A101352.P4250148423571909274.f1, A101352.P4250148423571909274.f2, A101352.P4250148423571909274.a, A101352.P10892623346305252618.a] [A000045, A000045.P11838749114346432762.a, A000079, A000079.P10855139691139572931.a]

end A101352

/-! ## A101352.P18392193348982646878

`A000325(n+1)+A000071(n+2)-1`
-/

namespace A101352.P18392193348982646878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000325 (n + 1) + (A000071 (n + 2) - 1)

end

end A101352.P18392193348982646878

namespace A101352

/-- `A000325(n+1)+A000071(n+2)-1` -/
def P18392193348982646878.Spec : Prop :=
  ∀ n, P18392193348982646878.a n = A101352 n

/-- Found by the tactic `unfold_references`. -/
theorem P18392193348982646878.correct : P18392193348982646878.Spec := by
  intro n
  simp only [A101352, Nat.add_sub_cancel, A101352.P18392193348982646878.a, A101352.P10892623346305252618.a, A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a, A000325, A000325.P17729744711211405807.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A101352

/-! ## A101352.P16985460549502739818

`∑[A011782(n+1)-1]+∑[A000045(n)]`
-/

namespace A101352.P16985460549502739818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A101352.P16985460549502739818

namespace A101352

/-- `∑[A011782(n+1)-1]+∑[A000045(n)]` -/
def P16985460549502739818.Spec : Prop :=
  ∀ n, P16985460549502739818.a n = A101352 n

end A101352

/-! ## A101352.P12885278046002350100

`A000295(n+1)+A000225(n)-A008466(n)`
-/

namespace A101352.P12885278046002350100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000295 (n + 1) + (A000225 n - A008466 n)

end

end A101352.P12885278046002350100

namespace A101352

/-- `A000295(n+1)+A000225(n)-A008466(n)` -/
def P12885278046002350100.Spec : Prop :=
  ∀ n, P12885278046002350100.a n = A101352 n

/-- Found by the tactic `unfold_references`. -/
theorem P12885278046002350100.correct : P12885278046002350100.Spec := by
  intro n
  simp only [A101352, Nat.add_sub_cancel, A101352.P12885278046002350100.a, A101352.P10892623346305252618.a, A000045, A000045.P11838749114346432762.a, A000225, A000225.P6535533121115206393.a, A000295, A000295.P9955939544913215267.a, A008466, A008466.P13225017953189168160.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A101352

/-! ## A101352.P15790705177604398244

`A228078(n+1)+A001924(n)-A000071(n+2)`
-/

namespace A101352.P15790705177604398244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228078 (n + 1) + (A001924 n - A000071 (n + 2))

end

end A101352.P15790705177604398244

namespace A101352

/-- `A228078(n+1)+A001924(n)-A000071(n+2)` -/
def P15790705177604398244.Spec : Prop :=
  ∀ n, P15790705177604398244.a n = A101352 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P15790705177604398244.correct : P15790705177604398244.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A101352] [A101352.P15790705177604398244.a, A101352.P10892623346305252618.a] [A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a, A001924, A001924.P6748893244149044388.a, A228078, A228078.P6171950031239297971.a]

end A101352

/-! ## A101352.P1962899419132345078

`A095151(n)-A008466(n)`
-/

namespace A101352.P1962899419132345078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095151 n - A008466 n

end

end A101352.P1962899419132345078

namespace A101352

/-- `A095151(n)-A008466(n)` -/
def P1962899419132345078.Spec : Prop :=
  ∀ n, P1962899419132345078.a n = A101352 n

/-- Found by the tactic `unfold_references`. -/
theorem P1962899419132345078.correct : P1962899419132345078.Spec := by
  intro n
  simp only [A101352, Nat.add_sub_cancel, A101352.P1962899419132345078.a, A101352.P10892623346305252618.a, A000045, A000045.P11838749114346432762.a, A008466, A008466.P13225017953189168160.a, A095151, A095151.P5582289539786674554.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A101352

/-! ## A101352.P4365615119568412214

`A000295(n+2)-A027934(n+1)`
-/

namespace A101352.P4365615119568412214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000295 (n + 2) - A027934 (n + 1)

end

end A101352.P4365615119568412214

namespace A101352

/-- `A000295(n+2)-A027934(n+1)` -/
def P4365615119568412214.Spec : Prop :=
  ∀ n, P4365615119568412214.a n = A101352 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4365615119568412214.correct : P4365615119568412214.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101352] [A101352.P4365615119568412214.a, A101352.P10892623346305252618.a] [A000045, A000045.P11838749114346432762.a, A000295, A000295.P9955939544913215267.a, A027934, A027934.P16798785412658734534.a]

end A101352

/-! ## A101352.P16167713450946352479

`∑[∑[∑[A011782(n)]]]-A027934(n+1)`
-/

namespace A101352.P16167713450946352479
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A027934 (n + 1)

end

end A101352.P16167713450946352479

namespace A101352

/-- `∑[∑[∑[A011782(n)]]]-A027934(n+1)` -/
def P16167713450946352479.Spec : Prop :=
  ∀ n, P16167713450946352479.a n = A101352 n

end A101352

/-! ## A101352.P4583588842548336638

`A097813(n+1)-(A027934(n+1)+A000325(n+1))`
-/

namespace A101352.P4583588842548336638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097813 (n + 1) - (A027934 (n + 1) + A000325 (n + 1))

end

end A101352.P4583588842548336638

namespace A101352

/-- `A097813(n+1)-(A027934(n+1)+A000325(n+1))` -/
def P4583588842548336638.Spec : Prop :=
  ∀ n, P4583588842548336638.a n = A101352 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4583588842548336638.correct : P4583588842548336638.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101352] [A101352.P4583588842548336638.a, A101352.P10892623346305252618.a] [A000045, A000045.P11838749114346432762.a, A000325, A000325.P17729744711211405807.a, A027934, A027934.P16798785412658734534.a, A097813, A097813.P9463148433829689973.a]

end A101352

/-!
# A101353: a(n) = Sum_{k=0..n} (2^k + Fibonacci(k)).

The programs for A101353, the canonical program `A101353.P1735995123571446378` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101353 has offset 0).

The definition of A101353 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A101353.P7106552542829996943

`ogf((1-3x^2)/(1-4x+4x^2+x^3-2x^4))`
-/

namespace A101353.P7106552542829996943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -3] [1, -4, 4, 1, -2] n

end

end A101353.P7106552542829996943

namespace A101353

/-- `ogf((1-3x^2)/(1-4x+4x^2+x^3-2x^4))` -/
def P7106552542829996943.Spec : Prop :=
  ∀ n, P7106552542829996943.a n = A101353 n

/-- Found by the tactic `generating_function`. -/
theorem P7106552542829996943.correct : P7106552542829996943.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A101353, Nat.add_sub_cancel, A101353.P7106552542829996943.a, A101353.P1735995123571446378.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A101353

/-! ## A101353.P1735995123571446378

`4*a(n-1)-4*a(n-2)-a(n-3)+2*a(n-4)` with `a(0)=1, a(1)=4, a(2)=9, a(3)=19`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101353

/-- `4*a(n-1)-4*a(n-2)-a(n-3)+2*a(n-4)` -/
def P1735995123571446378.Spec : Prop :=
  ∀ n, P1735995123571446378.a n = A101353 n

theorem P1735995123571446378.correct : P1735995123571446378.Spec := by
  intro n
  simp only [A101353]

end A101353

/-! ## A101353.P12426117305842150568

`∑[ogf((1-3x^2)/(1-3x+x^2+2x^3))]`
-/

namespace A101353.P12426117305842150568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -3] [1, -3, 1, 2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101353.P12426117305842150568

namespace A101353

/-- `∑[ogf((1-3x^2)/(1-3x+x^2+2x^3))]` -/
def P12426117305842150568.Spec : Prop :=
  ∀ n, P12426117305842150568.a n = A101353 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12426117305842150568.correct : P12426117305842150568.Spec := by
  sequence_tactic Tactics.keepers_merged [A101353] [A101353.P12426117305842150568.f1, A101353.P12426117305842150568.a, A101353.P1735995123571446378.a] []

end A101353

/-! ## A101353.P15143965209242096986

`∑[A117591(n)]`
-/

namespace A101353.P15143965209242096986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117591 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101353.P15143965209242096986

namespace A101353

/-- `∑[A117591(n)]` -/
def P15143965209242096986.Spec : Prop :=
  ∀ n, P15143965209242096986.a n = A101353 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15143965209242096986.correct : P15143965209242096986.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101353] [A101353.P15143965209242096986.f1, A101353.P15143965209242096986.a, A101353.P1735995123571446378.a] [A117591, A117591.P16275801565193355413.a, A000045, A000045.P11838749114346432762.a]

end A101353

/-! ## A101353.P3799268048877899794

`∑[A401342(n+2)]`
-/

namespace A101353.P3799268048877899794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401342 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101353.P3799268048877899794

namespace A101353

/-- `∑[A401342(n+2)]` -/
def P3799268048877899794.Spec : Prop :=
  ∀ n, P3799268048877899794.a n = A101353 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3799268048877899794.correct : P3799268048877899794.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101353] [A101353.P3799268048877899794.f1, A101353.P3799268048877899794.a, A101353.P1735995123571446378.a] [A401342, A401342.P18093636600124100267.a]

end A101353

/-! ## A101353.P14007546278254246974

`∑[abs(Δ[A052956(n)])]`
-/

namespace A101353.P14007546278254246974
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052956 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101353.P14007546278254246974

namespace A101353

/-- `∑[abs(Δ[A052956(n)])]` -/
def P14007546278254246974.Spec : Prop :=
  ∀ n, P14007546278254246974.a n = A101353 n

end A101353

/-! ## A101353.P5268964211651358450

`A052956(n+1)-2`
-/

namespace A101353.P5268964211651358450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052956 (n + 1) - 2

end

end A101353.P5268964211651358450

namespace A101353

/-- `A052956(n+1)-2` -/
def P5268964211651358450.Spec : Prop :=
  ∀ n, P5268964211651358450.a n = A101353 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5268964211651358450.correct : P5268964211651358450.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101353] [A101353.P5268964211651358450.a, A101353.P1735995123571446378.a] [A052956, A052956.P1299835803407177782.a, A000045, A000045.P11838749114346432762.a]

end A101353

/-! ## A101353.P13997242454301542767

`A101352(n)+1+n`
-/

namespace A101353.P13997242454301542767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101352 n + 1 + (n : ℤ)

end

end A101353.P13997242454301542767

namespace A101353

/-- `A101352(n)+1+n` -/
def P13997242454301542767.Spec : Prop :=
  ∀ n, P13997242454301542767.a n = A101353 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13997242454301542767.correct : P13997242454301542767.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101353] [A101353.P13997242454301542767.a, A101353.P1735995123571446378.a] [A101352, A101352.P10892623346305252618.a, A000045, A000045.P11838749114346432762.a]

end A101353

/-! ## A101353.P12474544335226892813

`∑[A000045(n)+2^n]`
-/

namespace A101353.P12474544335226892813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (2 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101353.P12474544335226892813

namespace A101353

/-- `∑[A000045(n)+2^n]` -/
def P12474544335226892813.Spec : Prop :=
  ∀ n, P12474544335226892813.a n = A101353 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12474544335226892813.correct : P12474544335226892813.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101353] [A101353.P12474544335226892813.f1, A101353.P12474544335226892813.a, A101353.P1735995123571446378.a] [A000045, A000045.P11838749114346432762.a]

end A101353

/-! ## A101353.P8354436855864083957

`2^(n+1)+A000045(n+2)-2`
-/

namespace A101353.P8354436855864083957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) + (A000045 (n + 2) - 2)

end

end A101353.P8354436855864083957

namespace A101353

/-- `2^(n+1)+A000045(n+2)-2` -/
def P8354436855864083957.Spec : Prop :=
  ∀ n, P8354436855864083957.a n = A101353 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8354436855864083957.correct : P8354436855864083957.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101353] [A101353.P8354436855864083957.a, A101353.P1735995123571446378.a] [A000045, A000045.P11838749114346432762.a]

end A101353

/-! ## A101353.P13227625950987025740

`2*(a(n-1)+1)-A000045(n-1)` with `a(0)=1`
-/

namespace A101353.P13227625950987025740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (a (n - 1) + 1) - A000045 (n - 1)

end

end A101353.P13227625950987025740

namespace A101353

/-- `2*(a(n-1)+1)-A000045(n-1)` -/
def P13227625950987025740.Spec : Prop :=
  ∀ n, P13227625950987025740.a n = A101353 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13227625950987025740.correct : P13227625950987025740.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101353] [A101353.P13227625950987025740.a, A101353.P1735995123571446378.a] [A000045, A000045.P11838749114346432762.a]

end A101353

/-! ## A101353.P9393010440244638384

`∑[A000079(n)+A000045(n)]`
-/

namespace A101353.P9393010440244638384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n + A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101353.P9393010440244638384

namespace A101353

/-- `∑[A000079(n)+A000045(n)]` -/
def P9393010440244638384.Spec : Prop :=
  ∀ n, P9393010440244638384.a n = A101353 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9393010440244638384.correct : P9393010440244638384.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101353] [A101353.P9393010440244638384.f1, A101353.P9393010440244638384.a, A101353.P1735995123571446378.a] [A000045, A000045.P11838749114346432762.a, A000079, A000079.P10855139691139572931.a]

end A101353

/-! ## A101353.P15464052581910951547

`A099036(n+1)+A001911(n)`
-/

namespace A101353.P15464052581910951547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099036 (n + 1) + A001911 n

end

end A101353.P15464052581910951547

namespace A101353

/-- `A099036(n+1)+A001911(n)` -/
def P15464052581910951547.Spec : Prop :=
  ∀ n, P15464052581910951547.a n = A101353 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15464052581910951547.correct : P15464052581910951547.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101353] [A101353.P15464052581910951547.a, A101353.P1735995123571446378.a] [A001911, A001911.P2299546665043418976.a, A099036, A099036.P3170140726151309437.a, A000045, A000045.P11838749114346432762.a]

end A101353

/-! ## A101353.P11498721384567018433

`∑[∑[A011782(n)]+A000045(n)]`
-/

namespace A101353.P11498721384567018433
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101353.P11498721384567018433

namespace A101353

/-- `∑[∑[A011782(n)]+A000045(n)]` -/
def P11498721384567018433.Spec : Prop :=
  ∀ n, P11498721384567018433.a n = A101353 n

end A101353

/-! ## A101353.P567847095557489755

`∑[A001611(n)+∑[A131577(n)]]`
-/

namespace A101353.P567847095557489755
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101353.P567847095557489755

namespace A101353

/-- `∑[A001611(n)+∑[A131577(n)]]` -/
def P567847095557489755.Spec : Prop :=
  ∀ n, P567847095557489755.a n = A101353 n

end A101353

/-! ## A101353.P12753672500677858772

`∑[Δ[A000051(n)]+A000045(n)]`
-/

namespace A101353.P12753672500677858772
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101353.P12753672500677858772

namespace A101353

/-- `∑[Δ[A000051(n)]+A000045(n)]` -/
def P12753672500677858772.Spec : Prop :=
  ∀ n, P12753672500677858772.a n = A101353 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12753672500677858772.correct : P12753672500677858772.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101353] [A101353.P12753672500677858772.f2, A101353.P12753672500677858772.f1, A101353.P12753672500677858772.a, A101353.P1735995123571446378.a] [A000045, A000045.P11838749114346432762.a, A000051, A000051.P14067217022188782580.a]

end A101353

/-! ## A101353.P6872976284493362544

`∑[Δ[A000225(n)]+A000045(n)]`
-/

namespace A101353.P6872976284493362544
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101353.P6872976284493362544

namespace A101353

/-- `∑[Δ[A000225(n)]+A000045(n)]` -/
def P6872976284493362544.Spec : Prop :=
  ∀ n, P6872976284493362544.a n = A101353 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6872976284493362544.correct : P6872976284493362544.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101353] [A101353.P6872976284493362544.f2, A101353.P6872976284493362544.f1, A101353.P6872976284493362544.a, A101353.P1735995123571446378.a] [A000045, A000045.P11838749114346432762.a, A000225, A000225.P6535533121115206393.a]

end A101353

/-! ## A101353.P4619153986937822685

`∑[Δ[A168616(n)]+A000045(n)]`
-/

namespace A101353.P4619153986937822685
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168616 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101353.P4619153986937822685

namespace A101353

/-- `∑[Δ[A168616(n)]+A000045(n)]` -/
def P4619153986937822685.Spec : Prop :=
  ∀ n, P4619153986937822685.a n = A101353 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4619153986937822685.correct : P4619153986937822685.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101353] [A101353.P4619153986937822685.f2, A101353.P4619153986937822685.f1, A101353.P4619153986937822685.a, A101353.P1735995123571446378.a] [A000045, A000045.P11838749114346432762.a, A168616, A168616.P12817012548853144141.a]

end A101353

/-! ## A101353.P14754106391302969357

`A000225(n+1)+∑[A000045(n)]`
-/

namespace A101353.P14754106391302969357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101353.P14754106391302969357

namespace A101353

/-- `A000225(n+1)+∑[A000045(n)]` -/
def P14754106391302969357.Spec : Prop :=
  ∀ n, P14754106391302969357.a n = A101353 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14754106391302969357.correct : P14754106391302969357.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101353] [A101353.P14754106391302969357.f1, A101353.P14754106391302969357.a, A101353.P1735995123571446378.a] [A000045, A000045.P11838749114346432762.a, A000225, A000225.P6535533121115206393.a]

end A101353

/-! ## A101353.P17378961897308377638

`∑[A131577(n+1)+A000045(n)]`
-/

namespace A101353.P17378961897308377638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 (n + 1) + A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101353.P17378961897308377638

namespace A101353

/-- `∑[A131577(n+1)+A000045(n)]` -/
def P17378961897308377638.Spec : Prop :=
  ∀ n, P17378961897308377638.a n = A101353 n

end A101353

/-!
# A101354: a(n) = A101254(n) + A098661(n).

The programs for A101354, there is no canonical definition to state claims against.
-/

/-! ## A101354.P17051906315662476069

`A101254(n+1)+A098661(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A101354.P17051906315662476069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101254 (n + 1) + A098661 (n + 1)

end

end A101354.P17051906315662476069

/-! ## A101354.P6621809759067076743

`A098661(n+1)+∑[A101231(n+1)]`
-/

namespace A101354.P6621809759067076743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101231 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098661 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101354.P6621809759067076743

/-! ## A101354.P2990761097496288019

`∑[A101253(n+1)+A101231(n+1)]`
-/

namespace A101354.P2990761097496288019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101253 (n + 1) + A101231 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101354.P2990761097496288019

/-! ## A101354.P1016340753119967631

`A101254(n+1)+∑[A101253(n+1)]`
-/

namespace A101354.P1016340753119967631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101253 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101254 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101354.P1016340753119967631

/-!
# A101356: Binomial( 2*binomial(2*n,n-1),n-1).

The programs for A101356, there is no canonical definition to state claims against.
-/

/-! ## A101356.P3025645968528398155

`C(2*C((1+n)*2, n), n)`
-/

namespace A101356.P3025645968528398155
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * Nat.choose ((1 + n) * 2) n) n

end

end A101356.P3025645968528398155

/-! ## A101356.P13700956452997303379

`C(A162551(n+1), n)`
-/

namespace A101356.P13700956452997303379
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A162551 (n + 1)).toNat n

end

end A101356.P13700956452997303379

/-! ## A101356.P16392020175984352724

`C(2*A001791(n+1), n)`
-/

namespace A101356.P16392020175984352724
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * A001791 (n + 1)).toNat n

end

end A101356.P16392020175984352724

/-! ## A101356.P17746601455627036275

`C(A026023(2*n+1), n)`
-/

namespace A101356.P17746601455627036275
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A026023 (2 * n + 1)).toNat n

end

end A101356.P17746601455627036275

/-!
# A101358: Electron affinity numbers (atomic numbers corresponding to the electron affinity).

The programs for A101358, there is no canonical definition to state claims against.
-/

/-! ## A101358.P18410966715828667193

`comp[A101359(n)]`
-/

namespace A101358.P18410966715828667193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101359 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A101358.P18410966715828667193

/-! ## A101358.P13025218251249013611

`comp[xor(A267418(A122007(n+1)), A267452(n))]`
-/

namespace A101358.P13025218251249013611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A267418 (A122007 (n + 1)).toNat) (A267452 n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A101358.P13025218251249013611

/-! ## A101358.P16082419462282694407

`comp[A077255(2*n+1)-A070939(A007239(n+1))]`
-/

namespace A101358.P16082419462282694407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077255 (2 * n + 1) - A070939 (A007239 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A101358.P16082419462282694407

/-! ## A101358.P7380112611979123638

`∑[A079260(A339319(n+1)+A181937(3*n+4))+1]`
-/

namespace A101358.P7380112611979123638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079260 (A339319 (n + 1) + A181937 (3 * n + 4)).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101358.P7380112611979123638

/-! ## A101358.P14975382716253901785

`∑[2-A005171(n*A212364(n)+1)]`
-/

namespace A101358.P14975382716253901785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A005171 ((n : ℤ) * A212364 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101358.P14975382716253901785

/-!
# A101359: Complement of A101358.

The programs for A101359, there is no canonical definition to state claims against.
-/

/-! ## A101359.P15353652593913724506

`comp[A101358(n)]`
-/

namespace A101359.P15353652593913724506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101358 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A101359.P15353652593913724506

/-! ## A101359.P4996604651171829023

`eq[0, char[A101358(n)]*A252628(n+1)]`
-/

namespace A101359.P4996604651171829023
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101358 n

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f3 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A252628 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A101359.P4996604651171829023

/-! ## A101359.P4544041269591348582

`xor(A267418(A122007(n+1)), A267452(n))`
-/

namespace A101359.P4544041269591348582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A267418 (A122007 (n + 1)).toNat) (A267452 n)

end

end A101359.P4544041269591348582

/-!
# A101360: a(n) = ceiling((3-sqrt(3))*4^(n-3)) + 1.

The programs for A101360, the canonical program `A101360.P15874295695395124527` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101360 has offset 0).

The definition of A101360 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ceil((3-sqrt(3))*4^(n-3))+1` (program `A101360.P15874295695395124527`, by `A101360.P15874295695395124527.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A101360.P15874295695395124527

`ceil((3-sqrt(3))*4^(n-3))+1`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101360

/-- `ceil((3-sqrt(3))*4^(n-3))+1` -/
def P15874295695395124527.Spec : Prop :=
  ∀ n, P15874295695395124527.a n = A101360 n

theorem P15874295695395124527.correct : P15874295695395124527.Spec := by
  intro n
  simp only [A101360]

end A101360

/-! ## A101360.P12818393173504868401

`A094062(A233583(1+n))`
-/

namespace A101360.P12818393173504868401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094062 (A233583 (1 + n)).toNat

end

end A101360.P12818393173504868401

namespace A101360

/-- `A094062(A233583(1+n))` -/
def P12818393173504868401.Spec : Prop :=
  ∀ n, P12818393173504868401.a n = A101360 n

end A101360

/-!
# A101361: a(1) = a(2) = 1; for n > 2, a(n) = Knuth's Fibonacci (or circle) product "a(n-1) o a(n-2)".

The programs for A101361, the canonical program `A101361.P2631680910729705512` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101361 has offset 1).

The definition of A101361 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A101361.P11203729098006711880

`A000045(2*A000045(n+1))`
-/

namespace A101361.P11203729098006711880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * A000045 (n + 1)).toNat

end

end A101361.P11203729098006711880

namespace A101361

/-- `A000045(2*A000045(n+1))` -/
def P11203729098006711880.Spec : Prop :=
  ∀ n, P11203729098006711880.a n = A101361 (n + 1)

end A101361

/-! ## A101361.P2631680910729705512

`(a(n-1)²-a(n-2)²)/a(n-3)` with `a(0)=1, a(1)=1, a(2)=3`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101361

/-- `(a(n-1)²-a(n-2)²)/a(n-3)` -/
def P2631680910729705512.Spec : Prop :=
  ∀ n, P2631680910729705512.a n = (A101361 (n + 1) : ℚ)

end A101361

/-!
# A101362: a(n) = (n+1)*n^4.

The programs for A101362, the canonical program `A101362.P467268516433551878` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101362 has offset 0).

The definition of A101362 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*n^4` (program `A101362.P467268516433551878`, by `A101362.P467268516433551878.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A101362.P467268516433551878

`(n+1)*n^4`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101362

/-- `(n+1)*n^4` -/
def P467268516433551878.Spec : Prop :=
  ∀ n, (P467268516433551878.a n : ℤ) = A101362 n

theorem P467268516433551878.correct : P467268516433551878.Spec := by
  intro n
  simp only [A101362]

end A101362

/-! ## A101362.P18434177021081221497

`ogf((2x+36x^2+66x^3+16x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A101362.P18434177021081221497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 36, 66, 16] [1, -6, 15, -20, 15, -6, 1] n

end

end A101362.P18434177021081221497

namespace A101362

/-- `ogf((2x+36x^2+66x^3+16x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P18434177021081221497.Spec : Prop :=
  ∀ n, P18434177021081221497.a n = A101362 n

/-- Found by the tactic `generating_function`. -/
theorem P18434177021081221497.correct : P18434177021081221497.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A101362, Nat.add_sub_cancel, A101362.P18434177021081221497.a, A101362.P467268516433551878.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A101362

/-! ## A101362.P17499306794616411999

`lcm(1+n, n^4)`
-/

namespace A101362.P17499306794616411999
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (1 + n) (n ^ 4)

end

end A101362.P17499306794616411999

namespace A101362

/-- `lcm(1+n, n^4)` -/
def P17499306794616411999.Spec : Prop :=
  ∀ n, (P17499306794616411999.a n : ℤ) = A101362 n

end A101362

/-! ## A101362.P3930584911158408835

`floor((n+1)/acot(n^4))`
-/

namespace A101362.P3930584911158408835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / SequenceMachineLib.acot (n ^ 4 : ℝ)⌋

end

end A101362.P3930584911158408835

namespace A101362

/-- `floor((n+1)/acot(n^4))` -/
def P3930584911158408835.Spec : Prop :=
  ∀ n, P3930584911158408835.a n = A101362 n

end A101362

/-! ## A101362.P14021169220400812042

`n^4/tan(acot(n+1))`
-/

namespace A101362.P14021169220400812042
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n ^ 4 : ℝ) / Real.tan (SequenceMachineLib.acot (n + 1 : ℝ))

end

end A101362.P14021169220400812042

namespace A101362

/-- `n^4/tan(acot(n+1))` -/
def P14021169220400812042.Spec : Prop :=
  ∀ n, P14021169220400812042.a n = (A101362 n : ℝ)

end A101362

/-! ## A101362.P9010747135042594974

`n^4/cot(atan(n+1))`
-/

namespace A101362.P9010747135042594974
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n ^ 4 : ℝ) / Real.cot (Real.arctan (n + 1 : ℝ))

end

end A101362.P9010747135042594974

namespace A101362

/-- `n^4/cot(atan(n+1))` -/
def P9010747135042594974.Spec : Prop :=
  ∀ n, P9010747135042594974.a n = (A101362 n : ℝ)

end A101362

/-! ## A101362.P11767900881345341796

`and((n+1)*n²², -2)`
-/

namespace A101362.P11767900881345341796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((n + 1) * (n ^ 2) ^ 2 : ℤ) (-2)

end

end A101362.P11767900881345341796

namespace A101362

/-- `and((n+1)*n²², -2)` -/
def P11767900881345341796.Spec : Prop :=
  ∀ n, P11767900881345341796.a n = A101362 n

end A101362

/-! ## A101362.P3021517825602362243

`sqrt(lcm((n+1)², n²²²))`
-/

namespace A101362.P3021517825602362243
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Nat.lcm ((n + 1) ^ 2) (((n ^ 2) ^ 2) ^ 2) : ℝ)

end

end A101362.P3021517825602362243

namespace A101362

/-- `sqrt(lcm((n+1)², n²²²))` -/
def P3021517825602362243.Spec : Prop :=
  ∀ n, P3021517825602362243.a n = (A101362 n : ℝ)

end A101362

/-! ## A101362.P5586344590254230071

`xor(1, (n+1)*n²²+1)`
-/

namespace A101362.P5586344590254230071
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 ((n + 1) * (n ^ 2) ^ 2 + 1)

end

end A101362.P5586344590254230071

namespace A101362

/-- `xor(1, (n+1)*n²²+1)` -/
def P5586344590254230071.Spec : Prop :=
  ∀ n, (P5586344590254230071.a n : ℤ) = A101362 n

end A101362

/-! ## A101362.P17052294502745004883

`∑[lcm(2, Δ[n*(1-n)²²])]`
-/

namespace A101362.P17052294502745004883
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((1 - (n : ℤ)) ^ 2) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (f2 (n + 1) - f2 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101362.P17052294502745004883

namespace A101362

/-- `∑[lcm(2, Δ[n*(1-n)²²])]` -/
def P17052294502745004883.Spec : Prop :=
  ∀ n, (P17052294502745004883.a n : ℤ) = A101362 n

end A101362

/-! ## A101362.P10487614905906682515

`n^4+gcd(n, a(n-1))^5` with `a(0)=0`
-/

namespace A101362.P10487614905906682515
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  n ^ 4 + Nat.gcd n (a (n - 1)) ^ 5

end

end A101362.P10487614905906682515

namespace A101362

/-- `n^4+gcd(n, a(n-1))^5` -/
def P10487614905906682515.Spec : Prop :=
  ∀ n, (P10487614905906682515.a n : ℤ) = A101362 n

end A101362

/-! ## A101362.P9439984266117666398

`C(2, n+3)+(n+1)*n²²`
-/

namespace A101362.P9439984266117666398
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (n + 3) + (n + 1) * (n ^ 2) ^ 2

end

end A101362.P9439984266117666398

namespace A101362

/-- `C(2, n+3)+(n+1)*n²²` -/
def P9439984266117666398.Spec : Prop :=
  ∀ n, (P9439984266117666398.a n : ℤ) = A101362 n

end A101362

/-! ## A101362.P3486886433129031427

`and(1, 2*n)+(n+1)*n²²`
-/

namespace A101362.P3486886433129031427
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (2 * n) + (n + 1) * (n ^ 2) ^ 2

end

end A101362.P3486886433129031427

namespace A101362

/-- `and(1, 2*n)+(n+1)*n²²` -/
def P3486886433129031427.Spec : Prop :=
  ∀ n, (P3486886433129031427.a n : ℤ) = A101362 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P3486886433129031427.correct : P3486886433129031427.Spec := by
  sequence_tactic Tactics.offset_window_closers [A101362] [A101362.P3486886433129031427.a, A101362.P467268516433551878.a] []

end A101362

/-! ## A101362.P16149727708235266523

`n*n²*∑[a(n-1)+2]` with `a(0)=0`
-/

namespace A101362.P16149727708235266523
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A101362.P16149727708235266523

namespace A101362

/-- `n*n²*∑[a(n-1)+2]` -/
def P16149727708235266523.Spec : Prop :=
  ∀ n, (P16149727708235266523.a n : ℤ) = A101362 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16149727708235266523.correct : P16149727708235266523.Spec := by
  sequence_tactic Tactics.keepers_merged [A101362] [A101362.P16149727708235266523.f1, A101362.P16149727708235266523.a, A101362.P467268516433551878.a] []

end A101362

/-! ## A101362.P7911722401726843304

`Δ[a(n-1)+n*(1-n)²²]` with `a(0)=0`
-/

namespace A101362.P7911722401726843304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) + (n : ℤ) * ((1 - (n : ℤ)) ^ 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A101362.P7911722401726843304

namespace A101362

/-- `Δ[a(n-1)+n*(1-n)²²]` -/
def P7911722401726843304.Spec : Prop :=
  ∀ n, P7911722401726843304.a n = A101362 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7911722401726843304.correct : P7911722401726843304.Spec := by
  sequence_tactic Tactics.keepers_merged [A101362] [A101362.P7911722401726843304.f1, A101362.P7911722401726843304.a, A101362.P467268516433551878.a] []

end A101362

/-! ## A101362.P7981107315974702128

`(n+1)*n²²/gcd(2, 2*n+1)`
-/

namespace A101362.P7981107315974702128
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (n ^ 2) ^ 2 : ℚ) / (Nat.gcd 2 (2 * n + 1) : ℚ)

end

end A101362.P7981107315974702128

namespace A101362

/-- `(n+1)*n²²/gcd(2, 2*n+1)` -/
def P7981107315974702128.Spec : Prop :=
  ∀ n, P7981107315974702128.a n = (A101362 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P7981107315974702128.correct : P7981107315974702128.Spec := by
  sequence_tactic Tactics.offset_window_closers [A101362] [A101362.P7981107315974702128.a, A101362.P467268516433551878.a] []

end A101362

/-! ## A101362.P3068219679922651453

`A000583(n)+n^5`
-/

namespace A101362.P3068219679922651453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000583 n + (n ^ 5 : ℤ)

end

end A101362.P3068219679922651453

namespace A101362

/-- `A000583(n)+n^5` -/
def P3068219679922651453.Spec : Prop :=
  ∀ n, P3068219679922651453.a n = A101362 n

/-- Found by the tactic `unfold_references`. -/
theorem P3068219679922651453.correct : P3068219679922651453.Spec := by
  intro n
  simp only [A101362, Nat.add_sub_cancel, A101362.P3068219679922651453.a, A101362.P467268516433551878.a, A000583, A000583.P14547500281748394449.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A101362

/-! ## A101362.P1694528976984935895

`A000584(n)+n²²`
-/

namespace A101362.P1694528976984935895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000584 n + ((n ^ 2) ^ 2 : ℤ)

end

end A101362.P1694528976984935895

namespace A101362

/-- `A000584(n)+n²²` -/
def P1694528976984935895.Spec : Prop :=
  ∀ n, P1694528976984935895.a n = A101362 n

/-- Found by the tactic `unfold_references`. -/
theorem P1694528976984935895.correct : P1694528976984935895.Spec := by
  intro n
  simp only [A101362, Nat.add_sub_cancel, A101362.P1694528976984935895.a, A101362.P467268516433551878.a, A000584, A000584.P5477385692209315495.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A101362

/-! ## A101362.P12320578389768124029

`A011379(n)²/(n+1)`
-/

namespace A101362.P12320578389768124029
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A011379 n ^ 2 : ℚ) / (n + 1 : ℚ)

end

end A101362.P12320578389768124029

namespace A101362

/-- `A011379(n)²/(n+1)` -/
def P12320578389768124029.Spec : Prop :=
  ∀ n, P12320578389768124029.a n = (A101362 n : ℚ)

end A101362

/-! ## A101362.P9070131389920240190

`sqrt(A008454(n))+n²²`
-/

namespace A101362.P9070131389920240190
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008454 n : ℝ) + ((n ^ 2) ^ 2 : ℝ)

end

end A101362.P9070131389920240190

namespace A101362

/-- `sqrt(A008454(n))+n²²` -/
def P9070131389920240190.Spec : Prop :=
  ∀ n, P9070131389920240190.a n = (A101362 n : ℝ)

end A101362

/-!
# A101363: In the interior of a regular 2n-gon with all diagonals drawn, the number of points where exactly three diagonals intersect.

The programs for A101363, there is no canonical definition to state claims against.
-/

/-! ## A101363.P661548507546549113

`A292105(∑[n+3]+3)`
-/

namespace A101363.P661548507546549113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292105 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A101363.P661548507546549113

/-! ## A101363.P8958147086386269600

`A212009(A120940(n))`
-/

namespace A101363.P8958147086386269600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212009 (A120940 n).toNat

end

end A101363.P8958147086386269600

/-!
# A101365: In the interior of a regular n-gon with all diagonals drawn, the number of points where exactly five diagonals intersect.

The programs for A101365, there is no canonical definition to state claims against.
-/

/-! ## A101365.P5588365322629089203

`A008437(A027562(n)/2)`
-/

namespace A101365.P5588365322629089203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008437 (SequenceMachineLib.roundAway ((A027562 n : ℚ) / 2)).toNat

end

end A101365.P5588365322629089203

/-! ## A101365.P13462320664847413447

`A081130(∏{e}[A113224(n), #])`
-/

namespace A101365.P13462320664847413447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113224 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081130 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p)

end

end A101365.P13462320664847413447

/-! ## A101365.P1275890856397857629

`A309954(∑[∑[A137361(n)]])`
-/

namespace A101365.P1275890856397857629
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137361 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309954 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A101365.P1275890856397857629

/-! ## A101365.P16369065468026853418

`A144888(xor(n, floor(n/2)))%A304311(n+1)`
-/

namespace A101365.P16369065468026853418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A144888 (Int.xor (n : ℤ) ⌊(n : ℚ) / 2⌋).toNat) (A304311 (n + 1))

end

end A101365.P16369065468026853418

/-! ## A101365.P9774799337760983297

`A320893(2*(n+1))%A107047(val(n+1, 2))`
-/

namespace A101365.P9774799337760983297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A320893 (2 * (n + 1))) (A107047 (SequenceMachineLib.valuation (n + 1) 2))

end

end A101365.P9774799337760983297

/-!
# A101368: The sequence solves the following problem: find all the pairs (i,j) such that i divides 1+j+j^2 and j divides 1+i+i^2. In fact, the pairs (a(n),a(n+1)), n>0, are all the solutions.

The programs for A101368, the canonical program `A101368.P3241443226039739397` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101368 has offset 1).

The definition of A101368 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A101368.P3241443226039739397

`5*a(n-1)-a(n-2)-1` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101368

/-- `5*a(n-1)-a(n-2)-1` -/
def P3241443226039739397.Spec : Prop :=
  ∀ n, P3241443226039739397.a n = A101368 (n + 1)

theorem P3241443226039739397.correct : P3241443226039739397.Spec := by
  intro n
  simp only [A101368, Nat.add_sub_cancel]

end A101368

/-! ## A101368.P18172751749665922933

`(1+a(n-1)+a(n-1)²)/a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A101368.P18172751749665922933
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  (1 + a (n - 1) + a (n - 1) ^ 2) / a (n - 2)

end

end A101368.P18172751749665922933

namespace A101368

/-- `(1+a(n-1)+a(n-1)²)/a(n-2)` -/
def P18172751749665922933.Spec : Prop :=
  ∀ n, P18172751749665922933.a n = (A101368 (n + 1) : ℚ)

end A101368

/-! ## A101368.P1341633991193897827

`∑[ogf((1-5x+3x^2)/(1-5x+x^2))]`
-/

namespace A101368.P1341633991193897827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -5, 3] [1, -5, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101368.P1341633991193897827

namespace A101368

/-- `∑[ogf((1-5x+3x^2)/(1-5x+x^2))]` -/
def P1341633991193897827.Spec : Prop :=
  ∀ n, P1341633991193897827.a n = A101368 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1341633991193897827.correct : P1341633991193897827.Spec := by
  sequence_tactic Tactics.keepers_merged [A101368] [A101368.P1341633991193897827.f1, A101368.P1341633991193897827.a, A101368.P3241443226039739397.a] []

end A101368

/-! ## A101368.P11013595543479743459

`ogf((1-5x+3x^2)/(1-6x+6x^2-x^3))`
-/

namespace A101368.P11013595543479743459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -5, 3] [1, -6, 6, -1] n

end

end A101368.P11013595543479743459

namespace A101368

/-- `ogf((1-5x+3x^2)/(1-6x+6x^2-x^3))` -/
def P11013595543479743459.Spec : Prop :=
  ∀ n, P11013595543479743459.a n = A101368 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11013595543479743459.correct : P11013595543479743459.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A101368, Nat.add_sub_cancel, A101368.P11013595543479743459.a, A101368.P3241443226039739397.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A101368

/-! ## A101368.P17971370745205019833

`5*a(n-1)-(a(n-2)+1)` with `a(0)=1, a(1)=1`
-/

namespace A101368.P17971370745205019833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  5 * a (n - 1) - (a (n - 2) + 1)

end

end A101368.P17971370745205019833

namespace A101368

/-- `5*a(n-1)-(a(n-2)+1)` -/
def P17971370745205019833.Spec : Prop :=
  ∀ n, P17971370745205019833.a n = A101368 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P17971370745205019833.correct : P17971370745205019833.Spec := by
  intro n
  simp only [A101368, Nat.add_sub_cancel, A101368.P17971370745205019833.a, A101368.P3241443226039739397.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A101368

/-! ## A101368.P7557948217370010385

`lcm(5, a(n-1))-(a(n-2)+1)` with `a(0)=1, a(1)=1`
-/

namespace A101368.P7557948217370010385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (Int.lcm 5 (a (n - 1)) : ℤ) - (a (n - 2) + 1)

end

end A101368.P7557948217370010385

namespace A101368

/-- `lcm(5, a(n-1))-(a(n-2)+1)` -/
def P7557948217370010385.Spec : Prop :=
  ∀ n, P7557948217370010385.a n = A101368 (n + 1)

end A101368

/-! ## A101368.P7139910727975651909

`A002310(n)-∑[A004254(n)]`
-/

namespace A101368.P7139910727975651909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004254 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002310 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101368.P7139910727975651909

namespace A101368

/-- `A002310(n)-∑[A004254(n)]` -/
def P7139910727975651909.Spec : Prop :=
  ∀ n, P7139910727975651909.a n = A101368 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7139910727975651909.correct : P7139910727975651909.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101368] [A101368.P7139910727975651909.f1, A101368.P7139910727975651909.a, A101368.P3241443226039739397.a] [A002310, A002310.P4789822154461070856.a, A004254, A004254.P3368397127393006179.a]

end A101368

/-! ## A101368.P9424427075138853157

`A002320(n)+1-∑[A002310(n)]`
-/

namespace A101368.P9424427075138853157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002310 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002320 n + (1 - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A101368.P9424427075138853157

namespace A101368

/-- `A002320(n)+1-∑[A002310(n)]` -/
def P9424427075138853157.Spec : Prop :=
  ∀ n, P9424427075138853157.a n = A101368 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9424427075138853157.correct : P9424427075138853157.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101368] [A101368.P9424427075138853157.f1, A101368.P9424427075138853157.a, A101368.P3241443226039739397.a] [A002310, A002310.P4789822154461070856.a, A002320, A002320.P8791001297357457200.a]

end A101368

/-! ## A101368.P1688025585051930068

`A217787(A016777(n))-∑[A004254(n)]`
-/

namespace A101368.P1688025585051930068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004254 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217787 (A016777 n).toNat - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101368.P1688025585051930068

namespace A101368

/-- `A217787(A016777(n))-∑[A004254(n)]` -/
def P1688025585051930068.Spec : Prop :=
  ∀ n, P1688025585051930068.a n = A101368 (n + 1)

end A101368

/-! ## A101368.P7270700978383420954

`A002310(n)-∑[A002310(n+1)%A004253(n+1)]`
-/

namespace A101368.P7270700978383420954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002310 (n + 1)) (A004253 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002310 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101368.P7270700978383420954

namespace A101368

/-- `A002310(n)-∑[A002310(n+1)%A004253(n+1)]` -/
def P7270700978383420954.Spec : Prop :=
  ∀ n, P7270700978383420954.a n = A101368 (n + 1)

end A101368

/-!
# A101369: a(2n-1) = the smallest positive integer not occurring earlier in the sequence. a(2n) = the a(2n-1)th smallest positive integer among those not occurring earlier in the sequence.

The programs for A101369, the canonical program `A101369.P7115576714777993508` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101369 has offset 1).

The definition of A101369 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A101369.P7115576714777993508

`A086377(floor(n/2)+1)+A001057(n)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A101369

/-- `A086377(floor(n/2)+1)+A001057(n)` -/
def P7115576714777993508.Spec : Prop :=
  ∀ n, P7115576714777993508.a n = A101369 (n + 1)

theorem P7115576714777993508.correct : P7115576714777993508.Spec := by
  intro n
  simp only [A101369, Nat.add_sub_cancel]

end A101369

/-! ## A101369.P2440701938269257196

`A136119(A008619(n))+Δ[A008794(n)]`
-/

namespace A101369.P2440701938269257196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008794 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136119 (A008619 n).toNat + (f1 (n + 1) - f1 n)

end

end A101369.P2440701938269257196

namespace A101369

/-- `A136119(A008619(n))+Δ[A008794(n)]` -/
def P2440701938269257196.Spec : Prop :=
  ∀ n, P2440701938269257196.a n = A101369 (n + 1)

end A101369

/-! ## A101369.P13297481827919270983

`A136119(A004526(n)+1)+Δ[A008794(n)]`
-/

namespace A101369.P13297481827919270983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008794 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136119 (A004526 n + 1).toNat + (f1 (n + 1) - f1 n)

end

end A101369.P13297481827919270983

namespace A101369

/-- `A136119(A004526(n)+1)+Δ[A008794(n)]` -/
def P13297481827919270983.Spec : Prop :=
  ∀ n, P13297481827919270983.a n = A101369 (n + 1)

end A101369

/-! ## A101369.P3513801171091028595

`fo[A101438(n+1)-1]+1`
-/

namespace A101369.P3513801171091028595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101438 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A101369.P3513801171091028595

namespace A101369

/-- `fo[A101438(n+1)-1]+1` -/
def P3513801171091028595.Spec : Prop :=
  ∀ n, (P3513801171091028595.a n : ℤ) = A101369 (n + 1)

end A101369

/-! ## A101369.P11357164551483727476

`A353592(A114112(n+1))`
-/

namespace A101369.P11357164551483727476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353592 (A114112 (n + 1)).toNat

end

end A101369.P11357164551483727476

namespace A101369

/-- `A353592(A114112(n+1))` -/
def P11357164551483727476.Spec : Prop :=
  ∀ n, P11357164551483727476.a n = A101369 (n + 1)

end A101369

/-!
# A101370: Number of zero-one matrices with n ones and no zero rows or columns.

The programs for A101370, there is no canonical definition to state claims against.
-/

/-! ## A101370.P17509821835125922469

`A312620(round((n+2)^n/3))`
-/

namespace A101370.P17509821835125922469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A312620 (SequenceMachineLib.roundAway (((n + 2) ^ n : ℚ) / 3)).toNat

end

end A101370.P17509821835125922469

/-!
# A101372: Triangle read by rows: T(n,k) is number of leaves at level k in all noncrossing rooted trees on n+1 nodes.

The programs for A101372, there is no canonical definition to state claims against.
-/

/-! ## A101372.P4638160701075941675

`abs(A059268(n)*A124821(n))`
-/

namespace A101372.P4638160701075941675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A059268 n * A124821 n|

end

end A101372.P4638160701075941675

/-! ## A101372.P11286591530872701956

`gcd(A000038(n), A124821(n))*A059268(n)`
-/

namespace A101372.P11286591530872701956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A000038 n) (A124821 n) : ℤ) * A059268 n

end

end A101372.P11286591530872701956

/-! ## A101372.P17624158740258885409

`lcm(A033999(n), A124821(n))*A059268(n)`
-/

namespace A101372.P17624158740258885409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A033999 n) (A124821 n) : ℤ) * A059268 n

end

end A101372.P17624158740258885409

/-! ## A101372.P13563194598195878994

`A059268(n)*A124821(n)*A009531(A099375(n))`
-/

namespace A101372.P13563194598195878994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A124821 n * A009531 (A099375 n).toNat

end

end A101372.P13563194598195878994

/-!
# A101373: a(n) = A063740(A100827(n)).

The programs for A101373, there is no canonical definition to state claims against.
-/

/-! ## A101373.P1184570154637467382

`A063740(A100827(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A101373.P1184570154637467382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063740 (A100827 (n + 1)).toNat

end

end A101373.P1184570154637467382

/-! ## A101373.P5325217343640706762

`record[A063740(n+2)]`
-/

namespace A101373.P5325217343640706762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063740 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101373.P5325217343640706762

/-!
# A101374: a(n) = n*(n^3 - n + 2)/2.

The programs for A101374, the canonical program `A101374.P11484643934356411829` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101374 has offset 0).

The definition of A101374 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(n^3-n+2)/2` (program `A101374.P9337005877945755412`, by `A101374.P9337005877945755412.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A101374.P9337005877945755412

`n*(n^3-n+2)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A101374.P9337005877945755412
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((n ^ 3 : ℤ) - (n : ℤ) + 2) : ℚ) / 2

end

end A101374.P9337005877945755412

namespace A101374

/-- `n*(n^3-n+2)/2` -/
def P9337005877945755412.Spec : Prop :=
  ∀ n, P9337005877945755412.a n = (A101374 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P9337005877945755412.correct : P9337005877945755412.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A101374, Nat.add_sub_cancel, A101374.P9337005877945755412.a, A101374.P11484643934356411829.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A101374, Nat.add_sub_cancel, A101374.P9337005877945755412.a, A101374.P11484643934356411829.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A101374

/-! ## A101374.P16285200519921078002

`ogf((x+3x^2+9x^3-x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A101374.P16285200519921078002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 3, 9, -1] [1, -5, 10, -10, 5, -1] n

end

end A101374.P16285200519921078002

namespace A101374

/-- `ogf((x+3x^2+9x^3-x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P16285200519921078002.Spec : Prop :=
  ∀ n, P16285200519921078002.a n = A101374 n

/-- Found by the tactic `generating_function`. -/
theorem P16285200519921078002.correct : P16285200519921078002.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A101374, Nat.add_sub_cancel, A101374.P16285200519921078002.a, A101374.P11484643934356411829.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A101374

/-! ## A101374.P11484643934356411829

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=0, a(1)=1, a(2)=8, a(3)=39, a(4)=124`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101374

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P11484643934356411829.Spec : Prop :=
  ∀ n, P11484643934356411829.a n = A101374 n

theorem P11484643934356411829.correct : P11484643934356411829.Spec := by
  intro n
  simp only [A101374]

end A101374

/-! ## A101374.P11570917947675732294

`n+C(n², 2)`
-/

namespace A101374.P11570917947675732294
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + Nat.choose (n ^ 2) 2

end

end A101374.P11570917947675732294

namespace A101374

/-- `n+C(n², 2)` -/
def P11570917947675732294.Spec : Prop :=
  ∀ n, (P11570917947675732294.a n : ℤ) = A101374 n

end A101374

/-! ## A101374.P13241373207311487914

`C(n^2, 2)+n`
-/

namespace A101374.P13241373207311487914
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n ^ 2) 2 + n

end

end A101374.P13241373207311487914

namespace A101374

/-- `C(n^2, 2)+n` -/
def P13241373207311487914.Spec : Prop :=
  ∀ n, (P13241373207311487914.a n : ℤ) = A101374 n

end A101374

/-! ## A101374.P7033306720819624536

`n*(∑[3*C(n, 2)]+1)`
-/

namespace A101374.P7033306720819624536
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * Nat.choose n 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A101374.P7033306720819624536

namespace A101374

/-- `n*(∑[3*C(n, 2)]+1)` -/
def P7033306720819624536.Spec : Prop :=
  ∀ n, (P7033306720819624536.a n : ℤ) = A101374 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7033306720819624536.correct : P7033306720819624536.Spec := by
  sequence_tactic Tactics.keepers_merged [A101374] [A101374.P7033306720819624536.f1, A101374.P7033306720819624536.a, A101374.P11484643934356411829.a] []

end A101374

/-! ## A101374.P5833254383090082483

`n*(Δ[C(C(n, 2), 2)]+1)`
-/

namespace A101374.P5833254383090082483
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.choose n 2) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + 1)

end

end A101374.P5833254383090082483

namespace A101374

/-- `n*(Δ[C(C(n, 2), 2)]+1)` -/
def P5833254383090082483.Spec : Prop :=
  ∀ n, P5833254383090082483.a n = A101374 n

end A101374

/-! ## A101374.P14392901794358118034

`2*n-(n-C(n², 2))`
-/

namespace A101374.P14392901794358118034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - ((n : ℤ) - (Nat.choose (n ^ 2) 2 : ℤ))

end

end A101374.P14392901794358118034

namespace A101374

/-- `2*n-(n-C(n², 2))` -/
def P14392901794358118034.Spec : Prop :=
  ∀ n, P14392901794358118034.a n = A101374 n

end A101374

/-! ## A101374.P4123219145946024099

`n*(3*C(n+1, 3)+1)`
-/

namespace A101374.P4123219145946024099
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (3 * Nat.choose (n + 1) 3 + 1)

end

end A101374.P4123219145946024099

namespace A101374

/-- `n*(3*C(n+1, 3)+1)` -/
def P4123219145946024099.Spec : Prop :=
  ∀ n, (P4123219145946024099.a n : ℤ) = A101374 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4123219145946024099.correct : P4123219145946024099.Spec := by
  sequence_tactic Tactics.keepers_merged [A101374] [A101374.P4123219145946024099.a, A101374.P11484643934356411829.a] []

end A101374

/-! ## A101374.P17861214052749856973

`n*∑[∑[a(n-1)+3]]` with `a(0)=1, a(1)=-1, a(2)=3`
-/

namespace A101374.P17861214052749856973
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 3] fun n f2 =>
  f2 (n - 1) + 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A101374.P17861214052749856973

namespace A101374

/-- `n*∑[∑[a(n-1)+3]]` -/
def P17861214052749856973.Spec : Prop :=
  ∀ n, P17861214052749856973.a n = A101374 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17861214052749856973.correct : P17861214052749856973.Spec := by
  sequence_tactic Tactics.keepers_merged [A101374] [A101374.P17861214052749856973.f2, A101374.P17861214052749856973.f1, A101374.P17861214052749856973.a, A101374.P11484643934356411829.a] []

end A101374

/-! ## A101374.P13432789590541989602

`a(n-1)+(2*n+1)*(n-1)²+n` with `a(0)=0`
-/

namespace A101374.P13432789590541989602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (2 * n + 1 : ℤ) * ((n : ℤ) - 1) ^ 2 + (n : ℤ)

end

end A101374.P13432789590541989602

namespace A101374

/-- `a(n-1)+(2*n+1)*(n-1)²+n` -/
def P13432789590541989602.Spec : Prop :=
  ∀ n, P13432789590541989602.a n = A101374 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13432789590541989602.correct : P13432789590541989602.Spec := by
  sequence_tactic Tactics.keepers_merged [A101374] [A101374.P13432789590541989602.a, A101374.P11484643934356411829.a] []

end A101374

/-! ## A101374.P7014652576323025358

`n*A158842(n)`
-/

namespace A101374.P7014652576323025358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A158842 n

end

end A101374.P7014652576323025358

namespace A101374

/-- `n*A158842(n)` -/
def P7014652576323025358.Spec : Prop :=
  ∀ n, P7014652576323025358.a n = A101374 n

end A101374

/-! ## A101374.P5204536065187179017

`n*(A135503(n)+1)`
-/

namespace A101374.P5204536065187179017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A135503 n + 1)

end

end A101374.P5204536065187179017

namespace A101374

/-- `n*(A135503(n)+1)` -/
def P5204536065187179017.Spec : Prop :=
  ∀ n, P5204536065187179017.a n = A101374 n

end A101374

/-! ## A101374.P2413162561848188025

`2*A006011(n)+n`
-/

namespace A101374.P2413162561848188025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006011 n + (n : ℤ)

end

end A101374.P2413162561848188025

namespace A101374

/-- `2*A006011(n)+n` -/
def P2413162561848188025.Spec : Prop :=
  ∀ n, P2413162561848188025.a n = A101374 n

end A101374

/-! ## A101374.P8491128624305943648

`3*A008911(n)+n`
-/

namespace A101374.P8491128624305943648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A008911 n + (n : ℤ)

end

end A101374.P8491128624305943648

namespace A101374

/-- `3*A008911(n)+n` -/
def P8491128624305943648.Spec : Prop :=
  ∀ n, P8491128624305943648.a n = A101374 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P8491128624305943648.correct : P8491128624305943648.Spec := by
  sequence_tactic Tactics.window7_closers_references [A101374] [A101374.P8491128624305943648.a, A101374.P11484643934356411829.a] [A008911, A008911.P13273812959186450040.a]

end A101374

/-! ## A101374.P14935971382953643577

`n*ceil(A061600(n)/2)`
-/

namespace A101374.P14935971382953643577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ⌈(A061600 n : ℚ) / 2⌉

end

end A101374.P14935971382953643577

namespace A101374

/-- `n*ceil(A061600(n)/2)` -/
def P14935971382953643577.Spec : Prop :=
  ∀ n, P14935971382953643577.a n = A101374 n

end A101374

/-! ## A101374.P10607459869385746597

`n*(Δ[A050534(n)]+1)`
-/

namespace A101374.P10607459869385746597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050534 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (f1 (n + 1) - f1 n + 1)

end

end A101374.P10607459869385746597

namespace A101374

/-- `n*(Δ[A050534(n)]+1)` -/
def P10607459869385746597.Spec : Prop :=
  ∀ n, P10607459869385746597.a n = A101374 n

end A101374

/-! ## A101374.P561429204440974248

`n*(A006003(n)+1-n)`
-/

namespace A101374.P561429204440974248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A006003 n + (1 - (n : ℤ)))

end

end A101374.P561429204440974248

namespace A101374

/-- `n*(A006003(n)+1-n)` -/
def P561429204440974248.Spec : Prop :=
  ∀ n, P561429204440974248.a n = A101374 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P561429204440974248.correct : P561429204440974248.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101374] [A101374.P561429204440974248.a, A101374.P11484643934356411829.a] [A006003, A006003.P11212673743670392388.a]

end A101374

/-! ## A101374.P17563949785844377408

`A152015(n)+A117665(n)`
-/

namespace A101374.P17563949785844377408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152015 n + A117665 n

end

end A101374.P17563949785844377408

namespace A101374

/-- `A152015(n)+A117665(n)` -/
def P17563949785844377408.Spec : Prop :=
  ∀ n, P17563949785844377408.a n = A101374 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17563949785844377408.correct : P17563949785844377408.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101374] [A101374.P17563949785844377408.a, A101374.P11484643934356411829.a] [A117665, A117665.P7222544039251111304.a, A152015, A152015.P10693124433547333661.a]

end A101374

/-! ## A101374.P4055028346932518594

`A330700(n)+A006484(n)`
-/

namespace A101374.P4055028346932518594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330700 n + A006484 n

end

end A101374.P4055028346932518594

namespace A101374

/-- `A330700(n)+A006484(n)` -/
def P4055028346932518594.Spec : Prop :=
  ∀ n, P4055028346932518594.a n = A101374 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4055028346932518594.correct : P4055028346932518594.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101374] [A101374.P4055028346932518594.a, A101374.P11484643934356411829.a] [A006484, A006484.P1599834729797112259.a, A330700, A330700.P12653418778755895606.a]

end A101374

/-!
# A101375: a(n) = n*(n+1)*(n^2-2*n+2)/2.

The programs for A101375, the canonical program `A101375.P4129420492349424787` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101375 has offset 0).

The definition of A101375 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A101375.anchor (n : ℕ) : (A101375 n : ℚ) = ((n * (n + 1) : ℤ) * ((n ^ 2 : ℤ) - (2 * n : ℤ) + 2) : ℚ) / 2` in `Proof.A101.A101375`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A101375.P2122396388894940942

`ogf((x+x^2+10x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A101375.P2122396388894940942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 10] [1, -5, 10, -10, 5, -1] n

end

end A101375.P2122396388894940942

namespace A101375

/-- `ogf((x+x^2+10x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P2122396388894940942.Spec : Prop :=
  ∀ n, P2122396388894940942.a n = A101375 n

end A101375

/-! ## A101375.P4129420492349424787

`n*(n+1)*(n²-2*n+2)/2`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101375

/-- `n*(n+1)*(n²-2*n+2)/2` -/
def P4129420492349424787.Spec : Prop :=
  ∀ n, P4129420492349424787.a n = (A101375 n : ℚ)

end A101375

/-! ## A101375.P4164678391762913260

`C(n, 2)*n²+n`
-/

namespace A101375.P4164678391762913260
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 * n ^ 2 + n

end

end A101375.P4164678391762913260

namespace A101375

/-- `C(n, 2)*n²+n` -/
def P4164678391762913260.Spec : Prop :=
  ∀ n, (P4164678391762913260.a n : ℤ) = A101375 n

end A101375

/-! ## A101375.P10976369376671513757

`(1+C(n, 2)*n)*n`
-/

namespace A101375.P10976369376671513757
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + Nat.choose n 2 * n) * n

end

end A101375.P10976369376671513757

namespace A101375

/-- `(1+C(n, 2)*n)*n` -/
def P10976369376671513757.Spec : Prop :=
  ∀ n, (P10976369376671513757.a n : ℤ) = A101375 n

end A101375

/-! ## A101375.P6031345514637200996

`lcm((∑[n]-n)*n+1, n)`
-/

namespace A101375.P6031345514637200996
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ)) * (n : ℤ) + 1) (n : ℤ)

end

end A101375.P6031345514637200996

namespace A101375

/-- `lcm((∑[n]-n)*n+1, n)` -/
def P6031345514637200996.Spec : Prop :=
  ∀ n, (P6031345514637200996.a n : ℤ) = A101375 n

end A101375

/-! ## A101375.P17109826199923012559

`abs(xor((n-1)², -1)*∑[n])`
-/

namespace A101375.P17109826199923012559
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (((n : ℤ) - 1) ^ 2) (-1) * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)|

end

end A101375.P17109826199923012559

namespace A101375

/-- `abs(xor((n-1)², -1)*∑[n])` -/
def P17109826199923012559.Spec : Prop :=
  ∀ n, P17109826199923012559.a n = A101375 n

end A101375

/-! ## A101375.P13721299645813543813

`C(n², 2)-n*∑[n-1]`
-/

namespace A101375.P13721299645813543813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n ^ 2) 2 : ℤ) - (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A101375.P13721299645813543813

namespace A101375

/-- `C(n², 2)-n*∑[n-1]` -/
def P13721299645813543813.Spec : Prop :=
  ∀ n, P13721299645813543813.a n = A101375 n

end A101375

/-! ## A101375.P9375663220405347551

`n*∑[∑[a(n-1)+3]]` with `a(0)=1, a(1)=-1`
-/

namespace A101375.P9375663220405347551
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, -1] fun n f2 =>
  f2 (n - 1) + 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A101375.P9375663220405347551

namespace A101375

/-- `n*∑[∑[a(n-1)+3]]` -/
def P9375663220405347551.Spec : Prop :=
  ∀ n, P9375663220405347551.a n = A101375 n

end A101375

/-! ## A101375.P17803803007877763018

`∑[∑[∑[ogf((x+x^2+10x^3)/(1-2x+x^2))]]]`
-/

namespace A101375.P17803803007877763018
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 10] [1, -2, 1] n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101375.P17803803007877763018

namespace A101375

/-- `∑[∑[∑[ogf((x+x^2+10x^3)/(1-2x+x^2))]]]` -/
def P17803803007877763018.Spec : Prop :=
  ∀ n, P17803803007877763018.a n = A101375 n

end A101375

/-! ## A101375.P11911767438319096093

`(5-∑[a(n-1)-2])*∑[n]` with `a(0)=3`
-/

namespace A101375.P11911767438319096093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) - 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 - ∑ j ∈ Finset.range (n + 1), f1 j) * ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A101375.P11911767438319096093

namespace A101375

/-- `(5-∑[a(n-1)-2])*∑[n]` -/
def P11911767438319096093.Spec : Prop :=
  ∀ n, P11911767438319096093.a n = A101375 n

end A101375

/-! ## A101375.P17141208933886585609

`∑[n]*A160457(n)`
-/

namespace A101375.P17141208933886585609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A160457 n

end

end A101375.P17141208933886585609

namespace A101375

/-- `∑[n]*A160457(n)` -/
def P17141208933886585609.Spec : Prop :=
  ∀ n, P17141208933886585609.a n = A101375 n

end A101375

/-! ## A101375.P13760614109291452871

`A085537(n)/2+n`
-/

namespace A101375.P13760614109291452871
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A085537 n : ℚ) / 2 + (n : ℚ)

end

end A101375.P13760614109291452871

namespace A101375

/-- `A085537(n)/2+n` -/
def P13760614109291452871.Spec : Prop :=
  ∀ n, P13760614109291452871.a n = (A101375 n : ℚ)

end A101375

/-! ## A101375.P12971788141522825060

`n*(A218152(n)-n)`
-/

namespace A101375.P12971788141522825060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A218152 n - (n : ℤ))

end

end A101375.P12971788141522825060

namespace A101375

/-- `n*(A218152(n)-n)` -/
def P12971788141522825060.Spec : Prop :=
  ∀ n, P12971788141522825060.a n = A101375 n

end A101375

/-! ## A101375.P5649302337090990269

`ceil(A101377(n)/(n+1))`
-/

namespace A101375.P5649302337090990269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A101377 n : ℚ) / (n + 1 : ℚ)⌉

end

end A101375.P5649302337090990269

namespace A101375

/-- `ceil(A101377(n)/(n+1))` -/
def P5649302337090990269.Spec : Prop :=
  ∀ n, P5649302337090990269.a n = A101375 n

end A101375

/-! ## A101375.P5427940139971612431

`n²*A161680(n)+n`
-/

namespace A101375.P5427940139971612431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A161680 n + (n : ℤ)

end

end A101375.P5427940139971612431

namespace A101375

/-- `n²*A161680(n)+n` -/
def P5427940139971612431.Spec : Prop :=
  ∀ n, P5427940139971612431.a n = A101375 n

end A101375

/-! ## A101375.P4659396857203877796

`A100855(n)+n-∑[n]`
-/

namespace A101375.P4659396857203877796
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100855 n + ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A101375.P4659396857203877796

namespace A101375

/-- `A100855(n)+n-∑[n]` -/
def P4659396857203877796.Spec : Prop :=
  ∀ n, P4659396857203877796.a n = A101375 n

end A101375

/-! ## A101375.P7982260346988487620

`A321672(n)/(n+1)+n`
-/

namespace A101375.P7982260346988487620
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A321672 n : ℚ) / (n + 1 : ℚ) + (n : ℚ)

end

end A101375.P7982260346988487620

namespace A101375

/-- `A321672(n)/(n+1)+n` -/
def P7982260346988487620.Spec : Prop :=
  ∀ n, P7982260346988487620.a n = (A101375 n : ℚ)

end A101375

/-! ## A101375.P8478676205154449976

`(A000217(n)-n)*n²+n`
-/

namespace A101375.P8478676205154449976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000217 n - (n : ℤ)) * (n ^ 2 : ℤ) + (n : ℤ)

end

end A101375.P8478676205154449976

namespace A101375

/-- `(A000217(n)-n)*n²+n` -/
def P8478676205154449976.Spec : Prop :=
  ∀ n, P8478676205154449976.a n = A101375 n

end A101375

/-! ## A101375.P9543384539661098661

`2/(n+1)*A288962(n+1)`
-/

namespace A101375.P9543384539661098661
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (n + 1 : ℚ) * (A288962 (n + 1) : ℚ)

end

end A101375.P9543384539661098661

namespace A101375

/-- `2/(n+1)*A288962(n+1)` -/
def P9543384539661098661.Spec : Prop :=
  ∀ n, P9543384539661098661.a n = (A101375 n : ℚ)

end A101375

/-! ## A101375.P15283949070036705992

`(n-1)*A000578(n)/2+n`
-/

namespace A101375.P15283949070036705992
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n : ℤ) - 1) * A000578 n : ℚ) / 2 + (n : ℚ)

end

end A101375.P15283949070036705992

namespace A101375

/-- `(n-1)*A000578(n)/2+n` -/
def P15283949070036705992.Spec : Prop :=
  ∀ n, P15283949070036705992.a n = (A101375 n : ℚ)

end A101375

/-!
# A101376: a(n) = n^2*(n^3 - n^2 + n + 1)/2.

The programs for A101376, the canonical program `A101376.P10666075770793963008` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101376 has offset 0).

The definition of A101376 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²*(n^3-n²+n+1)/2` (program `A101376.P10266637315351384810`, by `A101376.P10266637315351384810.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A101376.P10266637315351384810

`n²*(n^3-n²+n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A101376.P10266637315351384810
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) * ((n ^ 3 : ℤ) - (n ^ 2 : ℤ) + (n : ℤ) + 1) : ℚ) / 2

end

end A101376.P10266637315351384810

namespace A101376

/-- `n²*(n^3-n²+n+1)/2` -/
def P10266637315351384810.Spec : Prop :=
  ∀ n, P10266637315351384810.a n = (A101376 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10266637315351384810.correct : P10266637315351384810.Spec := by
  intro n
  simp only [A101376, Nat.add_sub_cancel, A101376.P10266637315351384810.a, A101376.P10666075770793963008.a, A071252, A071252.P13937739183146272210.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A101376

/-! ## A101376.P17755320832436126771

`ogf((x+8x^2+30x^3+20x^4+x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A101376.P17755320832436126771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 8, 30, 20, 1] [1, -6, 15, -20, 15, -6, 1] n

end

end A101376.P17755320832436126771

namespace A101376

/-- `ogf((x+8x^2+30x^3+20x^4+x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P17755320832436126771.Spec : Prop :=
  ∀ n, P17755320832436126771.a n = A101376 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17755320832436126771.correct : P17755320832436126771.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101376] [A101376.P17755320832436126771.a, A101376.P10666075770793963008.a] [A071252, A071252.P13937739183146272210.a]

end A101376

/-! ## A101376.P14156741388808934024

`n*((1+n²)*C(n, 2)+n)`
-/

namespace A101376.P14156741388808934024
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * ((1 + n ^ 2) * Nat.choose n 2 + n)

end

end A101376.P14156741388808934024

namespace A101376

/-- `n*((1+n²)*C(n, 2)+n)` -/
def P14156741388808934024.Spec : Prop :=
  ∀ n, (P14156741388808934024.a n : ℤ) = A101376 n

/-- Found by the tactic `unfold_references`. -/
theorem P14156741388808934024.correct : P14156741388808934024.Spec := by
  intro n
  simp only [A101376, Nat.add_sub_cancel, A101376.P14156741388808934024.a, A101376.P10666075770793963008.a, A071252, A071252.P13937739183146272210.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A101376

/-! ## A101376.P18157018260173766797

`((n*n+1)*C(n, 2)+n)*n`
-/

namespace A101376.P18157018260173766797
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n * n + 1) * Nat.choose n 2 + n) * n

end

end A101376.P18157018260173766797

namespace A101376

/-- `((n*n+1)*C(n, 2)+n)*n` -/
def P18157018260173766797.Spec : Prop :=
  ∀ n, (P18157018260173766797.a n : ℤ) = A101376 n

/-- Found by the tactic `unfold_references`. -/
theorem P18157018260173766797.correct : P18157018260173766797.Spec := by
  intro n
  simp only [A101376, Nat.add_sub_cancel, A101376.P18157018260173766797.a, A101376.P10666075770793963008.a, A071252, A071252.P13937739183146272210.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A101376

/-! ## A101376.P8703016801500901307

`n*A100855(n)`
-/

namespace A101376.P8703016801500901307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A100855 n

end

end A101376.P8703016801500901307

namespace A101376

/-- `n*A100855(n)` -/
def P8703016801500901307.Spec : Prop :=
  ∀ n, P8703016801500901307.a n = A101376 n

/-- Found by the tactic `unfold_references`. -/
theorem P8703016801500901307.correct : P8703016801500901307.Spec := by
  intro n
  simp only [A101376, Nat.add_sub_cancel, A101376.P8703016801500901307.a, A101376.P10666075770793963008.a, A071252, A071252.P13937739183146272210.a, A100855, A100855.P13074682991775852589.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A101376

/-! ## A101376.P10666075770793963008

`n*(A071252(n)+n)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A101376

/-- `n*(A071252(n)+n)` -/
def P10666075770793963008.Spec : Prop :=
  ∀ n, P10666075770793963008.a n = A101376 n

theorem P10666075770793963008.correct : P10666075770793963008.Spec := by
  intro n
  simp only [A101376]

end A101376

/-! ## A101376.P4388522057792441006

`n²+A037250(n)/2`
-/

namespace A101376.P4388522057792441006
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℚ) + (A037250 n : ℚ) / 2

end

end A101376.P4388522057792441006

namespace A101376

/-- `n²+A037250(n)/2` -/
def P4388522057792441006.Spec : Prop :=
  ∀ n, P4388522057792441006.a n = (A101376 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4388522057792441006.correct : P4388522057792441006.Spec := by
  intro n
  simp only [A101376, Nat.add_sub_cancel, A101376.P4388522057792441006.a, A101376.P10666075770793963008.a, A037250, A037250.P16915158763133105816.a, A071252, A071252.P13937739183146272210.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A101376

/-! ## A101376.P12981834931809977513

`(n+1)*A058919(n)-1`
-/

namespace A101376.P12981834931809977513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A058919 n - 1

end

end A101376.P12981834931809977513

namespace A101376

/-- `(n+1)*A058919(n)-1` -/
def P12981834931809977513.Spec : Prop :=
  ∀ n, P12981834931809977513.a n = A101376 n

end A101376

/-! ## A101376.P15500734538815759846

`(n+1)*A212135(n)+n`
-/

namespace A101376.P15500734538815759846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A212135 n + (n : ℤ)

end

end A101376.P15500734538815759846

namespace A101376

/-- `(n+1)*A212135(n)+n` -/
def P15500734538815759846.Spec : Prop :=
  ∀ n, P15500734538815759846.a n = A101376 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15500734538815759846.correct : P15500734538815759846.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101376] [A101376.P15500734538815759846.a, A101376.P10666075770793963008.a] [A071252, A071252.P13937739183146272210.a, A212135, A212135.P13883141854860914440.a]

end A101376

/-! ## A101376.P8768174438561438323

`n*A071237(n)-n²²`
-/

namespace A101376.P8768174438561438323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A071237 n - ((n ^ 2) ^ 2 : ℤ)

end

end A101376.P8768174438561438323

namespace A101376

/-- `n*A071237(n)-n²²` -/
def P8768174438561438323.Spec : Prop :=
  ∀ n, P8768174438561438323.a n = A101376 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8768174438561438323.correct : P8768174438561438323.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101376] [A101376.P8768174438561438323.a, A101376.P10666075770793963008.a] [A071237, A071237.P17628112169901081038.a, A071252, A071252.P13937739183146272210.a]

end A101376

/-! ## A101376.P10075466776962656314

`A100242(n)-A321672(n)`
-/

namespace A101376.P10075466776962656314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100242 n - A321672 n

end

end A101376.P10075466776962656314

namespace A101376

/-- `A100242(n)-A321672(n)` -/
def P10075466776962656314.Spec : Prop :=
  ∀ n, P10075466776962656314.a n = A101376 n

end A101376

/-! ## A101376.P7636694581142541729

`lcm(A100855(n), A129194(n))`
-/

namespace A101376.P7636694581142541729
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A100855 n) (A129194 n)

end

end A101376.P7636694581142541729

namespace A101376

/-- `lcm(A100855(n), A129194(n))` -/
def P7636694581142541729.Spec : Prop :=
  ∀ n, (P7636694581142541729.a n : ℤ) = A101376 n

end A101376

/-! ## A101376.P8118149463349857023

`A282613(n)%(A168178(n)+1)`
-/

namespace A101376.P8118149463349857023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A282613 n) (A168178 n + 1)

end

end A101376.P8118149463349857023

namespace A101376

/-- `A282613(n)%(A168178(n)+1)` -/
def P8118149463349857023.Spec : Prop :=
  ∀ n, P8118149463349857023.a n = A101376 n

end A101376

/-! ## A101376.P6339606971506817797

`A212135(n)+n*A058919(n)`
-/

namespace A101376.P6339606971506817797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212135 n + (n : ℤ) * A058919 n

end

end A101376.P6339606971506817797

namespace A101376

/-- `A212135(n)+n*A058919(n)` -/
def P6339606971506817797.Spec : Prop :=
  ∀ n, P6339606971506817797.a n = A101376 n

end A101376

/-! ## A101376.P8992489589025751205

`A168178(n)-n*A135503(n)`
-/

namespace A101376.P8992489589025751205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168178 n - (n : ℤ) * A135503 n

end

end A101376.P8992489589025751205

namespace A101376

/-- `A168178(n)-n*A135503(n)` -/
def P8992489589025751205.Spec : Prop :=
  ∀ n, P8992489589025751205.a n = A101376 n

end A101376

/-! ## A101376.P17776849341717425645

`n*A163102(n)-A260810(n)`
-/

namespace A101376.P17776849341717425645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A163102 n - A260810 n

end

end A101376.P17776849341717425645

namespace A101376

/-- `n*A163102(n)-A260810(n)` -/
def P17776849341717425645.Spec : Prop :=
  ∀ n, P17776849341717425645.a n = A101376 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17776849341717425645.correct : P17776849341717425645.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101376] [A101376.P17776849341717425645.a, A101376.P10666075770793963008.a] [A071252, A071252.P13937739183146272210.a, A163102, A163102.P18078649972256092389.a, A260810, A260810.P10333916173310944006.a]

end A101376

/-! ## A101376.P1248185743298902572

`n²+A034262(n)*A161680(n)`
-/

namespace A101376.P1248185743298902572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + A034262 n * A161680 n

end

end A101376.P1248185743298902572

namespace A101376

/-- `n²+A034262(n)*A161680(n)` -/
def P1248185743298902572.Spec : Prop :=
  ∀ n, P1248185743298902572.a n = A101376 n

/-- Found by the tactic `unfold_references`. -/
theorem P1248185743298902572.correct : P1248185743298902572.Spec := by
  intro n
  simp only [A101376, Nat.add_sub_cancel, A101376.P1248185743298902572.a, A101376.P10666075770793963008.a, A034262, A034262.P1986901683698587680.a, A071252, A071252.P13937739183146272210.a, A161680, A161680.P17206074215489759881.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A101376

/-! ## A101376.P14350382620448976220

`A101378(n)-n²*A161680(n)`
-/

namespace A101376.P14350382620448976220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101378 n - (n ^ 2 : ℤ) * A161680 n

end

end A101376.P14350382620448976220

namespace A101376

/-- `A101378(n)-n²*A161680(n)` -/
def P14350382620448976220.Spec : Prop :=
  ∀ n, P14350382620448976220.a n = A101376 n

end A101376

/-! ## A101376.P3604659343981926535

`∑[abs(1-n)]*A007531(n+1)+n`
-/

namespace A101376.P3604659343981926535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A007531 (n + 1) + (n : ℤ)

end

end A101376.P3604659343981926535

namespace A101376

/-- `∑[abs(1-n)]*A007531(n+1)+n` -/
def P3604659343981926535.Spec : Prop :=
  ∀ n, P3604659343981926535.a n = A101376 n

end A101376

/-! ## A101376.P14346469306073923725

`(n+1)*A046092(C(n, 2))+n`
-/

namespace A101376.P14346469306073923725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A046092 (Nat.choose n 2) + (n : ℤ)

end

end A101376.P14346469306073923725

namespace A101376

/-- `(n+1)*A046092(C(n, 2))+n` -/
def P14346469306073923725.Spec : Prop :=
  ∀ n, P14346469306073923725.a n = A101376 n

/-- Found by the tactic `unfold_references`. -/
theorem P14346469306073923725.correct : P14346469306073923725.Spec := by
  intro n
  simp only [A101376, Nat.add_sub_cancel, A101376.P14346469306073923725.a, A101376.P10666075770793963008.a, A046092, A046092.P16411658895297056450.a, A071252, A071252.P13937739183146272210.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A101376

/-!
# A101377: a(n) = n^2*(n^3-n+2)/2.

The programs for A101377, the canonical program `A101377.P6537119802636727116` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101377 has offset 0).

The definition of A101377 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A101377.anchor (n : ℕ) : (A101377 n : ℚ) = ((n ^ 2 : ℤ) * ((n ^ 3 : ℤ) - (n : ℤ) + 2) : ℚ) / 2` in `Proof.A101.A101377`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A101377.P6537119802636727116

`n²*(n^3-n+2)/2`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101377

/-- `n²*(n^3-n+2)/2` -/
def P6537119802636727116.Spec : Prop :=
  ∀ n, P6537119802636727116.a n = (A101377 n : ℚ)

end A101377

/-! ## A101377.P5485414559302827363

`ogf((x+10x^2+36x^3+14x^4-x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A101377.P5485414559302827363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 10, 36, 14, -1] [1, -6, 15, -20, 15, -6, 1] n

end

end A101377.P5485414559302827363

namespace A101377

/-- `ogf((x+10x^2+36x^3+14x^4-x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P5485414559302827363.Spec : Prop :=
  ∀ n, P5485414559302827363.a n = A101377 n

end A101377

/-! ## A101377.P17165465024359670778

`n*(n+C(n², 2))`
-/

namespace A101377.P17165465024359670778
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (n + Nat.choose (n ^ 2) 2)

end

end A101377.P17165465024359670778

namespace A101377

/-- `n*(n+C(n², 2))` -/
def P17165465024359670778.Spec : Prop :=
  ∀ n, (P17165465024359670778.a n : ℤ) = A101377 n

end A101377

/-! ## A101377.P12446695054753781372

`(C(n^2, 2)+n)*n`
-/

namespace A101377.P12446695054753781372
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n ^ 2) 2 + n) * n

end

end A101377.P12446695054753781372

namespace A101377

/-- `(C(n^2, 2)+n)*n` -/
def P12446695054753781372.Spec : Prop :=
  ∀ n, (P12446695054753781372.a n : ℤ) = A101377 n

end A101377

/-! ## A101377.P3913153162123813936

`n*(C(n*n, 2)+n)`
-/

namespace A101377.P3913153162123813936
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (Nat.choose (n * n) 2 + n)

end

end A101377.P3913153162123813936

namespace A101377

/-- `n*(C(n*n, 2)+n)` -/
def P3913153162123813936.Spec : Prop :=
  ∀ n, (P3913153162123813936.a n : ℤ) = A101377 n

end A101377

/-! ## A101377.P1134938818998649461

`n*A101374(n)`
-/

namespace A101377.P1134938818998649461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A101374 n

end

end A101377.P1134938818998649461

namespace A101377

/-- `n*A101374(n)` -/
def P1134938818998649461.Spec : Prop :=
  ∀ n, P1134938818998649461.a n = A101377 n

end A101377

/-! ## A101377.P13936873441758532611

`A321672(n)+n²`
-/

namespace A101377.P13936873441758532611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321672 n + (n ^ 2 : ℤ)

end

end A101377.P13936873441758532611

namespace A101377

/-- `A321672(n)+n²` -/
def P13936873441758532611.Spec : Prop :=
  ∀ n, P13936873441758532611.a n = A101377 n

end A101377

/-! ## A101377.P5178594854966779403

`n²*A158842(n)`
-/

namespace A101377.P5178594854966779403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A158842 n

end

end A101377.P5178594854966779403

namespace A101377

/-- `n²*A158842(n)` -/
def P5178594854966779403.Spec : Prop :=
  ∀ n, P5178594854966779403.a n = A101377 n

end A101377

/-! ## A101377.P4100754491551742036

`n²+A133754(n)/2`
-/

namespace A101377.P4100754491551742036
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℚ) + (A133754 n : ℚ) / 2

end

end A101377.P4100754491551742036

namespace A101377

/-- `n²+A133754(n)/2` -/
def P4100754491551742036.Spec : Prop :=
  ∀ n, P4100754491551742036.a n = (A101377 n : ℚ)

end A101377

/-! ## A101377.P7695351183370849128

`2*A288962(n+1)-n`
-/

namespace A101377.P7695351183370849128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A288962 (n + 1) - (n : ℤ)

end

end A101377.P7695351183370849128

namespace A101377

/-- `2*A288962(n+1)-n` -/
def P7695351183370849128.Spec : Prop :=
  ∀ n, P7695351183370849128.a n = A101377 n

end A101377

/-! ## A101377.P9693478109275472323

`(n+1)*A101375(n)-n`
-/

namespace A101377.P9693478109275472323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A101375 n - (n : ℤ)

end

end A101377.P9693478109275472323

namespace A101377

/-- `(n+1)*A101375(n)-n` -/
def P9693478109275472323.Spec : Prop :=
  ∀ n, P9693478109275472323.a n = A101377 n

end A101377

/-! ## A101377.P2931753631373992014

`A168178(n)-A045991(n)`
-/

namespace A101377.P2931753631373992014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168178 n - A045991 n

end

end A101377.P2931753631373992014

namespace A101377

/-- `A168178(n)-A045991(n)` -/
def P2931753631373992014.Spec : Prop :=
  ∀ n, P2931753631373992014.a n = A101377 n

end A101377

/-! ## A101377.P12145801781053023292

`A133071(n)-A321672(n)`
-/

namespace A101377.P12145801781053023292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133071 n - A321672 n

end

end A101377.P12145801781053023292

namespace A101377

/-- `A133071(n)-A321672(n)` -/
def P12145801781053023292.Spec : Prop :=
  ∀ n, P12145801781053023292.a n = A101377 n

end A101377

/-! ## A101377.P9002068982885583460

`n*A037270(n)-A045991(n)`
-/

namespace A101377.P9002068982885583460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A037270 n - A045991 n

end

end A101377.P9002068982885583460

namespace A101377

/-- `n*A037270(n)-A045991(n)` -/
def P9002068982885583460.Spec : Prop :=
  ∀ n, P9002068982885583460.a n = A101377 n

end A101377

/-! ## A101377.P12787215561413835026

`A101378(n)-n*A161680(n)`
-/

namespace A101377.P12787215561413835026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101378 n - (n : ℤ) * A161680 n

end

end A101377.P12787215561413835026

namespace A101377

/-- `A101378(n)-n*A161680(n)` -/
def P12787215561413835026.Spec : Prop :=
  ∀ n, P12787215561413835026.a n = A101377 n

end A101377

/-! ## A101377.P15752997399744866164

`n²+A021003(n)-A006003(n)`
-/

namespace A101377.P15752997399744866164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + (A021003 n - A006003 n)

end

end A101377.P15752997399744866164

namespace A101377

/-- `n²+A021003(n)-A006003(n)` -/
def P15752997399744866164.Spec : Prop :=
  ∀ n, P15752997399744866164.a n = A101377 n

end A101377

/-! ## A101377.P15015080408462459159

`n²+A101378(n)-A002411(n)`
-/

namespace A101377.P15015080408462459159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + (A101378 n - A002411 n)

end

end A101377.P15015080408462459159

namespace A101377

/-- `n²+A101378(n)-A002411(n)` -/
def P15015080408462459159.Spec : Prop :=
  ∀ n, P15015080408462459159.a n = A101377 n

end A101377

/-! ## A101377.P12898297466892046274

`n²+A168178(n)-A000578(n)`
-/

namespace A101377.P12898297466892046274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + (A168178 n - A000578 n)

end

end A101377.P12898297466892046274

namespace A101377

/-- `n²+A168178(n)-A000578(n)` -/
def P12898297466892046274.Spec : Prop :=
  ∀ n, P12898297466892046274.a n = A101377 n

end A101377

/-! ## A101377.P12342391053169606003

`n²+A000584(n)-A168178(n)`
-/

namespace A101377.P12342391053169606003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + (A000584 n - A168178 n)

end

end A101377.P12342391053169606003

namespace A101377

/-- `n²+A000584(n)-A168178(n)` -/
def P12342391053169606003.Spec : Prop :=
  ∀ n, P12342391053169606003.a n = A101377 n

end A101377

/-! ## A101377.P5472726032372841251

`n²+A004277(n)*A006011(n)`
-/

namespace A101377.P5472726032372841251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + A004277 n * A006011 n

end

end A101377.P5472726032372841251

namespace A101377

/-- `n²+A004277(n)*A006011(n)` -/
def P5472726032372841251.Spec : Prop :=
  ∀ n, P5472726032372841251.a n = A101377 n

end A101377

/-!
# A101378: a(n) = n^2*(n^3+1)/2.

The programs for A101378, the canonical program `A101378.P4037537634242594435` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101378 has offset 0).

The definition of A101378 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A101378.anchor (n : ℕ) : (A101378 n : ℚ) = (n ^ 2 * (n ^ 3 + 1) : ℚ) / 2` in `Proof.A101.A101378`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A101378.P4037537634242594435

`n²*(n^3+1)/2`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101378

/-- `n²*(n^3+1)/2` -/
def P4037537634242594435.Spec : Prop :=
  ∀ n, P4037537634242594435.a n = (A101378 n : ℚ)

end A101378

/-! ## A101378.P7233514531451329282

`ogf((x+12x^2+33x^3+14x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A101378.P7233514531451329282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 12, 33, 14] [1, -6, 15, -20, 15, -6, 1] n

end

end A101378.P7233514531451329282

namespace A101378

/-- `ogf((x+12x^2+33x^3+14x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P7233514531451329282.Spec : Prop :=
  ∀ n, P7233514531451329282.a n = A101378 n

end A101378

/-! ## A101378.P10573305701449316358

`n*(∑[n]+C(n², 2))`
-/

namespace A101378.P10573305701449316358
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose (n ^ 2) 2)

end

end A101378.P10573305701449316358

namespace A101378

/-- `n*(∑[n]+C(n², 2))` -/
def P10573305701449316358.Spec : Prop :=
  ∀ n, (P10573305701449316358.a n : ℤ) = A101378 n

end A101378

/-! ## A101378.P10448170905493387710

`C(n, 2)+(n^5+n)/2`
-/

namespace A101378.P10448170905493387710
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℚ) + (n ^ 5 + n : ℚ) / 2

end

end A101378.P10448170905493387710

namespace A101378

/-- `C(n, 2)+(n^5+n)/2` -/
def P10448170905493387710.Spec : Prop :=
  ∀ n, P10448170905493387710.a n = (A101378 n : ℚ)

end A101378

/-! ## A101378.P3933606246581046549

`(lcm(n-1, n²)+n)*∑[n]`
-/

namespace A101378.P3933606246581046549
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Int.lcm ((n : ℤ) - 1) (n ^ 2 : ℤ) + n) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A101378.P3933606246581046549

namespace A101378

/-- `(lcm(n-1, n²)+n)*∑[n]` -/
def P3933606246581046549.Spec : Prop :=
  ∀ n, (P3933606246581046549.a n : ℤ) = A101378 n

end A101378

/-! ## A101378.P5648103493718077628

`n*((1-n)²+n)*C(n+1, 2)`
-/

namespace A101378.P5648103493718077628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (((1 - (n : ℤ)) ^ 2 + (n : ℤ)) * (Nat.choose (n + 1) 2 : ℤ))

end

end A101378.P5648103493718077628

namespace A101378

/-- `n*((1-n)²+n)*C(n+1, 2)` -/
def P5648103493718077628.Spec : Prop :=
  ∀ n, P5648103493718077628.a n = A101378 n

end A101378

/-! ## A101378.P7034627510641102529

`n*(3-∑[a(n-1)-2])*∑[n]` with `a(0)=2`
-/

namespace A101378.P7034627510641102529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  f1 (n - 1) - 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((3 - ∑ j ∈ Finset.range (n + 1), f1 j) * ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ))

end

end A101378.P7034627510641102529

namespace A101378

/-- `n*(3-∑[a(n-1)-2])*∑[n]` -/
def P7034627510641102529.Spec : Prop :=
  ∀ n, P7034627510641102529.a n = A101378 n

end A101378

/-! ## A101378.P17695732896853296910

`n*A027441(n)`
-/

namespace A101378.P17695732896853296910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A027441 n

end

end A101378.P17695732896853296910

namespace A101378

/-- `n*A027441(n)` -/
def P17695732896853296910.Spec : Prop :=
  ∀ n, P17695732896853296910.a n = A101378 n

end A101378

/-! ## A101378.P11763118844771234773

`n*∑[A212133(n)]`
-/

namespace A101378.P11763118844771234773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212133 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A101378.P11763118844771234773

namespace A101378

/-- `n*∑[A212133(n)]` -/
def P11763118844771234773.Spec : Prop :=
  ∀ n, P11763118844771234773.a n = A101378 n

end A101378

/-! ## A101378.P15532015882116656898

`n²+A135497(n)/2`
-/

namespace A101378.P15532015882116656898
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℚ) + (A135497 n : ℚ) / 2

end

end A101378.P15532015882116656898

namespace A101378

/-- `n²+A135497(n)/2` -/
def P15532015882116656898.Spec : Prop :=
  ∀ n, P15532015882116656898.a n = (A101378 n : ℚ)

end A101378

/-! ## A101378.P10082361764835002948

`∑[n]+A061167(n)/2`
-/

namespace A101378.P10082361764835002948
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) + (A061167 n : ℚ) / 2

end

end A101378.P10082361764835002948

namespace A101378

/-- `∑[n]+A061167(n)/2` -/
def P10082361764835002948.Spec : Prop :=
  ∀ n, P10082361764835002948.a n = (A101378 n : ℚ)

end A101378

/-! ## A101378.P4002347442400363504

`A321672(n)+n*∑[n]`
-/

namespace A101378.P4002347442400363504
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321672 n + ((n * (∑ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℤ)

end

end A101378.P4002347442400363504

namespace A101378

/-- `A321672(n)+n*∑[n]` -/
def P4002347442400363504.Spec : Prop :=
  ∀ n, P4002347442400363504.a n = A101378 n

end A101378

/-! ## A101378.P8289024231950839053

`n/2*A091940(n+1)`
-/

namespace A101378.P8289024231950839053
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A091940 (n + 1) : ℚ)

end

end A101378.P8289024231950839053

namespace A101378

/-- `n/2*A091940(n+1)` -/
def P8289024231950839053.Spec : Prop :=
  ∀ n, P8289024231950839053.a n = (A101378 n : ℚ)

end A101378

/-! ## A101378.P16837111485424630806

`(n+1)/2*A309372(n)`
-/

namespace A101378.P16837111485424630806
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 2 * (A309372 n : ℚ)

end

end A101378.P16837111485424630806

namespace A101378

/-- `(n+1)/2*A309372(n)` -/
def P16837111485424630806.Spec : Prop :=
  ∀ n, P16837111485424630806.a n = (A101378 n : ℚ)

end A101378

/-! ## A101378.P4461866804449362790

`A161680(n)+A021003(n)`
-/

namespace A101378.P4461866804449362790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 n + A021003 n

end

end A101378.P4461866804449362790

namespace A101378

/-- `A161680(n)+A021003(n)` -/
def P4461866804449362790.Spec : Prop :=
  ∀ n, P4461866804449362790.a n = A101378 n

end A101378

/-! ## A101378.P8042535606404944279

`A002061(n)*A002411(n)`
-/

namespace A101378.P8042535606404944279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002061 n * A002411 n

end

end A101378.P8042535606404944279

namespace A101378

/-- `A002061(n)*A002411(n)` -/
def P8042535606404944279.Spec : Prop :=
  ∀ n, P8042535606404944279.a n = A101378 n

end A101378

/-! ## A101378.P1212858956705325179

`A071236(n)%A053717(n)`
-/

namespace A101378.P1212858956705325179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A071236 n) (A053717 n)

end

end A101378.P1212858956705325179

namespace A101378

/-- `A071236(n)%A053717(n)` -/
def P1212858956705325179.Spec : Prop :=
  ∀ n, P1212858956705325179.a n = A101378 n

end A101378

/-! ## A101378.P1886113591529043928

`A168412(n)%A060883(n)`
-/

namespace A101378.P1886113591529043928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A168412 n) (A060883 n)

end

end A101378.P1886113591529043928

namespace A101378

/-- `A168412(n)%A060883(n)` -/
def P1886113591529043928.Spec : Prop :=
  ∀ n, P1886113591529043928.a n = A101378 n

end A101378

/-! ## A101378.P12815313502894024378

`A168118(n)%A281661(n)`
-/

namespace A101378.P12815313502894024378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A168118 n) (A281661 n)

end

end A101378.P12815313502894024378

namespace A101378

/-- `A168118(n)%A281661(n)` -/
def P12815313502894024378.Spec : Prop :=
  ∀ n, P12815313502894024378.a n = A101378 n

end A101378

/-! ## A101378.P9281674784120407331

`A168555(n)%A281661(n)`
-/

namespace A101378.P9281674784120407331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A168555 n) (A281661 n)

end

end A101378.P9281674784120407331

namespace A101378

/-- `A168555(n)%A281661(n)` -/
def P9281674784120407331.Spec : Prop :=
  ∀ n, P9281674784120407331.a n = A101378 n

end A101378

/-!
# A101379: a(n) = n*(n+1)^2*(6*n^3-5*n^2+3*n+2)/24.

The programs for A101379, the canonical program `A101379.P13255299419516851383` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101379 has offset 0).

The definition of A101379 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A101379.anchor (n : ℕ) : (A101379 n : ℚ) = ((n * (n + 1) ^ 2 : ℤ) * ((6 * n ^ 3 : ℤ) - (5 * n ^ 2 : ℤ) + (3 * n : ℤ) + 2) : ℚ) / 24` in `Proof.A101.A101379`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A101379.P12385322456458538916

`ogf((x+20x^2+88x^3+65x^4+6x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A101379.P12385322456458538916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 20, 88, 65, 6] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A101379.P12385322456458538916

namespace A101379

/-- `ogf((x+20x^2+88x^3+65x^4+6x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P12385322456458538916.Spec : Prop :=
  ∀ n, P12385322456458538916.a n = A101379 n

end A101379

/-! ## A101379.P13255299419516851383

`n*(n+1)²*(6*n^3-5*n²+3*n+2)/24`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101379

/-- `n*(n+1)²*(6*n^3-5*n²+3*n+2)/24` -/
def P13255299419516851383.Spec : Prop :=
  ∀ n, P13255299419516851383.a n = (A101379 n : ℚ)

end A101379

/-!
# A101380: a(n) = n^2*(n+1)*(4*n^3 - 2*n^2 + n + 3)/12.

The programs for A101380, the canonical program `A101380.P13817097757943738002` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101380 has offset 0).

The definition of A101380 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²*(n+1)*(4*n^3-2*n²+n+3)/12` (program `A101380.P4377376605634571513`, by `A101380.P4377376605634571513.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A101380.P8767160534841353333

`ogf((x+22x^2+106x^3+98x^4+13x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A101380.P8767160534841353333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 22, 106, 98, 13] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A101380.P8767160534841353333

namespace A101380

/-- `ogf((x+22x^2+106x^3+98x^4+13x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P8767160534841353333.Spec : Prop :=
  ∀ n, P8767160534841353333.a n = A101380 n

end A101380

/-! ## A101380.P4377376605634571513

`n²*(n+1)*(4*n^3-2*n²+n+3)/12`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A101380.P4377376605634571513
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 * (n + 1) : ℤ) * ((4 * n ^ 3 : ℤ) - (2 * n ^ 2 : ℤ) + (n : ℤ) + 3) : ℚ) / 12

end

end A101380.P4377376605634571513

namespace A101380

/-- `n²*(n+1)*(4*n^3-2*n²+n+3)/12` -/
def P4377376605634571513.Spec : Prop :=
  ∀ n, P4377376605634571513.a n = (A101380 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4377376605634571513.correct : P4377376605634571513.Spec := by
  intro n
  simp only [A101380, Nat.add_sub_cancel, A101380.P4377376605634571513.a, A101380.P13817097757943738002.a, A000217, A000217.P10269402890581615239.a, A008911, A008911.P13273812959186450040.a, A014105, A014105.P182524374866796289.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A101380

/-! ## A101380.P12199857081198726271

`∑[n]²+∑[n²]*A045991(n)`
-/

namespace A101380.P12199857081198726271
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) * A045991 n

end

end A101380.P12199857081198726271

namespace A101380

/-- `∑[n]²+∑[n²]*A045991(n)` -/
def P12199857081198726271.Spec : Prop :=
  ∀ n, P12199857081198726271.a n = A101380 n

end A101380

/-! ## A101380.P16986487198760697455

`A000537(n)+A008911(n)*A014105(n)`
-/

namespace A101380.P16986487198760697455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000537 n + A008911 n * A014105 n

end

end A101380.P16986487198760697455

namespace A101380

/-- `A000537(n)+A008911(n)*A014105(n)` -/
def P16986487198760697455.Spec : Prop :=
  ∀ n, P16986487198760697455.a n = A101380 n

/-- Found by the tactic `unfold_references`. -/
theorem P16986487198760697455.correct : P16986487198760697455.Spec := by
  intro n
  simp only [A101380, Nat.add_sub_cancel, A101380.P16986487198760697455.a, A101380.P13817097757943738002.a, A000217, A000217.P10269402890581615239.a, A000537, A000537.P7887993002585723883.a, A008911, A008911.P13273812959186450040.a, A014105, A014105.P182524374866796289.a, A000332, A000332.P5946310388023661265.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A101380

/-! ## A101380.P13817097757943738002

`A000217(n)²+A008911(n)*A014105(n)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A101380

/-- `A000217(n)²+A008911(n)*A014105(n)` -/
def P13817097757943738002.Spec : Prop :=
  ∀ n, P13817097757943738002.a n = A101380 n

theorem P13817097757943738002.correct : P13817097757943738002.Spec := by
  intro n
  simp only [A101380]

end A101380

/-!
# A101381: a(n) = n^2*(n+1)^2*(4*n^2 - 5*n + 4)/12.

The programs for A101381, the canonical program `A101381.P1636319080173833325` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101381 has offset 0).

The definition of A101381 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A101381.anchor (n : ℕ) : (A101381 n : ℚ) = ((n ^ 2 * (n + 1) ^ 2 : ℤ) * ((4 * n ^ 2 : ℤ) - (5 * n : ℤ) + 4) : ℚ) / 12` in `Proof.A101.A101381`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A101381.P13185836573850773367

`ogf((x+23x^2+111x^3+95x^4+10x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A101381.P13185836573850773367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 23, 111, 95, 10] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A101381.P13185836573850773367

namespace A101381

/-- `ogf((x+23x^2+111x^3+95x^4+10x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P13185836573850773367.Spec : Prop :=
  ∀ n, P13185836573850773367.a n = A101381 n

end A101381

/-! ## A101381.P1636319080173833325

`n²*(n+1)²*(4*n²-5*n+4)/12`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101381

/-- `n²*(n+1)²*(4*n²-5*n+4)/12` -/
def P1636319080173833325.Spec : Prop :=
  ∀ n, P1636319080173833325.a n = (A101381 n : ℚ)

end A101381

/-! ## A101381.P9154726034845969013

`2*A179058(n+1)+n*∑[n]²`
-/

namespace A101381.P9154726034845969013
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A179058 (n + 1) + ((n * (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ)

end

end A101381.P9154726034845969013

namespace A101381

/-- `2*A179058(n+1)+n*∑[n]²` -/
def P9154726034845969013.Spec : Prop :=
  ∀ n, P9154726034845969013.a n = A101381 n

end A101381

/-! ## A101381.P10821819726972205673

`∑[A168178(n)]+A135503(n)²`
-/

namespace A101381.P10821819726972205673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168178 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + A135503 n ^ 2

end

end A101381.P10821819726972205673

namespace A101381

/-- `∑[A168178(n)]+A135503(n)²` -/
def P10821819726972205673.Spec : Prop :=
  ∀ n, P10821819726972205673.a n = A101381 n

end A101381

/-! ## A101381.P8265062705151055319

`A160831(n)+A331528(n)-A160788(n)`
-/

namespace A101381.P8265062705151055319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160831 n + (A331528 n - A160788 n)

end

end A101381.P8265062705151055319

namespace A101381

/-- `A160831(n)+A331528(n)-A160788(n)` -/
def P8265062705151055319.Spec : Prop :=
  ∀ n, P8265062705151055319.a n = A101381 n

end A101381

/-! ## A101381.P459214451416669085

`A000537(n)+A002412(n)*A135503(n)`
-/

namespace A101381.P459214451416669085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000537 n + A002412 n * A135503 n

end

end A101381.P459214451416669085

namespace A101381

/-- `A000537(n)+A002412(n)*A135503(n)` -/
def P459214451416669085.Spec : Prop :=
  ∀ n, P459214451416669085.a n = A101381 n

end A101381

/-! ## A101381.P7385533907182024964

`A000217(n)²+A002412(n)*A135503(n)`
-/

namespace A101381.P7385533907182024964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n ^ 2 + A002412 n * A135503 n

end

end A101381.P7385533907182024964

namespace A101381

/-- `A000217(n)²+A002412(n)*A135503(n)` -/
def P7385533907182024964.Spec : Prop :=
  ∀ n, P7385533907182024964.a n = A101381 n

end A101381

/-!
# A101382: a(n) = n*(n+1)*(2*n^3 - n^2 + 2)^2/6.

The programs for A101382, the canonical program `A101382.P9177886643032851565` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101382 has offset 0).

The definition of A101382 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A101382.anchor (n : ℕ) : (A101382 n : ℚ) = ((n * (n + 1) : ℤ) * ((2 * n ^ 3 : ℤ) - (n ^ 2 : ℤ) + 2) ^ 2 : ℚ) / 6` in `Proof.A101.A101382`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A101382.P9177886643032851565

`n*(n+1)*(2*n^3-n²+2)²/6`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101382

/-- `n*(n+1)*(2*n^3-n²+2)²/6` -/
def P9177886643032851565.Spec : Prop :=
  ∀ n, P9177886643032851565.a n = (A101382 n : ℚ)

end A101382

/-!
# A101383: a(n) = n*(n+1)*(2*n^3 - n^2 + 2)/6.

The programs for A101383, the canonical program `A101383.P13658733463376693202` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101383 has offset 0).

The definition of A101383 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A101383.anchor (n : ℕ) : (A101383 n : ℚ) = ((n * (n + 1) : ℤ) * ((2 * n ^ 3 : ℤ) - (n ^ 2 : ℤ) + 2) : ℚ) / 6` in `Proof.A101.A101383`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A101383.P2347981472241668552

`ogf((x+8x^2+25x^3+6x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A101383.P2347981472241668552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 8, 25, 6] [1, -6, 15, -20, 15, -6, 1] n

end

end A101383.P2347981472241668552

namespace A101383

/-- `ogf((x+8x^2+25x^3+6x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P2347981472241668552.Spec : Prop :=
  ∀ n, P2347981472241668552.a n = A101383 n

end A101383

/-! ## A101383.P13658733463376693202

`n*(n+1)*(2*n^3-n²+2)/6`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101383

/-- `n*(n+1)*(2*n^3-n²+2)/6` -/
def P13658733463376693202.Spec : Prop :=
  ∀ n, P13658733463376693202.a n = (A101383 n : ℚ)

end A101383

/-! ## A101383.P2068390837471976078

`∑[∑[n]]+C(2*n+1, 2)*C(n+1, 3)`
-/

namespace A101383.P2068390837471976078
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose (2 * n + 1) 2 * Nat.choose (n + 1) 3

end

end A101383.P2068390837471976078

namespace A101383

/-- `∑[∑[n]]+C(2*n+1, 2)*C(n+1, 3)` -/
def P2068390837471976078.Spec : Prop :=
  ∀ n, (P2068390837471976078.a n : ℤ) = A101383 n

end A101383

/-! ## A101383.P16056177442627430642

`A373561(n)-A288961(n+1)`
-/

namespace A101383.P16056177442627430642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373561 n - A288961 (n + 1)

end

end A101383.P16056177442627430642

namespace A101383

/-- `A373561(n)-A288961(n+1)` -/
def P16056177442627430642.Spec : Prop :=
  ∀ n, P16056177442627430642.a n = A101383 n

end A101383

/-! ## A101383.P8291996947618081301

`A071239(n)+n*A112742(n)`
-/

namespace A101383.P8291996947618081301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071239 n + (n : ℤ) * A112742 n

end

end A101383.P8291996947618081301

namespace A101383

/-- `A071239(n)+n*A112742(n)` -/
def P8291996947618081301.Spec : Prop :=
  ∀ n, P8291996947618081301.a n = A101383 n

end A101383

/-! ## A101383.P18312010542175033468

`A000292(n)+(n²-n)*A000330(n)`
-/

namespace A101383.P18312010542175033468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 n + ((n ^ 2 : ℤ) - (n : ℤ)) * A000330 n

end

end A101383.P18312010542175033468

namespace A101383

/-- `A000292(n)+(n²-n)*A000330(n)` -/
def P18312010542175033468.Spec : Prop :=
  ∀ n, P18312010542175033468.a n = A101383 n

end A101383

/-!
# A101384: a(n) = n*(n-1)^3*(n^2-n-1)/2.

The programs for A101384, the canonical program `A101384.P15008305073997468661` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101384 has offset 0).

The definition of A101384 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A101384.anchor (n : ℕ) : (A101384 n : ℚ) = ((n : ℤ) * ((n : ℤ) - 1) ^ 3 * ((n ^ 2 : ℤ) - (n : ℤ) - 1) : ℚ) / 2` in `Proof.A101.A101384`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A101384.P15008305073997468661

`n*(n-1)^3*(n²-n-1)/2`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101384

/-- `n*(n-1)^3*(n²-n-1)/2` -/
def P15008305073997468661.Spec : Prop :=
  ∀ n, P15008305073997468661.a n = (A101384 n : ℚ)

end A101384

/-! ## A101384.P3344753179640616270

`ogf((x^2+53x^3+195x^4+107x^5+4x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A101384.P3344753179640616270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 53, 195, 107, 4] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A101384.P3344753179640616270

namespace A101384

/-- `ogf((x^2+53x^3+195x^4+107x^5+4x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P3344753179640616270.Spec : Prop :=
  ∀ n, P3344753179640616270.a n = A101384 n

end A101384

/-! ## A101384.P2779813846771810030

`(1-n)²*C(n²-n, 2)`
-/

namespace A101384.P2779813846771810030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) ^ 2 * (Nat.choose ((n ^ 2 : ℤ) - (n : ℤ)).toNat 2 : ℤ)

end

end A101384.P2779813846771810030

namespace A101384

/-- `(1-n)²*C(n²-n, 2)` -/
def P2779813846771810030.Spec : Prop :=
  ∀ n, P2779813846771810030.a n = A101384 n

end A101384

/-! ## A101384.P18028695003891020700

`(n-1)*(n-1)*C(2*C(n, 2), 2)`
-/

namespace A101384.P18028695003891020700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * (((n : ℤ) - 1) * (Nat.choose (2 * Nat.choose n 2) 2 : ℤ))

end

end A101384.P18028695003891020700

namespace A101384

/-- `(n-1)*(n-1)*C(2*C(n, 2), 2)` -/
def P18028695003891020700.Spec : Prop :=
  ∀ n, P18028695003891020700.a n = A101384 n

end A101384

/-! ## A101384.P17665532457690717851

`(n²-(n+1))*A019582(n)`
-/

namespace A101384.P17665532457690717851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) - (n + 1 : ℤ)) * A019582 n

end

end A101384.P17665532457690717851

namespace A101384

/-- `(n²-(n+1))*A019582(n)` -/
def P17665532457690717851.Spec : Prop :=
  ∀ n, P17665532457690717851.a n = A101384 n

end A101384

/-! ## A101384.P3454333888622297268

`A019582(n)*A165900(n)`
-/

namespace A101384.P3454333888622297268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019582 n * A165900 n

end

end A101384.P3454333888622297268

namespace A101384

/-- `A019582(n)*A165900(n)` -/
def P3454333888622297268.Spec : Prop :=
  ∀ n, P3454333888622297268.a n = A101384 n

end A101384

/-! ## A101384.P3596079308141733666

`n*A019583(n)-A019582(n)`
-/

namespace A101384.P3596079308141733666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A019583 n - A019582 n

end

end A101384.P3596079308141733666

namespace A101384

/-- `n*A019583(n)-A019582(n)` -/
def P3596079308141733666.Spec : Prop :=
  ∀ n, P3596079308141733666.a n = A101384 n

end A101384

/-! ## A101384.P15903839996981050642

`lcm(A080956(n)-A161680(n), A019582(n))`
-/

namespace A101384.P15903839996981050642
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A080956 n - A161680 n) (A019582 n)

end

end A101384.P15903839996981050642

namespace A101384

/-- `lcm(A080956(n)-A161680(n), A019582(n))` -/
def P15903839996981050642.Spec : Prop :=
  ∀ n, (P15903839996981050642.a n : ℤ) = A101384 n

end A101384

/-! ## A101384.P17452868737047998707

`(1-n)²*A161680(A103505(n))`
-/

namespace A101384.P17452868737047998707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) ^ 2 * A161680 (A103505 n).toNat

end

end A101384.P17452868737047998707

namespace A101384

/-- `(1-n)²*A161680(A103505(n))` -/
def P17452868737047998707.Spec : Prop :=
  ∀ n, P17452868737047998707.a n = A101384 n

end A101384

/-!
# A101386: Expansion of g.f.: (5 - 3*x)/(1 - 6*x + x^2).

The programs for A101386, the canonical program `A101386.P15589218914966303647` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101386 has offset 0).

The definition of A101386 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((5-3x)/(1-6x+x^2))` (program `A101386.P15589218914966303647`, by `A101386.P15589218914966303647.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A101386.P15589218914966303647

`ogf((5-3x)/(1-6x+x^2))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101386

/-- `ogf((5-3x)/(1-6x+x^2))` -/
def P15589218914966303647.Spec : Prop :=
  ∀ n, P15589218914966303647.a n = A101386 n

theorem P15589218914966303647.correct : P15589218914966303647.Spec := by
  intro n
  simp only [A101386]

end A101386

/-! ## A101386.P11594880764859001310

`6*a(n-1)-a(n-2)` with `a(0)=5, a(1)=27`
-/

namespace A101386.P11594880764859001310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 27] fun n a =>
  6 * a (n - 1) - a (n - 2)

end

end A101386.P11594880764859001310

namespace A101386

/-- `6*a(n-1)-a(n-2)` -/
def P11594880764859001310.Spec : Prop :=
  ∀ n, P11594880764859001310.a n = A101386 n

/-- Found by the tactic `generating_function`. -/
theorem P11594880764859001310.correct : P11594880764859001310.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A101386, Nat.add_sub_cancel, A101386.P11594880764859001310.a, A101386.P15589218914966303647.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A101386

/-! ## A101386.P18110632196674255815

`A002315(n)+A077445(n+1)`
-/

namespace A101386.P18110632196674255815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002315 n + A077445 (n + 1)

end

end A101386.P18110632196674255815

namespace A101386

/-- `A002315(n)+A077445(n+1)` -/
def P18110632196674255815.Spec : Prop :=
  ∀ n, P18110632196674255815.a n = A101386 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18110632196674255815.correct : P18110632196674255815.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A101386, Nat.add_sub_cancel, A101386.P18110632196674255815.a, A101386.P15589218914966303647.a, A002315, A002315.P5084403563182278193.a, A077445, A077445.P2800442376569899426.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [5, -3] [1, -6, 1] [1] [1, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A101386

/-! ## A101386.P9211131106010857266

`5*A001109(n+1)-3*A001109(n)`
-/

namespace A101386.P9211131106010857266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A001109 (n + 1) - 3 * A001109 n

end

end A101386.P9211131106010857266

namespace A101386

/-- `5*A001109(n+1)-3*A001109(n)` -/
def P9211131106010857266.Spec : Prop :=
  ∀ n, P9211131106010857266.a n = A101386 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9211131106010857266.correct : P9211131106010857266.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A101386, Nat.add_sub_cancel, A101386.P9211131106010857266.a, A101386.P15589218914966303647.a, A001109, A001109.P14455961844001046772.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [5, -3] [1, -6, 1] [1] [1, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A101386

/-! ## A101386.P7166145169561147631

`A000129(2*n+2)+3*A000129(2*n+1)`
-/

namespace A101386.P7166145169561147631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (2 * n + 2) + 3 * A000129 (2 * n + 1)

end

end A101386.P7166145169561147631

namespace A101386

/-- `A000129(2*n+2)+3*A000129(2*n+1)` -/
def P7166145169561147631.Spec : Prop :=
  ∀ n, P7166145169561147631.a n = A101386 n

end A101386

/-! ## A101386.P7838044206819644510

`record[a(n-2)-a(n-1)-a(n-1)]` with `a(0)=5, a(1)=3`
-/

namespace A101386.P7838044206819644510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5, 3] fun n f1 =>
  f1 (n - 2) - f1 (n - 1) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101386.P7838044206819644510

namespace A101386

/-- `record[a(n-2)-a(n-1)-a(n-1)]` -/
def P7838044206819644510.Spec : Prop :=
  ∀ n, P7838044206819644510.a n = A101386 n

end A101386

/-! ## A101386.P1259869048986852199

`((5+sqrt(18))*(3+sqrt(8))^n+(5-sqrt(18))*(3-sqrt(8))^n)/2`
-/

namespace A101386.P1259869048986852199
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((5 + Real.sqrt (18 : ℝ)) * (3 + Real.sqrt (8 : ℝ)) ^ n + (5 - Real.sqrt (18 : ℝ)) * (3 - Real.sqrt (8 : ℝ)) ^ n) / 2

end

end A101386.P1259869048986852199

namespace A101386

/-- `((5+sqrt(18))*(3+sqrt(8))^n+(5-sqrt(18))*(3-sqrt(8))^n)/2` -/
def P1259869048986852199.Spec : Prop :=
  ∀ n, P1259869048986852199.a n = (A101386 n : ℝ)

end A101386

/-! ## A101386.P852647288611584684

`A048655(Δ[n²])`
-/

namespace A101386.P852647288611584684
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048655 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A101386.P852647288611584684

namespace A101386

/-- `A048655(Δ[n²])` -/
def P852647288611584684.Spec : Prop :=
  ∀ n, P852647288611584684.a n = A101386 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P852647288611584684.correct : P852647288611584684.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101386] [A101386.P852647288611584684.f1, A101386.P852647288611584684.a, A101386.P15589218914966303647.a] [A048655, A048655.P1606543997500894648.a]

end A101386

/-! ## A101386.P7727086683344292228

`record[Δ[A159582(n)]]`
-/

namespace A101386.P7727086683344292228
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159582 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101386.P7727086683344292228

namespace A101386

/-- `record[Δ[A159582(n)]]` -/
def P7727086683344292228.Spec : Prop :=
  ∀ n, P7727086683344292228.a n = A101386 n

end A101386

/-! ## A101386.P919679901638629648

`Δ[A006451(2*n)]`
-/

namespace A101386.P919679901638629648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006451 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A101386.P919679901638629648

namespace A101386

/-- `Δ[A006451(2*n)]` -/
def P919679901638629648.Spec : Prop :=
  ∀ n, P919679901638629648.a n = A101386 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P919679901638629648.correct : P919679901638629648.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101386] [A101386.P919679901638629648.f1, A101386.P919679901638629648.a, A101386.P15589218914966303647.a] [A006451, A006451.P9202226410721621247.a]

end A101386

/-! ## A101386.P621741394102231156

`Δ[A054490(n)/2]`
-/

namespace A101386.P621741394102231156
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054490 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A101386.P621741394102231156

namespace A101386

/-- `Δ[A054490(n)/2]` -/
def P621741394102231156.Spec : Prop :=
  ∀ n, P621741394102231156.a n = (A101386 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P621741394102231156.correct : P621741394102231156.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A101386, Nat.add_sub_cancel, A101386.P621741394102231156.f1, A101386.P621741394102231156.a, A101386.P15589218914966303647.a, A054490, A054490.P9234763241834996385.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [5, -3] [1, -6, 1] [1] [1, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 5] [1, -6, 1] [1] [1, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1, 5] [1, -6, 1] [1] [1, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A101386

/-! ## A101386.P10673357198211092748

`Δ[A364319(Δ[n²])]`
-/

namespace A101386.P10673357198211092748
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364319 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A101386.P10673357198211092748

namespace A101386

/-- `Δ[A364319(Δ[n²])]` -/
def P10673357198211092748.Spec : Prop :=
  ∀ n, P10673357198211092748.a n = A101386 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10673357198211092748.correct : P10673357198211092748.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101386] [A101386.P10673357198211092748.f2, A101386.P10673357198211092748.f1, A101386.P10673357198211092748.a, A101386.P15589218914966303647.a] [A364319, A364319.P2477563347350556282.a]

end A101386

/-! ## A101386.P6043577662079206457

`A077443(2*(n+1))`
-/

namespace A101386.P6043577662079206457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077443 (2 * (n + 1))

end

end A101386.P6043577662079206457

namespace A101386

/-- `A077443(2*(n+1))` -/
def P6043577662079206457.Spec : Prop :=
  ∀ n, P6043577662079206457.a n = A101386 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6043577662079206457.correct : P6043577662079206457.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101386] [A101386.P6043577662079206457.a, A101386.P15589218914966303647.a] [A077443, A077443.P9244369192480918975.a, A124124, A124124.P2045263938805169186.a]

end A101386

/-! ## A101386.P9703755022580014987

`A135246(4*n+2)`
-/

namespace A101386.P9703755022580014987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135246 (4 * n + 2)

end

end A101386.P9703755022580014987

namespace A101386

/-- `A135246(4*n+2)` -/
def P9703755022580014987.Spec : Prop :=
  ∀ n, P9703755022580014987.a n = A101386 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9703755022580014987.correct : P9703755022580014987.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101386] [A101386.P9703755022580014987.a, A101386.P15589218914966303647.a] [A135246, A135246.P2869966664397965136.a]

end A101386

/-! ## A101386.P14119762282053713077

`Δ[Δ[A210695(n)/2]]`
-/

namespace A101386.P14119762282053713077
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A210695 n : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A101386.P14119762282053713077

namespace A101386

/-- `Δ[Δ[A210695(n)/2]]` -/
def P14119762282053713077.Spec : Prop :=
  ∀ n, P14119762282053713077.a n = (A101386 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14119762282053713077.correct : P14119762282053713077.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101386] [A101386.P14119762282053713077.f2, A101386.P14119762282053713077.f1, A101386.P14119762282053713077.a, A101386.P15589218914966303647.a] [A210695, A210695.P10142089026405393628.a]

end A101386

/-! ## A101386.P12650479206322756533

`Δ[A048655(2*n)/2]`
-/

namespace A101386.P12650479206322756533
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048655 (2 * n) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A101386.P12650479206322756533

namespace A101386

/-- `Δ[A048655(2*n)/2]` -/
def P12650479206322756533.Spec : Prop :=
  ∀ n, P12650479206322756533.a n = (A101386 n : ℚ)

end A101386

/-! ## A101386.P8490189743065414633

`2*A098586(2*n)+1`
-/

namespace A101386.P8490189743065414633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A098586 (2 * n) + 1

end

end A101386.P8490189743065414633

namespace A101386

/-- `2*A098586(2*n)+1` -/
def P8490189743065414633.Spec : Prop :=
  ∀ n, P8490189743065414633.a n = A101386 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8490189743065414633.correct : P8490189743065414633.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101386] [A101386.P8490189743065414633.a, A101386.P15589218914966303647.a] [A098586, A098586.P14380985845312138446.a]

end A101386

/-! ## A101386.P4951047346749029678

`A266505(3*(n+1)+n)`
-/

namespace A101386.P4951047346749029678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266505 (3 * (n + 1) + n)

end

end A101386.P4951047346749029678

namespace A101386

/-- `A266505(3*(n+1)+n)` -/
def P4951047346749029678.Spec : Prop :=
  ∀ n, P4951047346749029678.a n = A101386 n

end A101386

/-! ## A101386.P10121945212355835331

`∑{#}[n, C(n, #)*A164593(#)]`
-/

namespace A101386.P10121945212355835331
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A164593 k

end

end A101386.P10121945212355835331

namespace A101386

/-- `∑{#}[n, C(n, #)*A164593(#)]` -/
def P10121945212355835331.Spec : Prop :=
  ∀ n, P10121945212355835331.a n = A101386 n

end A101386

/-! ## A101386.P1435470442298150999

`Δ[A077446(2*n+1)/2]`
-/

namespace A101386.P1435470442298150999
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077446 (2 * n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A101386.P1435470442298150999

namespace A101386

/-- `Δ[A077446(2*n+1)/2]` -/
def P1435470442298150999.Spec : Prop :=
  ∀ n, P1435470442298150999.a n = (A101386 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1435470442298150999.correct : P1435470442298150999.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101386] [A101386.P1435470442298150999.f1, A101386.P1435470442298150999.a, A101386.P15589218914966303647.a] [A077446, A077446.P13420193364077376453.a]

end A101386

/-!
# A101387: Quet transform of A002260.

The programs for A101387, there is no canonical definition to state claims against.
-/

/-! ## A101387.P4292282631668082170

`A132118(A065579(1+n))-n`
-/

namespace A101387.P4292282631668082170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132118 (A065579 (1 + n)).toNat - (n : ℤ)

end

end A101387.P4292282631668082170

/-! ## A101387.P5832037315545222937

`gcd(A168052(n), A329936(A329919(n)))`
-/

namespace A101387.P5832037315545222937
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A168052 n) (A329936 (A329919 n).toNat)

end

end A101387.P5832037315545222937

/-! ## A101387.P3258192104961000171

`A281541(A027750(n+1)^A331510(n+1))`
-/

namespace A101387.P3258192104961000171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281541 (SequenceMachineLib.roundAway ((A027750 (n + 1) : ℚ) ^ (A331510 (n + 1) : ℤ))).toNat

end

end A101387.P3258192104961000171

/-! ## A101387.P16819793540028645475

`gcd(A005916(A000079(n)), A317686(n+1))`
-/

namespace A101387.P16819793540028645475
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A005916 (A000079 n).toNat) (A317686 (n + 1))

end

end A101387.P16819793540028645475

/-! ## A101387.P7379486495439665494

`gcd(A094216(A078649(n+1)), A156351(n+1))`
-/

namespace A101387.P7379486495439665494
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A094216 (A078649 (n + 1)).toNat) (A156351 (n + 1))

end

end A101387.P7379486495439665494

/-!
# A101388: Number of n-vertex unlabeled digraphs without endpoints.

The programs for A101388, there is no canonical definition to state claims against.
-/

/-! ## A101388.P18250876219736165505

`A038568(C(n², 7))`
-/

namespace A101388.P18250876219736165505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038568 (Nat.choose (n ^ 2) 7)

end

end A101388.P18250876219736165505

/-!
# A101389: Number of n-vertex unlabeled oriented graphs without endpoints.

The programs for A101389, there is no canonical definition to state claims against.
-/

/-! ## A101389.P17617575386305296638

`A056895(A001187(n))`
-/

namespace A101389.P17617575386305296638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056895 (A001187 n).toNat

end

end A101389.P17617575386305296638

/-! ## A101389.P644851916958793578

`A074780(A165903(n))`
-/

namespace A101389.P644851916958793578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074780 (A165903 n).toNat

end

end A101389.P644851916958793578

/-!
# A101390: Number of n-vertex unlabeled mating graphs (cf. A006024) without endpoints.

The programs for A101390, there is no canonical definition to state claims against.
-/

/-! ## A101390.P12519202756359259849

`A103221(A180271(n+1)+∑{d}[n+1, -(-1)^#])`
-/

namespace A101390.P12519202756359259849
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103221 (A180271 (n + 1) + ∑ d ∈ Nat.divisors (f1 n), (-((-1) ^ d))).toNat

end

end A101390.P12519202756359259849

/-! ## A101390.P1137148654253605898

`or(A008618(n), A008618(A231274(n)))`
-/

namespace A101390.P1137148654253605898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A008618 n) (A008618 (A231274 n).toNat)

end

end A101390.P1137148654253605898

/-! ## A101390.P11668159910817740298

`A008616(A126201(n+1)+A008862(n))`
-/

namespace A101390.P11668159910817740298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008616 (A126201 (n + 1) + A008862 n).toNat

end

end A101390.P11668159910817740298

/-!
# A101391: Triangle read by rows: T(n,k) is the number of compositions of n into k parts x_1, x_2, ..., x_k such that gcd(x_1,x_2,...,x_k) = 1 (1<=k<=n).

The programs for A101391, there is no canonical definition to state claims against.
-/

/-! ## A101391.P5194002100961138996

`A039911(∑[char[∑[n]]]²-n)`
-/

namespace A101391.P5194002100961138996
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039911 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A101391.P5194002100961138996

/-! ## A101391.P3722543917567247117

`A007318(n)-A363945(A285849(n))`
-/

namespace A101391.P3722543917567247117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n - A363945 (A285849 n).toNat

end

end A101391.P3722543917567247117

/-! ## A101391.P2439879246576043124

`A381423(A262071(n))`
-/

namespace A101391.P2439879246576043124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381423 (A262071 n).toNat

end

end A101391.P2439879246576043124

/-! ## A101391.P11390138940063029234

`A007318(n)-char[A182885(2*n)]`
-/

namespace A101391.P11390138940063029234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182885 (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A101391.P11390138940063029234

/-! ## A101391.P12108126702640625609

`A001227(A111825(n))-char[∑[n+1]]`
-/

namespace A101391.P12108126702640625609
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (A111825 n).toNat - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A101391.P12108126702640625609

/-!
# A101392: Numbers k such that 2*10^k+9 is prime.

The programs for A101392, there is no canonical definition to state claims against.
-/

/-! ## A101392.P16338727857259837313

`A101952(A028310(n))-(floor(acot(n))-1)`
-/

namespace A101392.P16338727857259837313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101952 (A028310 n).toNat - (⌊SequenceMachineLib.acot (n : ℝ)⌋ - 1)

end

end A101392.P16338727857259837313

/-! ## A101392.P10007066962303285963

`A101952(round(sqrt(n²+1)))+1-A000007(n)`
-/

namespace A101392.P10007066962303285963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101952 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat + (1 - A000007 n)

end

end A101392.P10007066962303285963

/-! ## A101392.P3754531626659732040

`A101952(A028310(n))+A055640(n)`
-/

namespace A101392.P3754531626659732040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101952 (A028310 n).toNat + A055640 n

end

end A101392.P3754531626659732040

/-! ## A101392.P15040704054291884266

`A101952(A028310(n))+A057427(n)`
-/

namespace A101392.P15040704054291884266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101952 (A028310 n).toNat + A057427 n

end

end A101392.P15040704054291884266

/-! ## A101392.P11587179986908456783

`A178334(n)+A101952(A028310(n))`
-/

namespace A101392.P11587179986908456783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178334 n + A101952 (A028310 n).toNat

end

end A101392.P11587179986908456783

/-!
# A101393: Numbers k such that 3*10^k + R_k + 6 is prime, where R_k = 11...1 is the repunit (A002275) of length k.

The programs for A101393, there is no canonical definition to state claims against.
-/

/-! ## A101393.P16904450316089896525

`A101826(n+1)+1`
-/

namespace A101393.P16904450316089896525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101826 (n + 1) + 1

end

end A101393.P16904450316089896525

/-!
# A101395: Numbers k such that 4*10^k+7 is prime.

The programs for A101395, there is no canonical definition to state claims against.
-/

/-! ## A101395.P7406195738032303469

`A277021(∑[A182747(n)²])`
-/

namespace A101395.P7406195738032303469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182747 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277021 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A101395.P7406195738032303469

/-!
# A101396: Numbers k such that 4*10^k - 9 is prime.

The programs for A101396, there is no canonical definition to state claims against.
-/

/-! ## A101396.P13451581780864215946

`A101848(n+1)+1`
-/

namespace A101396.P13451581780864215946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101848 (n + 1) + 1

end

end A101396.P13451581780864215946

/-! ## A101396.P10020935666237811275

`or(1, A101848(A077168(n)))`
-/

namespace A101396.P10020935666237811275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A101848 (A077168 n).toNat)

end

end A101396.P10020935666237811275

/-! ## A101396.P12566403076365949730

`or(1, A101848(A291769(n)))`
-/

namespace A101396.P12566403076365949730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A101848 (A291769 n).toNat)

end

end A101396.P12566403076365949730

/-! ## A101396.P14567909573002929276

`or(1, A101848(A348553(n)))`
-/

namespace A101396.P14567909573002929276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A101848 (A348553 n).toNat)

end

end A101396.P14567909573002929276

/-! ## A101396.P5672846741891455887

`or(1, A101848(A008619(2*n)))`
-/

namespace A101396.P5672846741891455887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A101848 (A008619 (2 * n)).toNat)

end

end A101396.P5672846741891455887

/-!
# A101397: Numbers k such that 4*10^k+3 is prime.

The programs for A101397, there is no canonical definition to state claims against.
-/

/-! ## A101397.P1402264956440739440

`A101713(A028310(n))+A057427(n)`
-/

namespace A101397.P1402264956440739440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101713 (A028310 n).toNat + A057427 n

end

end A101397.P1402264956440739440

/-! ## A101397.P8472517731002949609

`A178334(n)+A101713(A028310(n))`
-/

namespace A101397.P8472517731002949609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178334 n + A101713 (A028310 n).toNat

end

end A101397.P8472517731002949609

/-! ## A101397.P5116349103807861006

`A178489(n)+A101713(A028310(n))`
-/

namespace A101397.P5116349103807861006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178489 n + A101713 (A028310 n).toNat

end

end A101397.P5116349103807861006

/-! ## A101397.P10706749146491860359

`A101713(A028310(n))-A057428(n)`
-/

namespace A101397.P10706749146491860359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101713 (A028310 n).toNat - A057428 n

end

end A101397.P10706749146491860359

/-! ## A101397.P18256323734806933488

`A101713(A028310(n))+char[A007318(n)]`
-/

namespace A101397.P18256323734806933488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101713 (A028310 n).toNat + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A101397.P18256323734806933488

/-!
# A101398: Numbers k such that 4*10^k-3 is prime.

The programs for A101398, there is no canonical definition to state claims against.
-/

/-! ## A101398.P12630518947002389463

`A101849(n+1)+1`
-/

namespace A101398.P12630518947002389463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101849 (n + 1) + 1

end

end A101398.P12630518947002389463

/-! ## A101398.P7145458723858800463

`A164020(A101849(n+1))`
-/

namespace A101398.P7145458723858800463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164020 (A101849 (n + 1)).toNat

end

end A101398.P7145458723858800463

/-!
# A101399: a(0) = 1, a(1) = 2, a(2) = 5; for n >= 3, a(n) = a(n-1) + 2*a(n-2) + a(n-3).

The programs for A101399, the canonical program `A101399.P17458613530710300852` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101399 has offset 0).

The definition of A101399 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+2*a(n-2)+a(n-3)` (program `A101399.P17458613530710300852`, by `A101399.P17458613530710300852.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A101399.P16728234180572976573

`ogf((1+x+x^2)/(1-x-2x^2-x^3))`
-/

namespace A101399.P16728234180572976573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1] [1, -1, -2, -1] n

end

end A101399.P16728234180572976573

namespace A101399

/-- `ogf((1+x+x^2)/(1-x-2x^2-x^3))` -/
def P16728234180572976573.Spec : Prop :=
  ∀ n, P16728234180572976573.a n = A101399 n

/-- Found by the tactic `generating_function`. -/
theorem P16728234180572976573.correct : P16728234180572976573.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A101399, Nat.add_sub_cancel, A101399.P16728234180572976573.a, A101399.P17458613530710300852.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A101399

/-! ## A101399.P17458613530710300852

`a(n-1)+2*a(n-2)+a(n-3)` with `a(0)=1, a(1)=2, a(2)=5`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101399

/-- `a(n-1)+2*a(n-2)+a(n-3)` -/
def P17458613530710300852.Spec : Prop :=
  ∀ n, (P17458613530710300852.a n : ℤ) = A101399 n

theorem P17458613530710300852.correct : P17458613530710300852.Spec := by
  intro n
  simp only [A101399]

end A101399

/-! ## A101399.P9655889644245506614

`record[-(a(n-3)+a(n-1))]` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A101399.P9655889644245506614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1] fun n f1 =>
  -(f1 (n - 3) + f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101399.P9655889644245506614

namespace A101399

/-- `record[-(a(n-3)+a(n-1))]` -/
def P9655889644245506614.Spec : Prop :=
  ∀ n, P9655889644245506614.a n = A101399 n

end A101399

/-! ## A101399.P3542720392470513776

`a(n-1)+2*a(n-2)+a(n-3)` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A101399.P3542720392470513776
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  a (n - 1) + (2 * a (n - 2) + a (n - 3))

end

end A101399.P3542720392470513776

namespace A101399

/-- `a(n-1)+2*a(n-2)+a(n-3)` -/
def P3542720392470513776.Spec : Prop :=
  ∀ n, (P3542720392470513776.a n : ℤ) = A101399 n

/-- Found by the tactic `unfold_ring`. -/
theorem P3542720392470513776.correct : P3542720392470513776.Spec := by
  intro n
  simp only [A101399, Nat.add_sub_cancel, A101399.P3542720392470513776.a, A101399.P17458613530710300852.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A101399

/-! ## A101399.P4249327482094846352

`a(n-1)+a(n-2)+a(n-2)+a(n-3)` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A101399.P4249327482094846352
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  a (n - 1) + (a (n - 2) + (a (n - 2) + a (n - 3)))

end

end A101399.P4249327482094846352

namespace A101399

/-- `a(n-1)+a(n-2)+a(n-2)+a(n-3)` -/
def P4249327482094846352.Spec : Prop :=
  ∀ n, (P4249327482094846352.a n : ℤ) = A101399 n

/-- Found by the tactic `unfold_ring`. -/
theorem P4249327482094846352.correct : P4249327482094846352.Spec := by
  intro n
  simp only [A101399, Nat.add_sub_cancel, A101399.P4249327482094846352.a, A101399.P17458613530710300852.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A101399

/-! ## A101399.P17382497531057165909

`A097333(2*n)`
-/

namespace A101399.P17382497531057165909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097333 (2 * n)

end

end A101399.P17382497531057165909

namespace A101399

/-- `A097333(2*n)` -/
def P17382497531057165909.Spec : Prop :=
  ∀ n, P17382497531057165909.a n = A101399 n

end A101399

/-! ## A101399.P15904541255425522652

`A109533(3*n)`
-/

namespace A101399.P15904541255425522652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109533 (3 * n)

end

end A101399.P15904541255425522652

namespace A101399

/-- `A109533(3*n)` -/
def P15904541255425522652.Spec : Prop :=
  ∀ n, P15904541255425522652.a n = A101399 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15904541255425522652.correct : P15904541255425522652.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101399] [A101399.P15904541255425522652.a, A101399.P17458613530710300852.a] [A109533, A109533.P2730390766524709493.a]

end A101399

/-! ## A101399.P11203672144679317522

`∑[A141685(n+1)]`
-/

namespace A101399.P11203672144679317522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141685 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101399.P11203672144679317522

namespace A101399

/-- `∑[A141685(n+1)]` -/
def P11203672144679317522.Spec : Prop :=
  ∀ n, P11203672144679317522.a n = A101399 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11203672144679317522.correct : P11203672144679317522.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101399] [A101399.P11203672144679317522.f1, A101399.P11203672144679317522.a, A101399.P17458613530710300852.a] [A141685, A141685.P17635640857269442098.a]

end A101399

/-! ## A101399.P16949864954445976827

`A058278(2*n+3)`
-/

namespace A101399.P16949864954445976827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058278 (2 * n + 3)

end

end A101399.P16949864954445976827

namespace A101399

/-- `A058278(2*n+3)` -/
def P16949864954445976827.Spec : Prop :=
  ∀ n, P16949864954445976827.a n = A101399 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P16949864954445976827.correct : P16949864954445976827.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A101399] [A101399.P16949864954445976827.a, A101399.P17458613530710300852.a] [A058278, A058278.P13103122703430390268.a]

end A101399

/-! ## A101399.P5805392761529699541

`A226916(4*(n+2))`
-/

namespace A101399.P5805392761529699541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226916 (4 * (n + 2))

end

end A101399.P5805392761529699541

namespace A101399

/-- `A226916(4*(n+2))` -/
def P5805392761529699541.Spec : Prop :=
  ∀ n, P5805392761529699541.a n = A101399 n

end A101399

/-! ## A101399.P11888981325472051067

`A226275(2*n)-char[1]`
-/

namespace A101399.P11888981325472051067
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226275 (2 * n) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A101399.P11888981325472051067

namespace A101399

/-- `A226275(2*n)-char[1]` -/
def P11888981325472051067.Spec : Prop :=
  ∀ n, P11888981325472051067.a n = A101399 n

end A101399

/-! ## A101399.P14847131794571999337

`record[A003410(C(n, a(n-1)))]` with `a(0)=1`
-/

namespace A101399.P14847131794571999337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A003410 (Nat.choose n (f1 (n - 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101399.P14847131794571999337

namespace A101399

/-- `record[A003410(C(n, a(n-1)))]` -/
def P14847131794571999337.Spec : Prop :=
  ∀ n, P14847131794571999337.a n = A101399 n

end A101399

/-! ## A101399.P16169350137876688694

`A179070(2*n)+a(n-1)` with `a(0)=1`
-/

namespace A101399.P16169350137876688694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A179070 (2 * n) + a (n - 1)

end

end A101399.P16169350137876688694

namespace A101399

/-- `A179070(2*n)+a(n-1)` -/
def P16169350137876688694.Spec : Prop :=
  ∀ n, P16169350137876688694.a n = A101399 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16169350137876688694.correct : P16169350137876688694.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101399] [A101399.P16169350137876688694.a, A101399.P17458613530710300852.a] [A179070, A179070.P6458830498881027693.a]

end A101399

/-! ## A101399.P7116074841830145280

`A003410(A004273(n))`
-/

namespace A101399.P7116074841830145280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003410 (A004273 n).toNat

end

end A101399.P7116074841830145280

namespace A101399

/-- `A003410(A004273(n))` -/
def P7116074841830145280.Spec : Prop :=
  ∀ n, P7116074841830145280.a n = A101399 n

end A101399

/-! ## A101399.P2863517521036500067

`A141015(n)+A002478(n)`
-/

namespace A101399.P2863517521036500067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141015 n + A002478 n

end

end A101399.P2863517521036500067

namespace A101399

/-- `A141015(n)+A002478(n)` -/
def P2863517521036500067.Spec : Prop :=
  ∀ n, P2863517521036500067.a n = A101399 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2863517521036500067.correct : P2863517521036500067.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101399] [A101399.P2863517521036500067.a, A101399.P17458613530710300852.a] [A002478, A002478.P15217715468948657098.a, A141015, A141015.P2955004518225902035.a]

end A101399

/-! ## A101399.P13435081366215272636

`A078007(n+1)+A078007(n)`
-/

namespace A101399.P13435081366215272636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078007 (n + 1) + A078007 n

end

end A101399.P13435081366215272636

namespace A101399

/-- `A078007(n+1)+A078007(n)` -/
def P13435081366215272636.Spec : Prop :=
  ∀ n, P13435081366215272636.a n = A101399 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13435081366215272636.correct : P13435081366215272636.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101399] [A101399.P13435081366215272636.a, A101399.P17458613530710300852.a] [A078007, A078007.P11495028465712939517.a]

end A101399

/-! ## A101399.P1280681253267053969

`A142474(n+2)+A002478(n)`
-/

namespace A101399.P1280681253267053969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142474 (n + 2) + A002478 n

end

end A101399.P1280681253267053969

namespace A101399

/-- `A142474(n+2)+A002478(n)` -/
def P1280681253267053969.Spec : Prop :=
  ∀ n, P1280681253267053969.a n = A101399 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1280681253267053969.correct : P1280681253267053969.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101399] [A101399.P1280681253267053969.a, A101399.P17458613530710300852.a] [A002478, A002478.P15217715468948657098.a, A142474, A142474.P8689998743258440537.a]

end A101399

/-! ## A101399.P10100145786531736412

`A141015(n)+A000930(2*n)`
-/

namespace A101399.P10100145786531736412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141015 n + A000930 (2 * n)

end

end A101399.P10100145786531736412

namespace A101399

/-- `A141015(n)+A000930(2*n)` -/
def P10100145786531736412.Spec : Prop :=
  ∀ n, P10100145786531736412.a n = A101399 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10100145786531736412.correct : P10100145786531736412.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101399] [A101399.P10100145786531736412.a, A101399.P17458613530710300852.a] [A000930, A000930.P1809025983395262284.a, A141015, A141015.P2955004518225902035.a]

end A101399

/-! ## A101399.P13679496586291088946

`A192805(n+1)+A023435(2*n)`
-/

namespace A101399.P13679496586291088946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192805 (n + 1) + A023435 (2 * n)

end

end A101399.P13679496586291088946

namespace A101399

/-- `A192805(n+1)+A023435(2*n)` -/
def P13679496586291088946.Spec : Prop :=
  ∀ n, P13679496586291088946.a n = A101399 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13679496586291088946.correct : P13679496586291088946.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101399] [A101399.P13679496586291088946.a, A101399.P17458613530710300852.a] [A023435, A023435.P4887292357183999623.a, A192805, A192805.P15901281959514749608.a]

end A101399

/-! ## A101399.P344209995866629276

`A142474(n+2)+A000930(2*n)`
-/

namespace A101399.P344209995866629276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142474 (n + 2) + A000930 (2 * n)

end

end A101399.P344209995866629276

namespace A101399

/-- `A142474(n+2)+A000930(2*n)` -/
def P344209995866629276.Spec : Prop :=
  ∀ n, P344209995866629276.a n = A101399 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P344209995866629276.correct : P344209995866629276.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101399] [A101399.P344209995866629276.a, A101399.P17458613530710300852.a] [A000930, A000930.P1809025983395262284.a, A142474, A142474.P8689998743258440537.a]

end A101399

