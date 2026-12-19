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
import Seq.B000.C015
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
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
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C011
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
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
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
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A379400: Numbers that can be written in exactly five different ways as a sum of at most nine positive third powers.

The programs for A379400, there is no canonical definition to state claims against.
-/

/-! ## A379400.P1356918811279817932

`eq[5, A025453(n)]`
-/

namespace A379400.P1356918811279817932
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025453 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A379400.P1356918811279817932

/-! ## A379400.P11439714654725454886

`eq[9, A025462(n)+A025452(n)+4]`
-/

namespace A379400.P11439714654725454886
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025462 n + A025452 n + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A379400.P11439714654725454886

/-! ## A379400.P16346655403393246643

`eq[2, A121755(A025462(n)+A025452(n))]`
-/

namespace A379400.P16346655403393246643
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121755 (A025462 n + A025452 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A379400.P16346655403393246643

/-! ## A379400.P15587981748034407187

`eq[6, A254438(A025462(n)+A025452(n))]`
-/

namespace A379400.P15587981748034407187
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254438 (A025462 n + A025452 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A379400.P15587981748034407187

/-! ## A379400.P17537974949682502764

`eq[9, A224486(A025462(n)+A025452(n))]`
-/

namespace A379400.P17537974949682502764
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224486 (A025462 n + A025452 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A379400.P17537974949682502764

/-!
# A379405: a(n) = p((n+1)*p(n)), where p(x) = least prime > x; i.e., p = A151800.

The programs for A379405, the canonical program `A379405.P17696526180092176553` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379405 has offset 0).

The definition of A379405 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A053024, A151800, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A379405.P17696526180092176553

`A151800(A053024(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A379405

/-- `A151800(A053024(n+1))` -/
def P17696526180092176553.Spec : Prop :=
  ∀ n, P17696526180092176553.a n = A379405 n

theorem P17696526180092176553.correct : P17696526180092176553.Spec := by
  intro n
  simp only [A379405]

end A379405

/-! ## A379405.P5493679008258840623

`A066169(A053024(n+1))`
-/

namespace A379405.P5493679008258840623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066169 (A053024 (n + 1)).toNat

end

end A379405.P5493679008258840623

namespace A379405

/-- `A066169(A053024(n+1))` -/
def P5493679008258840623.Spec : Prop :=
  ∀ n, P5493679008258840623.a n = A379405 n

end A379405

/-! ## A379405.P1531373075030963258

`A007918(A053024(n+1)+1)`
-/

namespace A379405.P1531373075030963258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007918 (A053024 (n + 1) + 1).toNat

end

end A379405.P1531373075030963258

namespace A379405

/-- `A007918(A053024(n+1)+1)` -/
def P1531373075030963258.Spec : Prop :=
  ∀ n, P1531373075030963258.a n = A379405 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1531373075030963258.correct : P1531373075030963258.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A379405] [A379405.P1531373075030963258.a, A379405.P17696526180092176553.a] [A007918, A007918.P9623913995348804173.f2, A007918.P9623913995348804173.f1, A007918.P9623913995348804173.a, A053024, A053024.P18092685684521864134.f2, A053024.P18092685684521864134.f1, A053024.P18092685684521864134.a, A151800, A151800.P4570031678714564115.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a]

end A379405

/-! ## A379405.P2523783916982368865

`A266620((n+1)*A007918(n+1))`
-/

namespace A379405.P2523783916982368865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266620 ((n + 1 : ℤ) * A007918 (n + 1)).toNat

end

end A379405.P2523783916982368865

namespace A379405

/-- `A266620((n+1)*A007918(n+1))` -/
def P2523783916982368865.Spec : Prop :=
  ∀ n, P2523783916982368865.a n = A379405 n

end A379405

/-! ## A379405.P15886504762135881709

`A070801(A007918((n+1)*A007918(n+1)))`
-/

namespace A379405.P15886504762135881709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070801 (A007918 ((n + 1 : ℤ) * A007918 (n + 1)).toNat).toNat

end

end A379405.P15886504762135881709

namespace A379405

/-- `A070801(A007918((n+1)*A007918(n+1)))` -/
def P15886504762135881709.Spec : Prop :=
  ∀ n, P15886504762135881709.a n = A379405 n

end A379405

/-! ## A379405.P4569477515841739361

`A270753(A266620((n+1)*A159477(n+1)))`
-/

namespace A379405.P4569477515841739361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270753 (A266620 ((n + 1 : ℤ) * A159477 (n + 1)).toNat).toNat

end

end A379405.P4569477515841739361

namespace A379405

/-- `A270753(A266620((n+1)*A159477(n+1)))` -/
def P4569477515841739361.Spec : Prop :=
  ∀ n, P4569477515841739361.a n = A379405 n

end A379405

/-!
# A379406: a(n) = A379511(n) - A378142(n).

The programs for A379406, there is no canonical definition to state claims against.
-/

/-! ## A379406.P13705573482974457440

`A010872(A378185(n+1)²)`
-/

namespace A379406.P13705573482974457440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010872 (A378185 (n + 1) ^ 2).toNat

end

end A379406.P13705573482974457440

/-! ## A379406.P11680396734262753305

`A156595(A378185(n+1)²)`
-/

namespace A379406.P11680396734262753305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156595 (A378185 (n + 1) ^ 2).toNat

end

end A379406.P11680396734262753305

/-! ## A379406.P1447109452620487438

`A011655(A378185(n+1)*A378185(n+1))`
-/

namespace A379406.P1447109452620487438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011655 (A378185 (n + 1) * A378185 (n + 1)).toNat

end

end A379406.P1447109452620487438

/-! ## A379406.P9992538032470531735

`A071023(A058884(n+1))`
-/

namespace A379406.P9992538032470531735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071023 (A058884 (n + 1)).toNat

end

end A379406.P9992538032470531735

/-!
# A379407: a(n) is the smallest semiprime > primorial(n).

The programs for A379407, there is no canonical definition to state claims against.
-/

/-! ## A379407.P3967607396290126636

`A131961((n+1)*∏{p}[A069045(n+1), #])+A006862(n+1)`
-/

namespace A379407.P3967607396290126636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069045 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131961 ((n + 1) * (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)) + A006862 (n + 1)

end

end A379407.P3967607396290126636

/-!
# A379408: a(n) = n + floor(n*s/r) + floor(n*t/r), where r = u^(1/4); s = u^(1/2); t = u^(3/4), u = golden ratio (A001622).

The programs for A379408, there is no canonical definition to state claims against.
-/

/-! ## A379408.P3741071708350320143

`∑[A090739(∑[A051869(n+2)])]`
-/

namespace A379408.P3741071708350320143
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051869 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090739 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A379408.P3741071708350320143

/-! ## A379408.P12355099684559860908

`∑[A001511(∑[A033580(n+3)])]`
-/

namespace A379408.P12355099684559860908
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033580 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A379408.P12355099684559860908

/-! ## A379408.P16318340905124510373

`∑[A046951(A082630(n+1))+2]`
-/

namespace A379408.P16318340905124510373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046951 (A082630 (n + 1)).toNat + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A379408.P16318340905124510373

/-! ## A379408.P3380072850244807918

`∑[A060838(A038303(n+1))+3]`
-/

namespace A379408.P3380072850244807918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060838 (A038303 (n + 1)).toNat + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A379408.P3380072850244807918

/-! ## A379408.P3467882689529959149

`A190363(n+1)+A121262(A051610(n+1))`
-/

namespace A379408.P3467882689529959149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190363 (n + 1) + A121262 (A051610 (n + 1)).toNat

end

end A379408.P3467882689529959149

/-!
# A379409: a(n) = n + floor(n*r/s) + floor(n*t/s), where r = u^(1/4); s = u^(1/2); t = u^(3/4), u = golden ratio (A001622).

The programs for A379409, there is no canonical definition to state claims against.
-/

/-! ## A379409.P5895705812130035284

`A162344(A162344(3*n+2))+A116378(n+1)`
-/

namespace A379409.P5895705812130035284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162344 (A162344 (3 * n + 2)).toNat + A116378 (n + 1)

end

end A379409.P5895705812130035284

/-! ## A379409.P10424796635624155193

`A369054(A130109(3*n+5))+A016789(n)`
-/

namespace A379409.P10424796635624155193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369054 (A130109 (3 * n + 5)).toNat + A016789 n

end

end A379409.P10424796635624155193

/-! ## A379409.P11873411609297279704

`A204257(A299266(3*(n+1)))+A016777(n)`
-/

namespace A379409.P11873411609297279704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204257 (A299266 (3 * (n + 1))).toNat + A016777 n

end

end A379409.P11873411609297279704

/-! ## A379409.P14187102717176668644

`A000027(3*(n+1))-A168184(A350512(3*(n+1)))`
-/

namespace A379409.P14187102717176668644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (3 * (n + 1)) - A168184 (A350512 (3 * (n + 1))).toNat

end

end A379409.P14187102717176668644

/-! ## A379409.P13397549927503208744

`A286336(A000032(n))+A001651(2*(n+1))`
-/

namespace A379409.P13397549927503208744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286336 (A000032 n).toNat + A001651 (2 * (n + 1))

end

end A379409.P13397549927503208744

/-!
# A379410: a(n) = n + floor(n*r/t) + floor(n*s/t), where r = u^(1/4), s = u^(1/2), t = u^(3/4), u = golden ratio (A001622).

The programs for A379410, there is no canonical definition to state claims against.
-/

/-! ## A379410.P14655233713943683002

`A329961(n+1)-A055642(A256403(n+1))`
-/

namespace A379410.P14655233713943683002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329961 (n + 1) - A055642 (A256403 (n + 1)).toNat

end

end A379410.P14655233713943683002

/-! ## A379410.P15291586591906649135

`A357409(A314025(n))`
-/

namespace A379410.P15291586591906649135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357409 (A314025 n).toNat

end

end A379410.P15291586591906649135

/-! ## A379410.P9961491496925422971

`∑[or(2, A328457(A276024(2*(n+1))+1))]-2`
-/

namespace A379410.P9961491496925422971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (A328457 (A276024 (2 * (n + 1)) + 1).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A379410.P9961491496925422971

/-! ## A379410.P8168786602543731014

`∑[A120992(A005277(3*n+1)*A046899(n))]`
-/

namespace A379410.P8168786602543731014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120992 (A005277 (3 * n + 1) * A046899 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A379410.P8168786602543731014

/-! ## A379410.P8100340958524843866

`eq[A103379(n+1), A194517(n+1)]`
-/

namespace A379410.P8100340958524843866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103379 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194517 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A379410.P8100340958524843866

/-!
# A379411: a(n) = n + floor(n*s/r) + floor(n*t/r), where r = e^(1/4), s = e^(1/2), t = e^(3/4).

The programs for A379411, there is no canonical definition to state claims against.
-/

/-! ## A379411.P183734737791625655

`A282343(A078932(n+1))+A016825(n)`
-/

namespace A379411.P183734737791625655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282343 (A078932 (n + 1)).toNat + A016825 n

end

end A379411.P183734737791625655

/-! ## A379411.P17257363880985168943

`A115572(A070846(n+4))+A016813(n)`
-/

namespace A379411.P17257363880985168943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115572 (A070846 (n + 4)).toNat + A016813 n

end

end A379411.P17257363880985168943

/-! ## A379411.P1516429848061768736

`A188967(A270890(2*n+3))+A016825(n)`
-/

namespace A379411.P1516429848061768736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188967 (A270890 (2 * n + 3)).toNat + A016825 n

end

end A379411.P1516429848061768736

/-! ## A379411.P3110466936635210051

`eq[A156401(n), A214332(n)]`
-/

namespace A379411.P3110466936635210051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156401 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214332 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A379411.P3110466936635210051

/-! ## A379411.P16277477698870111143

`A057211(A304961(n))+A005843(2*n+1)`
-/

namespace A379411.P16277477698870111143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057211 (A304961 n).toNat + A005843 (2 * n + 1)

end

end A379411.P16277477698870111143

/-!
# A379412: a(n) = n + floor(n*r/s) + floor(n*t/s), where r = e^(1/4); s = e^(1/2); t = e^(3/4).

The programs for A379412, there is no canonical definition to state claims against.
-/

/-! ## A379412.P11884320537329900521

`A233583(3*n+4)-A273129(A079704(n+1))`
-/

namespace A379412.P11884320537329900521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (3 * n + 4) - A273129 (A079704 (n + 1)).toNat

end

end A379412.P11884320537329900521

/-! ## A379412.P9772813261038859419

`A160753(3*n+2)+A028310(3*n+2)`
-/

namespace A379412.P9772813261038859419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160753 (3 * n + 2) + A028310 (3 * n + 2)

end

end A379412.P9772813261038859419

/-! ## A379412.P7582765267405833876

`A236677(A000716(n))+A189531(n+1)`
-/

namespace A379412.P7582765267405833876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236677 (A000716 n).toNat + A189531 (n + 1)

end

end A379412.P7582765267405833876

/-! ## A379412.P15763982583894921710

`A000027(3*n+4)-A306366(A145046(n))`
-/

namespace A379412.P15763982583894921710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (3 * n + 4) - A306366 (A145046 n).toNat

end

end A379412.P15763982583894921710

/-! ## A379412.P13663947027558679334

`A028310(3*n+2)+A010060(A056411(n+1))`
-/

namespace A379412.P13663947027558679334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (3 * n + 2) + A010060 (A056411 (n + 1)).toNat

end

end A379412.P13663947027558679334

/-!
# A379413: a(n) = n + floor(n*r/t) + floor(n*s/t), where r = e^(1/4), s = e^(1/2), t = e^(3/4).

The programs for A379413, there is no canonical definition to state claims against.
-/

/-! ## A379413.P13847777557596159898

`A189663(n+1)+record[A379634(n+1)]`
-/

namespace A379413.P13847777557596159898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379634 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189663 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A379413.P13847777557596159898

/-! ## A379413.P13554603808280718627

`A108173(n+1)-n%A269311(n+2)`
-/

namespace A379413.P13554603808280718627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108173 (n + 1) - Int.tmod (n : ℤ) (A269311 (n + 2))

end

end A379413.P13554603808280718627

/-! ## A379413.P1139490121137115392

`A363942(A000040(n+1))+ceil(n*(3-ϕ))`
-/

namespace A379413.P1139490121137115392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363942 (A000040 (n + 1)).toNat + ⌈(n : ℝ) * (3 - Real.goldenRatio)⌉

end

end A379413.P1139490121137115392

/-! ## A379413.P3152699570119680834

`A130527(A108173(n+1))`
-/

namespace A379413.P3152699570119680834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130527 (A108173 (n + 1)).toNat

end

end A379413.P3152699570119680834

/-!
# A379414: a(n) = n + floor(n*s/r) + floor(n*t/r), where r = 3^(1/4), s = 3^(1/2), t = 3^(3/4).

The programs for A379414, there is no canonical definition to state claims against.
-/

/-! ## A379414.P7142368676571740458

`A080679(A260876(2*n))+record[xor(3, n)]`
-/

namespace A379414.P7142368676571740458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080679 (A260876 (2 * n)).toNat + (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ)

end

end A379414.P7142368676571740458

/-! ## A379414.P12361895921141915416

`A172338(n+1)+A008966(A079606(n+4))`
-/

namespace A379414.P12361895921141915416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172338 (n + 1) + A008966 (A079606 (n + 4)).toNat

end

end A379414.P12361895921141915416

/-! ## A379414.P9652585507026473471

`A004277(2*(n+1))-A030190(A089849(n))`
-/

namespace A379414.P9652585507026473471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (2 * (n + 1)) - A030190 (A089849 n).toNat

end

end A379414.P9652585507026473471

/-! ## A379414.P16242844631930200268

`A022998(2*(n+1))-A143104(A223012(2*n+1))`
-/

namespace A379414.P16242844631930200268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022998 (2 * (n + 1)) - A143104 (A223012 (2 * n + 1)).toNat

end

end A379414.P16242844631930200268

/-! ## A379414.P4432189453483045648

`A133653(n+1)+A000002(A065377(n+1))`
-/

namespace A379414.P4432189453483045648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133653 (n + 1) + A000002 (A065377 (n + 1)).toNat

end

end A379414.P4432189453483045648

/-!
# A379415: a(n) = n + floor(n*r/s) + floor(n*t/s), where r = 3^(1/4), s = 3^(1/2), t = 3^(3/4).

The programs for A379415, there is no canonical definition to state claims against.
-/

/-! ## A379415.P15527706765593836719

`A052382(3*(n+1))-A046951(A108411(n))`
-/

namespace A379415.P15527706765593836719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052382 (3 * (n + 1)) - A046951 (A108411 n).toNat

end

end A379415.P15527706765593836719

/-! ## A379415.P17590146308306740165

`A190280(n+1)+A000005(2^n)`
-/

namespace A379415.P17590146308306740165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190280 (n + 1) + A000005 (2 ^ n)

end

end A379415.P17590146308306740165

/-! ## A379415.P6952531961092626992

`A193767(n+1)+A010815(A059306(2*(n+1)))`
-/

namespace A379415.P6952531961092626992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193767 (n + 1) + A010815 (A059306 (2 * (n + 1))).toNat

end

end A379415.P6952531961092626992

/-! ## A379415.P14920416632895260367

`A047201(3*n+4)-A070939(A290689(n+5))`
-/

namespace A379415.P14920416632895260367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047201 (3 * n + 4) - A070939 (A290689 (n + 5)).toNat

end

end A379415.P14920416632895260367

/-! ## A379415.P9090506126838783025

`A110117(n+1)-A089053(A059590(n))`
-/

namespace A379415.P9090506126838783025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110117 (n + 1) - A089053 (A059590 n).toNat

end

end A379415.P9090506126838783025

/-!
# A379416: a(n) = n + [n*r/t] + [n*s/t], where r = 3^(1/4); s = 3^(1/2); t = 3^(3/4) and [ ] = floor.

The programs for A379416, there is no canonical definition to state claims against.
-/

/-! ## A379416.P8817461559502362106

`A109260(n+1)-A055642(A017992(n))`
-/

namespace A379416.P8817461559502362106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109260 (n + 1) - A055642 (A017992 n).toNat

end

end A379416.P8817461559502362106

/-! ## A379416.P8989637492577794513

`A292664(n+1)-A055642(A017992(n))`
-/

namespace A379416.P8989637492577794513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292664 (n + 1) - A055642 (A017992 n).toNat

end

end A379416.P8989637492577794513

/-! ## A379416.P11730377861968608227

`A182773(n+1)-A055642(A273109(n+1))`
-/

namespace A379416.P11730377861968608227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182773 (n + 1) - A055642 (A273109 (n + 1)).toNat

end

end A379416.P11730377861968608227

/-! ## A379416.P18022869691134865048

`A330182(n+1)+A330166(A091894(n))`
-/

namespace A379416.P18022869691134865048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330182 (n + 1) + A330166 (A091894 n).toNat

end

end A379416.P18022869691134865048

/-! ## A379416.P2291683445446737014

`A330186(n+1)+A330166(A091894(n))`
-/

namespace A379416.P2291683445446737014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330186 (n + 1) + A330166 (A091894 n).toNat

end

end A379416.P2291683445446737014

/-!
# A379417: a(n) = n + [n*s/r] + [n*t/r], where r = (3/2)^(1/4); s = (3/2)^(1/2); t = (3/2)^(3/4) and [ ] = floor.

The programs for A379417, there is no canonical definition to state claims against.
-/

/-! ## A379417.P13938313199460358104

`A007095(2*(n+1))+A052382(n+1)%A191227(2*n)`
-/

namespace A379417.P13938313199460358104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007095 (2 * (n + 1)) + Int.tmod (A052382 (n + 1)) (A191227 (2 * n))

end

end A379417.P13938313199460358104

/-! ## A379417.P11383085178354563360

`A342851(2*n+3)+A088481(n+1)%A244070(2*(n+1))`
-/

namespace A379417.P11383085178354563360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342851 (2 * n + 3) + Int.tmod (A088481 (n + 1)) (A244070 (2 * (n + 1)))

end

end A379417.P11383085178354563360

/-! ## A379417.P13819892574944422093

`A007095(2*(n+1))+A052382(n+1)%A024782(n+1)`
-/

namespace A379417.P13819892574944422093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007095 (2 * (n + 1)) + Int.tmod (A052382 (n + 1)) (A024782 (n + 1))

end

end A379417.P13819892574944422093

/-! ## A379417.P16630248372260038726

`∑[A038189(A066186(xor(1, n)))+3]`
-/

namespace A379417.P16630248372260038726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038189 (A066186 (Nat.xor 1 n)).toNat + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A379417.P16630248372260038726

/-!
# A379418: a(n) = n + [n*r/s] + [n*t/s], where r = (3/2)^(1/4); s = (3/2)^(1/2); t = (3/2)^(3/4) and [ ] = floor.

The programs for A379418, there is no canonical definition to state claims against.
-/

/-! ## A379418.P1420238547289545345

`A002264(A366847(3*n+2)+A002264(n))`
-/

namespace A379418.P1420238547289545345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A366847 (3 * n + 2) + A002264 n).toNat

end

end A379418.P1420238547289545345

/-! ## A379418.P3545662461903605623

`A016789(n)+char[A196162(A196167(3*n+2))]`
-/

namespace A379418.P3545662461903605623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196162 (A196167 (3 * n + 2)).toNat

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A379418.P3545662461903605623

/-! ## A379418.P13275608613103832243

`A000027(3*(n+1))-A226464(A205823(n+4))`
-/

namespace A379418.P13275608613103832243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (3 * (n + 1)) - A226464 (A205823 (n + 4)).toNat

end

end A379418.P13275608613103832243

/-!
# A379419: a(n) = n + [n*r/t] + [n*s/t], where r = (3/2)^(1/4); s = (3/2)^(1/2); t = (3/2)^(3/4) and [ ] = floor.

The programs for A379419, there is no canonical definition to state claims against.
-/

/-! ## A379419.P741353821177589661

`A189514(n+1)-A246271(A347811(n+1))`
-/

namespace A379419.P741353821177589661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189514 (n + 1) - A246271 (A347811 (n + 1)).toNat

end

end A379419.P741353821177589661

/-! ## A379419.P3644516112971403509

`A190362(n+1)+A187946(A017994(n))`
-/

namespace A379419.P3644516112971403509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190362 (n + 1) + A187946 (A017994 n).toNat

end

end A379419.P3644516112971403509

/-! ## A379419.P259330398588631754

`A189514(n+1)-A218171(A363639(n+1))`
-/

namespace A379419.P259330398588631754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189514 (n + 1) - A218171 (A363639 (n + 1)).toNat

end

end A379419.P259330398588631754

/-! ## A379419.P6407313567932653148

`record[A094765(n+1)%A001132(A362191(2*n)+1)]`
-/

namespace A379419.P6407313567932653148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A094765 (n + 1)) (A001132 (A362191 (2 * n) + 1).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A379419.P6407313567932653148

/-! ## A379419.P5338333156055460752

`A190362(n+1)+A122840(A290787(n+1))`
-/

namespace A379419.P5338333156055460752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190362 (n + 1) + A122840 (A290787 (n + 1)).toNat

end

end A379419.P5338333156055460752

/-!
# A379420: a(n) = n + [n*s/r] + [n*t/r], where r = 5^(1/4); s = 5^(1/2); t = 5^(3/4) and [ ] = floor.

The programs for A379420, there is no canonical definition to state claims against.
-/

/-! ## A379420.P5455617666950367434

`A140106(A276871(2+n))`
-/

namespace A379420.P5455617666950367434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140106 (A276871 (2 + n)).toNat

end

end A379420.P5455617666950367434

/-! ## A379420.P6973032640149942223

`A008619(A276871(n+2)-4)`
-/

namespace A379420.P6973032640149942223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A276871 (n + 2) - 4).toNat

end

end A379420.P6973032640149942223

/-! ## A379420.P11170122136395563754

`A172471(A210982(3*n+2))`
-/

namespace A379420.P11170122136395563754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172471 (A210982 (3 * n + 2)).toNat

end

end A379420.P11170122136395563754

/-! ## A379420.P2377966057751586714

`A003622(A204904(2*(n+1)))-A110654(n)`
-/

namespace A379420.P2377966057751586714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003622 (A204904 (2 * (n + 1))).toNat - A110654 n

end

end A379420.P2377966057751586714

/-! ## A379420.P2520832660822046242

`A000196(A164016(n))+A000196(A033638(n+4))`
-/

namespace A379420.P2520832660822046242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A164016 n).toNat + A000196 (A033638 (n + 4)).toNat

end

end A379420.P2520832660822046242

/-!
# A379421: a(n) = n + floor(n*r/s) + floor(n*t/s), where r = 5^(1/4), s = 5^(1/2), t = 5^(3/4).

The programs for A379421, the canonical program `A379421.P17566647080812889774` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379421 has offset 1).

The definition of A379421 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A379421.P14745724815705350845

`A133872(A007947(n*(n-6)+13))+A063247(n+1)`
-/

namespace A379421.P14745724815705350845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133872 (A007947 ((n : ℤ) * ((n : ℤ) - 6) + 13).toNat).toNat + A063247 (n + 1)

end

end A379421.P14745724815705350845

namespace A379421

/-- `A133872(A007947(n*(n-6)+13))+A063247(n+1)` -/
def P14745724815705350845.Spec : Prop :=
  ∀ n, P14745724815705350845.a n = A379421 (n + 1)

end A379421

/-! ## A379421.P16966739366824123000

`A008619(n)+Δ[A004773(n²)]`
-/

namespace A379421.P16966739366824123000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004773 (n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n + (f1 (n + 1) - f1 n)

end

end A379421.P16966739366824123000

namespace A379421

/-- `A008619(n)+Δ[A004773(n²)]` -/
def P16966739366824123000.Spec : Prop :=
  ∀ n, P16966739366824123000.a n = A379421 (n + 1)

end A379421

/-! ## A379421.P8622169011937232616

`A063247(1+n)+A059841(n²)`
-/

namespace A379421.P8622169011937232616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063247 (1 + n) + A059841 (n ^ 2)

end

end A379421.P8622169011937232616

namespace A379421

/-- `A063247(1+n)+A059841(n²)` -/
def P8622169011937232616.Spec : Prop :=
  ∀ n, P8622169011937232616.a n = A379421 (n + 1)

end A379421

/-! ## A379421.P17566647080812889774

`A133872(A005563(n))+A063247(n+1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A379421

/-- `A133872(A005563(n))+A063247(n+1)` -/
def P17566647080812889774.Spec : Prop :=
  ∀ n, P17566647080812889774.a n = A379421 (n + 1)

theorem P17566647080812889774.correct : P17566647080812889774.Spec := by
  intro n
  simp only [A379421, Nat.add_sub_cancel]

end A379421

/-! ## A379421.P559317769710604560

`3*n+A261348(n+3)+1`
-/

namespace A379421.P559317769710604560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n : ℤ) + (A261348 (n + 3) + 1)

end

end A379421.P559317769710604560

namespace A379421

/-- `3*n+A261348(n+3)+1` -/
def P559317769710604560.Spec : Prop :=
  ∀ n, P559317769710604560.a n = A379421 (n + 1)

end A379421

/-! ## A379421.P16953578264103031162

`A261348(n+3)+Δ[A000326(n)]`
-/

namespace A379421.P16953578264103031162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000326 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261348 (n + 3) + (f1 (n + 1) - f1 n)

end

end A379421.P16953578264103031162

namespace A379421

/-- `A261348(n+3)+Δ[A000326(n)]` -/
def P16953578264103031162.Spec : Prop :=
  ∀ n, P16953578264103031162.a n = A379421 (n + 1)

end A379421

/-! ## A379421.P16402153295811968442

`A225850(A167151(3*n+2))+floor(n/2)-floor(n/3)`
-/

namespace A379421.P16402153295811968442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225850 (A167151 (3 * n + 2)).toNat + (⌊(n : ℚ) / 2⌋ - ⌊(n : ℚ) / 3⌋)

end

end A379421.P16402153295811968442

namespace A379421

/-- `A225850(A167151(3*n+2))+floor(n/2)-floor(n/3)` -/
def P16402153295811968442.Spec : Prop :=
  ∀ n, P16402153295811968442.a n = A379421 (n + 1)

end A379421

/-!
# A379422: a(n) = n + floor(n*r/t) + floor(n*s/t), where r = 5^(1/4), s = 5^(1/2), t = 5^(3/4).

The programs for A379422, there is no canonical definition to state claims against.
-/

/-! ## A379422.P10359354215806572465

`A189784(n+1)+∑[A208648(n)%2]`
-/

namespace A379422.P10359354215806572465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A208648 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189784 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A379422.P10359354215806572465

/-! ## A379422.P7544100648358316653

`A184873(n+1)+A064911(A006723(n+1))`
-/

namespace A379422.P7544100648358316653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184873 (n + 1) + A064911 (A006723 (n + 1)).toNat

end

end A379422.P7544100648358316653

/-! ## A379422.P14810079505929207323

`A282904(A158911(1+n)+1)+n+n`
-/

namespace A379422.P14810079505929207323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282904 (A158911 (1 + n) + 1).toNat + (n : ℤ) + (n : ℤ)

end

end A379422.P14810079505929207323

/-! ## A379422.P6628257591229625860

`A061373(A230980(3*n)+A156303(n))`
-/

namespace A379422.P6628257591229625860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061373 (A230980 (3 * n) + A156303 n).toNat

end

end A379422.P6628257591229625860

/-! ## A379422.P10441790497105113375

`A109613(2*n+1)+A037822(A260226(n+1))`
-/

namespace A379422.P10441790497105113375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 (2 * n + 1) + A037822 (A260226 (n + 1)).toNat

end

end A379422.P10441790497105113375

/-!
# A379423: Least modulus k such that the multiplicative group modulo k is the direct product of n nontrivial cyclic groups.

The programs for A379423, there is no canonical definition to state claims against.
-/

/-! ## A379423.P6805654095663720546

`∩[A246094(n+1), A307251(n+1)]`
-/

namespace A379423.P6805654095663720546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246094 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307251 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A379423.P6805654095663720546

/-! ## A379423.P15244439344153796509

`∩[A246098(n+1), A307251(n+1)]`
-/

namespace A379423.P15244439344153796509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246098 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307251 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A379423.P15244439344153796509

/-! ## A379423.P11912437188688377491

`∩[A246102(n+1), A307251(n+1)]`
-/

namespace A379423.P11912437188688377491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246102 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307251 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A379423.P11912437188688377491

/-!
# A379424: Least modulus k such that the multiplicative group modulo k has a difference of n nontrivial cycles between its minimal and maximal representation.

The programs for A379424, there is no canonical definition to state claims against.
-/

/-! ## A379424.P9943866092179622482

`A002061(row(A034448(n+1)!))`
-/

namespace A379424.P9943866092179622482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002061 (SequenceMachineLib.triRow (Nat.factorial (A034448 (n + 1)).toNat))

end

end A379424.P9943866092179622482

/-!
# A379426: Prime terms in A287353.

The programs for A379426, there is no canonical definition to state claims against.
-/

/-! ## A379426.P16981523219743253795

`A287353(lt[0, A309953(n)]^A283976(n))`
-/

namespace A379426.P16981523219743253795
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309953 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287353 (SequenceMachineLib.roundAway ((SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℚ) ^ (A283976 n : ℤ))).toNat

end

end A379426.P16981523219743253795

/-!
# A379430: Array read by antidiagonals: A(n,k) is the number of sensed planar maps with n vertices and k faces, n >= 1, k >= 1.

The programs for A379430, there is no canonical definition to state claims against.
-/

/-! ## A379430.P18389588679228751198

`2*A277741(n+1)-A379431(n+1)`
-/

namespace A379430.P18389588679228751198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A277741 (n + 1) - A379431 (n + 1)

end

end A379430.P18389588679228751198

/-! ## A379430.P14259724078416891978

`A317710(A277741(n+1))`
-/

namespace A379430.P14259724078416891978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317710 (A277741 (n + 1)).toNat

end

end A379430.P14259724078416891978

/-! ## A379430.P4144362352217385057

`A055570(A277741(n+1))`
-/

namespace A379430.P4144362352217385057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055570 (A277741 (n + 1)).toNat

end

end A379430.P4144362352217385057

/-! ## A379430.P14990994377702025132

`A156251(A241078(n+1))`
-/

namespace A379430.P14990994377702025132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156251 (A241078 (n + 1)).toNat

end

end A379430.P14990994377702025132

/-!
# A379431: Array read by antidiagonals: A(n,k) is the number of achiral planar maps with n vertices and k faces, n >= 1, k >= 1.

The programs for A379431, there is no canonical definition to state claims against.
-/

/-! ## A379431.P8566858377040769189

`2*A277741(n+1)-A379430(n+1)`
-/

namespace A379431.P8566858377040769189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A277741 (n + 1) - A379430 (n + 1)

end

end A379431.P8566858377040769189

/-! ## A379431.P7750565870938238006

`A055572(A241555(n))`
-/

namespace A379431.P7750565870938238006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055572 (A241555 n).toNat

end

end A379431.P7750565870938238006

/-! ## A379431.P7991837932157485021

`A055570(A241555(n))`
-/

namespace A379431.P7991837932157485021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055570 (A241555 n).toNat

end

end A379431.P7991837932157485021

/-! ## A379431.P17326437030685747847

`A335275(A241555(n)%A350205(3*(n+1)))`
-/

namespace A379431.P17326437030685747847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335275 (Int.tmod (A241555 n) (A350205 (3 * (n + 1)))).toNat

end

end A379431.P17326437030685747847

/-! ## A379431.P7271560374958752808

`A050372(A175840(n)²)`
-/

namespace A379431.P7271560374958752808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050372 (A175840 n ^ 2).toNat

end

end A379431.P7271560374958752808

/-!
# A379432: Triangle read by rows: T(n,k) is the number of unsensed 2-connected (nonseparable) planar maps with n edges and k vertices, n >= 2, 2 <= k <= n.

The programs for A379432, there is no canonical definition to state claims against.
-/

/-! ## A379432.P2991836928764173610

`A342461(A174410(n))`
-/

namespace A379432.P2991836928764173610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342461 (A174410 n).toNat

end

end A379432.P2991836928764173610

/-! ## A379432.P1783754867336785000

`A367329(A334552(n+1))`
-/

namespace A379432.P1783754867336785000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367329 (A334552 (n + 1)).toNat

end

end A379432.P1783754867336785000

/-! ## A379432.P14101781686113058283

`A072347(A157154(n)-1)`
-/

namespace A379432.P14101781686113058283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072347 (A157154 n - 1).toNat

end

end A379432.P14101781686113058283

/-! ## A379432.P8480367919042539288

`A304779(A222838(n+1)^A300385(2*n+1))`
-/

namespace A379432.P8480367919042539288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304779 (SequenceMachineLib.roundAway ((A222838 (n + 1) : ℚ) ^ (A300385 (2 * n + 1) : ℤ))).toNat

end

end A379432.P8480367919042539288

/-!
# A379433: Number of rooted planar maps with n edges and without faces of degree 1.

The programs for A379433, there is no canonical definition to state claims against.
-/

/-! ## A379433.P6766437107516602556

`A057364(A100327(n)+2)`
-/

namespace A379433.P6766437107516602556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057364 (A100327 n + 2).toNat

end

end A379433.P6766437107516602556

/-! ## A379433.P128243126504067643

`A020995(A011782(n))+A000142(n)`
-/

namespace A379433.P128243126504067643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020995 (A011782 n).toNat + A000142 n

end

end A379433.P128243126504067643

/-!
# A379434: Number of rooted planar maps with n edges and without faces of degree 1 or 2.

The programs for A379434, there is no canonical definition to state claims against.
-/

/-! ## A379434.P2934951519380137281

`∑{#}[n, (-1)^(n-#)*C(n, #)*A379433(#)]`
-/

namespace A379434.P2934951519380137281
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A379433 k : ℚ)

end

end A379434.P2934951519380137281

/-! ## A379434.P7725937774834411531

`A056172(A349581(n))-(n-1)`
-/

namespace A379434.P7725937774834411531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056172 (A349581 n).toNat - ((n : ℤ) - 1)

end

end A379434.P7725937774834411531

/-!
# A379435: Number of rooted planar maps with n edges and without faces or vertices of degree 1.

The programs for A379435, there is no canonical definition to state claims against.
-/

/-! ## A379435.P5519519205910968505

`A381294(A381294(n))+A370592(n)`
-/

namespace A379435.P5519519205910968505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381294 (A381294 n).toNat + A370592 n

end

end A379435.P5519519205910968505

/-! ## A379435.P2464827740182595274

`A368581(A327711(n+1))+A000166(n)`
-/

namespace A379435.P2464827740182595274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368581 (A327711 (n + 1)).toNat + A000166 n

end

end A379435.P2464827740182595274

/-! ## A379435.P10960703004906942905

`A000676(2*n)-A376885(A000699(n))`
-/

namespace A379435.P10960703004906942905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000676 (2 * n) - A376885 (A000699 n).toNat

end

end A379435.P10960703004906942905

/-!
# A379437: Number of rooted 2-connected simple planar maps with n edges.

The programs for A379437, there is no canonical definition to state claims against.
-/

/-! ## A379437.P10138902174300599214

`A371128(A036695(n+1))`
-/

namespace A379437.P10138902174300599214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371128 (A036695 (n + 1)).toNat

end

end A379437.P10138902174300599214

/-! ## A379437.P16978262378960618585

`A087011(∑[A030532(n+5)]+2)`
-/

namespace A379437.P16978262378960618585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030532 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087011 (∑ j ∈ Finset.range (n + 1), f1 j + 2).toNat

end

end A379437.P16978262378960618585

/-!
# A379438: Triangle read by rows: T(n,k) is the number of sensed combinatorial maps with n edges and genus k, 0 <= k <= floor(n/2).

The programs for A379438, there is no canonical definition to state claims against.
-/

/-! ## A379438.P7284642818510666143

`2*A379439(n)-A380234(n)`
-/

namespace A379438.P7284642818510666143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A379439 n - A380234 n

end

end A379438.P7284642818510666143

/-! ## A379438.P4986394984496468914

`A005843(A379439(n))-A380234(n)`
-/

namespace A379438.P4986394984496468914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A379439 n).toNat - A380234 n

end

end A379438.P4986394984496468914

/-!
# A379439: Triangle read by rows: T(n,k) is the number of unsensed combinatorial maps with n edges and genus k, 0 <= k <= floor(n/2).

The programs for A379439, there is no canonical definition to state claims against.
-/

/-! ## A379439.P8466774814250036535

`A004526(A380234(n)+A379438(n))`
-/

namespace A379439.P8466774814250036535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A380234 n + A379438 n).toNat

end

end A379439.P8466774814250036535

/-! ## A379439.P12909411104374769946

`A110654(A380234(n)+A379438(n))`
-/

namespace A379439.P12909411104374769946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A380234 n + A379438 n).toNat

end

end A379439.P12909411104374769946

/-!
# A379442: a(1) = 1, a(2) = 2, for a(n) > 2, a(n) is the smallest unused positive number that shares a factor with a(n-1) such that the exponents of each distinct prime factor of a(n-1) differ by one from those of the same prime factors of a(n), while the exponents of each distinct prime factor of a(n) differ by one from those of the same prime factors of a(n-1).

The programs for A379442, there is no canonical definition to state claims against.
-/

/-! ## A379442.P9129260573145718897

`fo[A379559(n+1)-1]+1`
-/

namespace A379442.P9129260573145718897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379559 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A379442.P9129260573145718897

/-!
# A379444: a(n) is the difference between the least prime > (n+1)^2 and the largest prime < n^2, divided by 2.

The programs for A379444, the canonical program `A379444.P1698995234905750944` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379444 has offset 2).

The definition of A379444 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007491, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A379444.P1698995234905750944

`(A007491(n+3)-A053001(n+2))/2`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A379444

/-- `(A007491(n+3)-A053001(n+2))/2` -/
def P1698995234905750944.Spec : Prop :=
  ∀ n, P1698995234905750944.a n = (A379444 (n + 2) : ℚ)

end A379444

/-! ## A379444.P8325607610330145000

`Δ[A056928(n+2)]-A331698(n+2)`
-/

namespace A379444.P8325607610330145000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056928 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A331698 (n + 2)

end

end A379444.P8325607610330145000

namespace A379444

/-- `Δ[A056928(n+2)]-A331698(n+2)` -/
def P8325607610330145000.Spec : Prop :=
  ∀ n, P8325607610330145000.a n = A379444 (n + 2)

end A379444

/-! ## A379444.P12483107250452611204

`Δ[A056928(n+2)]-(A053001(n+3)-A056930(n+2))`
-/

namespace A379444.P12483107250452611204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056928 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (A053001 (n + 3) - A056930 (n + 2))

end

end A379444.P12483107250452611204

namespace A379444

/-- `Δ[A056928(n+2)]-(A053001(n+3)-A056930(n+2))` -/
def P12483107250452611204.Spec : Prop :=
  ∀ n, P12483107250452611204.a n = A379444 (n + 2)

end A379444

/-!
# A379445: a(n) = gpf(prime(n)-1)*gpf(prime(n)+1), where gpf is A006530.

The programs for A379445, the canonical program `A379445.P16142173748708172020` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379445 has offset 2).

The definition of A379445 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A006530(A000040(n+2)-1)*A006530(A000040(n+2)+1)` (program `A379445.P16142173748708172020`, by `A379445.P16142173748708172020.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A379445.P2489030206191324611

`A023503(n+2)*A023509(n+2)`
-/

namespace A379445.P2489030206191324611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023503 (n + 2) * A023509 (n + 2)

end

end A379445.P2489030206191324611

namespace A379445

/-- `A023503(n+2)*A023509(n+2)` -/
def P2489030206191324611.Spec : Prop :=
  ∀ n, P2489030206191324611.a n = A379445 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2489030206191324611.correct : P2489030206191324611.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A379445] [A379445.P2489030206191324611.a, A379445.P16142173748708172020.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006530, A006530.P7497384957521200611.a, A023503, A023503.P1741513283774222757.a, A023509, A023509.P11626369917524831244.a, A006093, A006093.P2906174024863549003.a, A008864, A008864.P9177617808325052279.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a]

end A379445

/-! ## A379445.P16142173748708172020

`A006530(A000040(n+2)-1)*A006530(A000040(n+2)+1)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A379445

/-- `A006530(A000040(n+2)-1)*A006530(A000040(n+2)+1)` -/
def P16142173748708172020.Spec : Prop :=
  ∀ n, P16142173748708172020.a n = A379445 (n + 2)

theorem P16142173748708172020.correct : P16142173748708172020.Spec := by
  intro n
  simp only [A379445, Nat.add_sub_cancel]

end A379445

/-!
# A379446: a(n) is the number of ones in the binary expansion of 10^(10^n).

The programs for A379446, there is no canonical definition to state claims against.
-/

/-! ## A379446.P528017231538024699

`A118738(10^n)`
-/

namespace A379446.P528017231538024699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118738 (10 ^ n)

end

end A379446.P528017231538024699

/-!
# A379448: a(n) is the number of ones in the binary expansion of n^(n^n).

The programs for A379448, there is no canonical definition to state claims against.
-/

/-! ## A379448.P14090741061457020383

`A401870(A176777(2*n+1)+n)`
-/

namespace A379448.P14090741061457020383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401870 (A176777 (2 * n + 1) + (n : ℤ)).toNat

end

end A379448.P14090741061457020383

/-!
# A379452: Number of compositions (ordered partitions) of 1 into n distinct reciprocals of positive integers.

The programs for A379452, there is no canonical definition to state claims against.
-/

/-! ## A379452.P8328630932390749718

`(n+1)!*A006585(n+1)`
-/

namespace A379452.P8328630932390749718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℤ) * A006585 (n + 1)

end

end A379452.P8328630932390749718

/-! ## A379452.P838790026009848813

`(n+1)!*A280520(∑[floor(sqrt(n))]+1)`
-/

namespace A379452.P838790026009848813
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.sqrt n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℤ) * A280520 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A379452.P838790026009848813

/-! ## A379452.P17878767618509065479

`ratio[A000178(n)]*A006585(n+1)`
-/

namespace A379452.P17878767618509065479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000178 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ) * (A006585 (n + 1) : ℚ)

end

end A379452.P17878767618509065479

/-! ## A379452.P5061637235217567802

`record[A047920(n)]*A006585(n+1)`
-/

namespace A379452.P5061637235217567802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047920 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A006585 (n + 1)

end

end A379452.P5061637235217567802

/-!
# A379453: Numbers that decrease when they are replaced by the "Look and Say" description (cf. A045918) of their prime factors, counted with multiplicity.

The programs for A379453, there is no canonical definition to state claims against.
-/

/-! ## A379453.P12221966557451422209

`lt[A123132(n+2), n+1]+2`
-/

namespace A379453.P12221966557451422209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123132 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2

end

end A379453.P12221966557451422209

/-! ## A379453.P16832626960325622347

`A246547(lt[A347384(3*n+4), A131632(3*n+4)])`
-/

namespace A379453.P16832626960325622347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347384 (3 * n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131632 (3 * n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246547 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A379453.P16832626960325622347

/-! ## A379453.P4805733698731075631

`A246547(lt[1, A169988(n)])`
-/

namespace A379453.P4805733698731075631
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169988 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246547 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A379453.P4805733698731075631

/-!
# A379456: Expansion of e.g.f. (1/x) * Series_Reversion( x * exp(-x) / (1 + x*exp(x)) ).

The programs for A379456, the canonical program `A379456.P18234098992471600634` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379456 has offset 0).

The definition of A379456 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A379456.P18234098992471600634

`n!/(n+1)*∑{#}[n, (2*n-#+1)^#*C(n+1, n-#)/#!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A379456

/-- `n!/(n+1)*∑{#}[n, (2*n-#+1)^#*C(n+1, n-#)/#!]` -/
def P18234098992471600634.Spec : Prop :=
  ∀ n, P18234098992471600634.a n = (A379456 n : ℚ)

end A379456

/-!
# A379457: If n = Product (p_j^k_j) then a(n) = Product (floor(p_j^(1/k_j))).

The programs for A379457, there is no canonical definition to state claims against.
-/

/-! ## A379457.P17469441516182868152

`A010815(A000217(3*n+4))+∏{p}[n+1, lcm(n+1, #²)/(n+1)]`
-/

namespace A379457.P17469441516182868152
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010815 (A000217 (3 * n + 4)).toNat : ℚ) + ∏ p ∈ Nat.primeFactors (f1 n), (Nat.lcm (n + 1) (p ^ 2) : ℚ) / (n + 1 : ℚ)

end

end A379457.P17469441516182868152

/-! ## A379457.P13091178819697036750

`A121373(A000217(3*n+4))+A055231(n+1)`
-/

namespace A379457.P13091178819697036750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121373 (A000217 (3 * n + 4)).toNat + A055231 (n + 1)

end

end A379457.P13091178819697036750

/-! ## A379457.P16479491992161876352

`∏{p}[n+1, lcm(n+1, #²)/(n+1)]-A121373(A178228(n+1))`
-/

namespace A379457.P16479491992161876352
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (Nat.lcm (n + 1) (p ^ 2) : ℚ) / (n + 1 : ℚ) - (A121373 (A178228 (n + 1)).toNat : ℚ)

end

end A379457.P16479491992161876352

/-! ## A379457.P1648303604077503040

`A055231(n+1)+A010815(A178228(n+1))`
-/

namespace A379457.P1648303604077503040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055231 (n + 1) + A010815 (A178228 (n + 1)).toNat

end

end A379457.P1648303604077503040

/-! ## A379457.P6707354396027786236

`A055231(n+1)*A366833(A325112(3*n+1))`
-/

namespace A379457.P6707354396027786236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055231 (n + 1) * A366833 (A325112 (3 * n + 1)).toNat

end

end A379457.P6707354396027786236

/-!
# A379460: Array read by downward antidiagonals: A(n,k) = A(n,k-1) + (k+1)*(A(n-1,k) + A(n-1,k+1)) with A(n,0) = A(n-1,0) + A(n-1,1), A(0,k) = 1, n >= 0, k >= 0.

The programs for A379460, the canonical program `A379460.P11482190442947923809` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379460 has offset 0).

The definition of A379460 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `T(n-1,k)+(row(n)-col(n)+1)*(T(n-1,k-1)+T(n,k-1))` (program `A379460.P11482190442947923809`, by `A379460.P11482190442947923809.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A379460.P11482190442947923809

`T(n-1,k)+(row(n)-col(n)+1)*(T(n-1,k-1)+T(n,k-1))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A379460

/-- `T(n-1,k)+(row(n)-col(n)+1)*(T(n-1,k-1)+T(n,k-1))` -/
def P11482190442947923809.Spec : Prop :=
  ∀ n, P11482190442947923809.a n = A379460 n

theorem P11482190442947923809.correct : P11482190442947923809.Spec := by
  intro n
  simp only [A379460]

end A379460

/-! ## A379460.P8297493291855494466

`A114149(A193630(n))`
-/

namespace A379460.P8297493291855494466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114149 (A193630 n).toNat

end

end A379460.P8297493291855494466

namespace A379460

/-- `A114149(A193630(n))` -/
def P8297493291855494466.Spec : Prop :=
  ∀ n, P8297493291855494466.a n = A379460 n

end A379460

/-! ## A379460.P9875057554330602651

`A002636(A000045(n)*A103903(n+4))`
-/

namespace A379460.P9875057554330602651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002636 (A000045 n * A103903 (n + 4)).toNat

end

end A379460.P9875057554330602651

namespace A379460

/-- `A002636(A000045(n)*A103903(n+4))` -/
def P9875057554330602651.Spec : Prop :=
  ∀ n, P9875057554330602651.a n = A379460 n

end A379460

/-!
# A379463: a(n) is the total number of paths starting at (0, 0), ending at (n, 0), consisting of steps (1, 1), (1, 0), (1, -3), and staying on or above y = -1.

The programs for A379463, there is no canonical definition to state claims against.
-/

/-! ## A379463.P6284990548049694103

`A212011(A375284(n+1))`
-/

namespace A379463.P6284990548049694103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212011 (A375284 (n + 1)).toNat

end

end A379463.P6284990548049694103

/-! ## A379463.P3541228007295864342

`A061775(A287022(n))+2*C(n, 4)`
-/

namespace A379463.P3541228007295864342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061775 (A287022 n).toNat + (2 * Nat.choose n 4 : ℤ)

end

end A379463.P3541228007295864342

/-! ## A379463.P12845643472507055216

`A245931(n)-A266587(A245910(n))`
-/

namespace A379463.P12845643472507055216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245931 n - A266587 (A245910 n).toNat

end

end A379463.P12845643472507055216

/-! ## A379463.P17585078307721732021

`A376835(n)-A275926(A067092(3*n))`
-/

namespace A379463.P17585078307721732021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376835 n - A275926 (A067092 (3 * n)).toNat

end

end A379463.P17585078307721732021

/-! ## A379463.P9072796577378442111

`A376835(n)-A085979(A000032(2*n+3))`
-/

namespace A379463.P9072796577378442111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376835 n - A085979 (A000032 (2 * n + 3)).toNat

end

end A379463.P9072796577378442111

/-!
# A379464: a(n) is the total number of paths starting at (0, 0), ending at (n, 0), consisting of steps (1, 1), (1, 0), (1, -3), and staying on or above y = -2.

The programs for A379464, there is no canonical definition to state claims against.
-/

/-! ## A379464.P18410178989609627887

`A285970(A376835(n))`
-/

namespace A379464.P18410178989609627887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285970 (A376835 n).toNat

end

end A379464.P18410178989609627887

/-!
# A379466: Taxicab numbers that are abundant.

The programs for A379466, there is no canonical definition to state claims against.
-/

/-! ## A379466.P6669779372794742342

`filter[A001235(n+1), A294936(#)]`
-/

namespace A379466.P6669779372794742342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001235 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294936 (f1 j).toNat = 1) n)

end

end A379466.P6669779372794742342

/-!
# A379470: For n >= 1, a(n) = Sum_{i = 0..(n - 1)} n / GCD(n, i!).

The programs for A379470, the canonical program `A379470.P9492888724912161366` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379470 has offset 1).

The definition of A379470 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A379470.P9492888724912161366

`∑{#}[n, (n+1)/gcd(n+1, #!)]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A379470

/-- `∑{#}[n, (n+1)/gcd(n+1, #!)]` -/
def P9492888724912161366.Spec : Prop :=
  ∀ n, P9492888724912161366.a n = (A379470 (n + 1) : ℚ)

end A379470

/-!
# A379471: Composition of bijective bit-reverse and Blue code, in this order: a(n) = A193231(A057889(n)).

The programs for A379471, the canonical program `A379471.P2278265495369087654` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379471 has offset 0).

The definition of A379471 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A057889, A193231, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A379471.P2278265495369087654

`A193231(A057889(n))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A379471

/-- `A193231(A057889(n))` -/
def P2278265495369087654.Spec : Prop :=
  ∀ n, P2278265495369087654.a n = A379471 n

theorem P2278265495369087654.correct : P2278265495369087654.Spec := by
  intro n
  simp only [A379471]

end A379471

/-! ## A379471.P7489224064599774991

`fo[A379472(n)]`
-/

namespace A379471.P7489224064599774991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379472 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A379471.P7489224064599774991

namespace A379471

/-- `fo[A379472(n)]` -/
def P7489224064599774991.Spec : Prop :=
  ∀ n, (P7489224064599774991.a n : ℤ) = A379471 n

end A379471

/-! ## A379471.P6737270071143450280

`A057889(A379472(A122155(A057889(A122155(n)))))`
-/

namespace A379471.P6737270071143450280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057889 (A379472 (A122155 (A057889 (A122155 n).toNat).toNat).toNat).toNat

end

end A379471.P6737270071143450280

namespace A379471

/-- `A057889(A379472(A122155(A057889(A122155(n)))))` -/
def P6737270071143450280.Spec : Prop :=
  ∀ n, P6737270071143450280.a n = A379471 n

end A379471

/-!
# A379472: Composition of Blue code and bijective bit-reverse, in this order: a(n) = A057889(A193231(n)).

The programs for A379472, the canonical program `A379472.P10239705604870062825` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379472 has offset 0).

The definition of A379472 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A057889, A193231, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A379472.P10239705604870062825

`A057889(A193231(n))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A379472

/-- `A057889(A193231(n))` -/
def P10239705604870062825.Spec : Prop :=
  ∀ n, P10239705604870062825.a n = A379472 n

theorem P10239705604870062825.correct : P10239705604870062825.Spec := by
  intro n
  simp only [A379472]

end A379472

/-! ## A379472.P7032820925024861922

`fo[A379471(n)]`
-/

namespace A379472.P7032820925024861922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379471 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A379472.P7032820925024861922

namespace A379472

/-- `fo[A379471(n)]` -/
def P7032820925024861922.Spec : Prop :=
  ∀ n, (P7032820925024861922.a n : ℤ) = A379472 n

end A379472

/-! ## A379472.P16936265282645233974

`A193231(A379471(A193231(A165199(A165199(n)))))`
-/

namespace A379472.P16936265282645233974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193231 (A379471 (A193231 (A165199 (A165199 n).toNat).toNat).toNat).toNat

end

end A379472.P16936265282645233974

namespace A379472

/-- `A193231(A379471(A193231(A165199(A165199(n)))))` -/
def P16936265282645233974.Spec : Prop :=
  ∀ n, P16936265282645233974.a n = A379472 n

end A379472

/-!
# A379473: a(n) is the highest power of 3 dividing the sum of divisors of n.

The programs for A379473, the canonical program `A379473.P11357118703739175544` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379473 has offset 1).

The definition of A379473 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A379473.P10065425425913074894

`3^val(A000203(n+1), 3)`
-/

namespace A379473.P10065425425913074894
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ SequenceMachineLib.valuation (A000203 (n + 1)).toNat 3

end

end A379473.P10065425425913074894

namespace A379473

/-- `3^val(A000203(n+1), 3)` -/
def P10065425425913074894.Spec : Prop :=
  ∀ n, (P10065425425913074894.a n : ℤ) = A379473 (n + 1)

end A379473

/-! ## A379473.P15416487291563982519

`A000244(A354100(n+1))`
-/

namespace A379473.P15416487291563982519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 (A354100 (n + 1)).toNat

end

end A379473.P15416487291563982519

namespace A379473

/-- `A000244(A354100(n+1))` -/
def P15416487291563982519.Spec : Prop :=
  ∀ n, P15416487291563982519.a n = A379473 (n + 1)

end A379473

/-! ## A379473.P11357118703739175544

`A038500(A000203(n+1))`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A379473

/-- `A038500(A000203(n+1))` -/
def P11357118703739175544.Spec : Prop :=
  ∀ n, P11357118703739175544.a n = A379473 (n + 1)

theorem P11357118703739175544.correct : P11357118703739175544.Spec := by
  intro n
  simp only [A379473, Nat.add_sub_cancel]

end A379473

/-! ## A379473.P17670067668190953906

`3^val(∑{d}[1+n, #], 3)`
-/

namespace A379473.P17670067668190953906
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ SequenceMachineLib.valuation (∑ d ∈ Nat.divisors (f1 n), d) 3

end

end A379473.P17670067668190953906

namespace A379473

/-- `3^val(∑{d}[1+n, #], 3)` -/
def P17670067668190953906.Spec : Prop :=
  ∀ n, (P17670067668190953906.a n : ℤ) = A379473 (n + 1)

end A379473

/-! ## A379473.P2308230869156870564

`gcd(3^row(n), ∑{d}[n+1, #])`
-/

namespace A379473.P2308230869156870564
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (3 ^ SequenceMachineLib.triRow n) (∑ d ∈ Nat.divisors (f1 n), d)

end

end A379473.P2308230869156870564

namespace A379473

/-- `gcd(3^row(n), ∑{d}[n+1, #])` -/
def P2308230869156870564.Spec : Prop :=
  ∀ n, (P2308230869156870564.a n : ℤ) = A379473 (n + 1)

end A379473

/-! ## A379473.P6919196054877749424

`3^A354100(n+1)`
-/

namespace A379473.P6919196054877749424
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A354100 (n + 1) : ℤ)

end

end A379473.P6919196054877749424

namespace A379473

/-- `3^A354100(n+1)` -/
def P6919196054877749424.Spec : Prop :=
  ∀ n, P6919196054877749424.a n = (A379473 (n + 1) : ℚ)

end A379473

/-! ## A379473.P3493494606135795682

`gcd(A001160(n+1), A098355(n))`
-/

namespace A379473.P3493494606135795682
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001160 (n + 1)) (A098355 n)

end

end A379473.P3493494606135795682

namespace A379473

/-- `gcd(A001160(n+1), A098355(n))` -/
def P3493494606135795682.Spec : Prop :=
  ∀ n, (P3493494606135795682.a n : ℤ) = A379473 (n + 1)

end A379473

/-! ## A379473.P15969957425249025083

`gcd(A000203(n+1), A132171(n))`
-/

namespace A379473.P15969957425249025083
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000203 (n + 1)) (A132171 n)

end

end A379473.P15969957425249025083

namespace A379473

/-- `gcd(A000203(n+1), A132171(n))` -/
def P15969957425249025083.Spec : Prop :=
  ∀ n, (P15969957425249025083.a n : ℤ) = A379473 (n + 1)

end A379473

/-! ## A379473.P7120536903666968001

`A000203(n+1)/A348930(n+1)`
-/

namespace A379473.P7120536903666968001
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (A348930 (n + 1) : ℚ)

end

end A379473.P7120536903666968001

namespace A379473

/-- `A000203(n+1)/A348930(n+1)` -/
def P7120536903666968001.Spec : Prop :=
  ∀ n, P7120536903666968001.a n = (A379473 (n + 1) : ℚ)

end A379473

/-! ## A379473.P1517038136388609082

`A161942(n+1)/A336457(n+1)`
-/

namespace A379473.P1517038136388609082
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A161942 (n + 1) : ℚ) / (A336457 (n + 1) : ℚ)

end

end A379473.P1517038136388609082

namespace A379473

/-- `A161942(n+1)/A336457(n+1)` -/
def P1517038136388609082.Spec : Prop :=
  ∀ n, P1517038136388609082.a n = (A379473 (n + 1) : ℚ)

end A379473

/-! ## A379473.P10076345645898035232

`gcd(A064235(n+1), A074400(n+1))`
-/

namespace A379473.P10076345645898035232
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A064235 (n + 1)) (A074400 (n + 1))

end

end A379473.P10076345645898035232

namespace A379473

/-- `gcd(A064235(n+1), A074400(n+1))` -/
def P10076345645898035232.Spec : Prop :=
  ∀ n, (P10076345645898035232.a n : ℤ) = A379473 (n + 1)

end A379473

/-! ## A379473.P17900709248937199148

`gcd(A072404(n+1), A116607(n+1))`
-/

namespace A379473.P17900709248937199148
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A072404 (n + 1)) (A116607 (n + 1))

end

end A379473.P17900709248937199148

namespace A379473

/-- `gcd(A072404(n+1), A116607(n+1))` -/
def P17900709248937199148.Spec : Prop :=
  ∀ n, (P17900709248937199148.a n : ℤ) = A379473 (n + 1)

end A379473

/-! ## A379473.P14086820580066485299

`A038500(∑{d}[1+n, #])`
-/

namespace A379473.P14086820580066485299
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038500 (∑ d ∈ Nat.divisors (f1 n), d)

end

end A379473.P14086820580066485299

namespace A379473

/-- `A038500(∑{d}[1+n, #])` -/
def P14086820580066485299.Spec : Prop :=
  ∀ n, P14086820580066485299.a n = A379473 (n + 1)

end A379473

/-! ## A379473.P2624722112118202024

`gcd(A000203(n+1), A056449(n))`
-/

namespace A379473.P2624722112118202024
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000203 (n + 1)) (A056449 n)

end

end A379473.P2624722112118202024

namespace A379473

/-- `gcd(A000203(n+1), A056449(n))` -/
def P2624722112118202024.Spec : Prop :=
  ∀ n, (P2624722112118202024.a n : ℤ) = A379473 (n + 1)

end A379473

/-! ## A379473.P4416163965195151260

`gcd(A116607(n+1), A128019(n))`
-/

namespace A379473.P4416163965195151260
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A116607 (n + 1)) (A128019 n)

end

end A379473.P4416163965195151260

namespace A379473

/-- `gcd(A116607(n+1), A128019(n))` -/
def P4416163965195151260.Spec : Prop :=
  ∀ n, (P4416163965195151260.a n : ℤ) = A379473 (n + 1)

end A379473

/-! ## A379473.P72187958984104305

`gcd(A100977(n+1), A125824(n))`
-/

namespace A379473.P72187958984104305
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A100977 (n + 1)) (A125824 n)

end

end A379473.P72187958984104305

namespace A379473

/-- `gcd(A100977(n+1), A125824(n))` -/
def P72187958984104305.Spec : Prop :=
  ∀ n, (P72187958984104305.a n : ℤ) = A379473 (n + 1)

end A379473

/-! ## A379473.P828709473732715259

`gcd(A080338(n+1), A161942(n+1))`
-/

namespace A379473.P828709473732715259
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A080338 (n + 1)) (A161942 (n + 1))

end

end A379473.P828709473732715259

namespace A379473

/-- `gcd(A080338(n+1), A161942(n+1))` -/
def P828709473732715259.Spec : Prop :=
  ∀ n, (P828709473732715259.a n : ℤ) = A379473 (n + 1)

end A379473

/-! ## A379473.P15799210463309846329

`gcd(A161942(n+1), A208131(n))`
-/

namespace A379473.P15799210463309846329
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A161942 (n + 1)) (A208131 n)

end

end A379473.P15799210463309846329

namespace A379473

/-- `gcd(A161942(n+1), A208131(n))` -/
def P15799210463309846329.Spec : Prop :=
  ∀ n, (P15799210463309846329.a n : ℤ) = A379473 (n + 1)

end A379473

/-! ## A379473.P14378131621387762536

`gcd(A026565(n), A161942(n+1))`
-/

namespace A379473.P14378131621387762536
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A026565 n) (A161942 (n + 1))

end

end A379473.P14378131621387762536

namespace A379473

/-- `gcd(A026565(n), A161942(n+1))` -/
def P14378131621387762536.Spec : Prop :=
  ∀ n, (P14378131621387762536.a n : ℤ) = A379473 (n + 1)

end A379473

/-! ## A379473.P17169595490606160487

`gcd(3^n, ∑{d}[n+1, #])`
-/

namespace A379473.P17169595490606160487
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (3 ^ n) (∑ d ∈ Nat.divisors (f1 n), d)

end

end A379473.P17169595490606160487

namespace A379473

/-- `gcd(3^n, ∑{d}[n+1, #])` -/
def P17169595490606160487.Spec : Prop :=
  ∀ n, (P17169595490606160487.a n : ℤ) = A379473 (n + 1)

end A379473

/-!
# A379474: Number of prime factors of the form p^e || n : [p == 1 (mod 8), e == 1 (mod 4)] or [p == 5 (mod 8), e == -1 (mod 4)].

The programs for A379474, the canonical program `A379474.P1393438401902086563` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379474 has offset 1).

The definition of A379474 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 118 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A379474.P18290063237660370476

`and(A250231(A250207(n+1)), A341642(n+1))`
-/

namespace A379474.P18290063237660370476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A250231 (A250207 (n + 1)).toNat) (A341642 (n + 1))

end

end A379474.P18290063237660370476

namespace A379474

/-- `and(A250231(A250207(n+1)), A341642(n+1))` -/
def P18290063237660370476.Spec : Prop :=
  ∀ n, P18290063237660370476.a n = A379474 (n + 1)

end A379474

/-! ## A379474.P137827136688321381

`A007814(7*A319987(n+1))`
-/

namespace A379474.P137827136688321381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (7 * A319987 (n + 1)).toNat

end

end A379474.P137827136688321381

namespace A379474

/-- `A007814(7*A319987(n+1))` -/
def P137827136688321381.Spec : Prop :=
  ∀ n, P137827136688321381.a n = A379474 (n + 1)

end A379474

/-! ## A379474.P2238236317050355178

`A000035(A319987(n+1)+A085413(n+1))`
-/

namespace A379474.P2238236317050355178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A319987 (n + 1) + A085413 (n + 1)).toNat

end

end A379474.P2238236317050355178

namespace A379474

/-- `A000035(A319987(n+1)+A085413(n+1))` -/
def P2238236317050355178.Spec : Prop :=
  ∀ n, P2238236317050355178.a n = A379474 (n + 1)

end A379474

/-! ## A379474.P10253084580666663786

`val(A000010(n+1), A001316(A273013(2*(n+1))))`
-/

namespace A379474.P10253084580666663786
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A000010 (n + 1)).toNat (A001316 (A273013 (2 * (n + 1))).toNat).toNat

end

end A379474.P10253084580666663786

namespace A379474

/-- `val(A000010(n+1), A001316(A273013(2*(n+1))))` -/
def P10253084580666663786.Spec : Prop :=
  ∀ n, (P10253084580666663786.a n : ℤ) = A379474 (n + 1)

end A379474

/-! ## A379474.P1393438401902086563

`A331671(A170818(n+1)^A331671(n+1))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A379474

/-- `A331671(A170818(n+1)^A331671(n+1))` -/
def P1393438401902086563.Spec : Prop :=
  ∀ n, P1393438401902086563.a n = A379474 (n + 1)

theorem P1393438401902086563.correct : P1393438401902086563.Spec := by
  intro n
  simp only [A379474, Nat.add_sub_cancel]

end A379474

/-! ## A379474.P11449040258014469138

`A370813(gcd(A045836(n+1), A099311(n+1)))`
-/

namespace A379474.P11449040258014469138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370813 (Int.gcd (A045836 (n + 1)) (A099311 (n + 1)))

end

end A379474.P11449040258014469138

namespace A379474

/-- `A370813(gcd(A045836(n+1), A099311(n+1)))` -/
def P11449040258014469138.Spec : Prop :=
  ∀ n, P11449040258014469138.a n = A379474 (n + 1)

end A379474

/-!
# A379475: a(n) = 1 if A372565(n) > 1, otherwise 0, where A372565(n) is the greatest common divisor of n, sigma(n) and A003961(n).

The programs for A379475, the canonical program `A379475.P1067079414493059860` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379475 has offset 1).

The definition of A379475 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A379475.P228499043385103924

`char[A372566(n+1)-1]`
-/

namespace A379475.P228499043385103924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372566 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A379475.P228499043385103924

namespace A379475

/-- `char[A372566(n+1)-1]` -/
def P228499043385103924.Spec : Prop :=
  ∀ n, (P228499043385103924.a n : ℤ) = A379475 (n + 1)

end A379475

/-! ## A379475.P1067079414493059860

`n²%A372565(n+1)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A379475

/-- `n²%A372565(n+1)` -/
def P1067079414493059860.Spec : Prop :=
  ∀ n, P1067079414493059860.a n = A379475 (n + 1)

theorem P1067079414493059860.correct : P1067079414493059860.Spec := by
  intro n
  simp only [A379475, Nat.add_sub_cancel]

end A379475

/-! ## A379475.P2227426829434811291

`A352894(A372565(n+1))`
-/

namespace A379475.P2227426829434811291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352894 (A372565 (n + 1)).toNat

end

end A379475.P2227426829434811291

namespace A379475

/-- `A352894(A372565(n+1))` -/
def P2227426829434811291.Spec : Prop :=
  ∀ n, P2227426829434811291.a n = A379475 (n + 1)

end A379475

/-! ## A379475.P16053969529160657776

`A043545(A372565(n+1)-1)`
-/

namespace A379475.P16053969529160657776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043545 (A372565 (n + 1) - 1).toNat

end

end A379475.P16053969529160657776

namespace A379475

/-- `A043545(A372565(n+1)-1)` -/
def P16053969529160657776.Spec : Prop :=
  ∀ n, P16053969529160657776.a n = A379475 (n + 1)

end A379475

/-! ## A379475.P3967993171590064981

`A000007(C(2, A372565(n+1)))`
-/

namespace A379475.P3967993171590064981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (Nat.choose 2 (A372565 (n + 1)).toNat)

end

end A379475.P3967993171590064981

namespace A379475

/-- `A000007(C(2, A372565(n+1)))` -/
def P3967993171590064981.Spec : Prop :=
  ∀ n, P3967993171590064981.a n = A379475 (n + 1)

end A379475

/-! ## A379475.P17201567817440624457

`A000700(C(2, A372565(n+1)))`
-/

namespace A379475.P17201567817440624457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000700 (Nat.choose 2 (A372565 (n + 1)).toNat)

end

end A379475.P17201567817440624457

namespace A379475

/-- `A000700(C(2, A372565(n+1)))` -/
def P17201567817440624457.Spec : Prop :=
  ∀ n, P17201567817440624457.a n = A379475 (n + 1)

end A379475

/-! ## A379475.P16842892354933384219

`A097325(C(5, A372565(n+1))+1)`
-/

namespace A379475.P16842892354933384219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097325 (Nat.choose 5 (A372565 (n + 1)).toNat + 1)

end

end A379475.P16842892354933384219

namespace A379475

/-- `A097325(C(5, A372565(n+1))+1)` -/
def P16842892354933384219.Spec : Prop :=
  ∀ n, P16842892354933384219.a n = A379475 (n + 1)

end A379475

/-! ## A379475.P8529576238466006792

`A379476(n+1)-A379478(n+1)`
-/

namespace A379475.P8529576238466006792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379476 (n + 1) - A379478 (n + 1)

end

end A379475.P8529576238466006792

namespace A379475

/-- `A379476(n+1)-A379478(n+1)` -/
def P8529576238466006792.Spec : Prop :=
  ∀ n, P8529576238466006792.a n = A379475 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8529576238466006792.correct : P8529576238466006792.Spec := by
  intro n
  simp only [A379475, Nat.add_sub_cancel, A379475.P8529576238466006792.a, A379475.P1067079414493059860.a, A372565, A372565.P13131356966692451421.a, A379476, A379476.P3287168906195092096.a, A379478, A379478.P7624876134946239236.a, A000007, A000007.P6599383543502402472.a, A326057, A326057.P18334027102489358810.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A379475

/-! ## A379475.P17091276025960079274

`A323169(10*(8+round(1/A372565(n+1))))`
-/

namespace A379475.P17091276025960079274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323169 (10 * (8 + SequenceMachineLib.roundAway (1 / (A372565 (n + 1) : ℚ)))).toNat

end

end A379475.P17091276025960079274

namespace A379475

/-- `A323169(10*(8+round(1/A372565(n+1))))` -/
def P17091276025960079274.Spec : Prop :=
  ∀ n, P17091276025960079274.a n = A379475 (n + 1)

end A379475

/-! ## A379475.P4142644537448914222

`A055640(A257083(n)%A372565(n+1))`
-/

namespace A379475.P4142644537448914222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055640 (Int.tmod (A257083 n) (A372565 (n + 1))).toNat

end

end A379475.P4142644537448914222

namespace A379475

/-- `A055640(A257083(n)%A372565(n+1))` -/
def P4142644537448914222.Spec : Prop :=
  ∀ n, P4142644537448914222.a n = A379475 (n + 1)

end A379475

/-! ## A379475.P3761879405707334569

`A043545(A372565(n+1)²)`
-/

namespace A379475.P3761879405707334569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043545 (A372565 (n + 1) ^ 2).toNat

end

end A379475.P3761879405707334569

namespace A379475

/-- `A043545(A372565(n+1)²)` -/
def P3761879405707334569.Spec : Prop :=
  ∀ n, P3761879405707334569.a n = A379475 (n + 1)

end A379475

/-! ## A379475.P8636323628588621836

`A268340(2^A372565(n+1))`
-/

namespace A379475.P8636323628588621836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268340 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A372565 (n + 1) : ℤ))).toNat

end

end A379475.P8636323628588621836

namespace A379475

/-- `A268340(2^A372565(n+1))` -/
def P8636323628588621836.Spec : Prop :=
  ∀ n, P8636323628588621836.a n = A379475 (n + 1)

end A379475

/-! ## A379475.P402600475132268852

`A398513(gcd(n+1, A342671(n+1)))%2`
-/

namespace A379475.P402600475132268852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A398513 (Int.gcd (n + 1 : ℤ) (A342671 (n + 1)))) 2

end

end A379475.P402600475132268852

namespace A379475

/-- `A398513(gcd(n+1, A342671(n+1)))%2` -/
def P402600475132268852.Spec : Prop :=
  ∀ n, P402600475132268852.a n = A379475 (n + 1)

end A379475

/-! ## A379475.P10623527822707731366

`A185136(A372565(n+1)+4)`
-/

namespace A379475.P10623527822707731366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185136 (A372565 (n + 1) + 4).toNat

end

end A379475.P10623527822707731366

namespace A379475

/-- `A185136(A372565(n+1)+4)` -/
def P10623527822707731366.Spec : Prop :=
  ∀ n, P10623527822707731366.a n = A379475 (n + 1)

end A379475

/-! ## A379475.P844675643308142117

`A051070(4*A372565(n+1))`
-/

namespace A379475.P844675643308142117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051070 (4 * A372565 (n + 1)).toNat

end

end A379475.P844675643308142117

namespace A379475

/-- `A051070(4*A372565(n+1))` -/
def P844675643308142117.Spec : Prop :=
  ∀ n, P844675643308142117.a n = A379475 (n + 1)

end A379475

/-! ## A379475.P2815095499915489279

`A051493(2^A372565(n+1))`
-/

namespace A379475.P2815095499915489279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051493 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A372565 (n + 1) : ℤ))).toNat

end

end A379475.P2815095499915489279

namespace A379475

/-- `A051493(2^A372565(n+1))` -/
def P2815095499915489279.Spec : Prop :=
  ∀ n, P2815095499915489279.a n = A379475 (n + 1)

end A379475

/-! ## A379475.P9274386285239036722

`A106165(C(A372565(n+1), 2))`
-/

namespace A379475.P9274386285239036722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106165 (Nat.choose (A372565 (n + 1)).toNat 2)

end

end A379475.P9274386285239036722

namespace A379475

/-- `A106165(C(A372565(n+1), 2))` -/
def P9274386285239036722.Spec : Prop :=
  ∀ n, P9274386285239036722.a n = A379475 (n + 1)

end A379475

/-! ## A379475.P5607501523160474804

`A007949(A002144(n+1)*A372565(n+1))`
-/

namespace A379475.P5607501523160474804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007949 (A002144 (n + 1) * A372565 (n + 1)).toNat

end

end A379475.P5607501523160474804

namespace A379475

/-- `A007949(A002144(n+1)*A372565(n+1))` -/
def P5607501523160474804.Spec : Prop :=
  ∀ n, P5607501523160474804.a n = A379475 (n + 1)

end A379475

/-!
# A379476: a(n) = 1 if A326057(n) > 1, otherwise 0, where A326057(n) = gcd(A003961(n)-2n, A003961(n)-sigma(n)).

The programs for A379476, the canonical program `A379476.P3287168906195092096` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379476 has offset 1).

The definition of A379476 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A379476.P7741831908449857323

`Δ[fp[A379477(n+1)]]`
-/

namespace A379476.P7741831908449857323
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379477 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A379476.P7741831908449857323

namespace A379476

/-- `Δ[fp[A379477(n+1)]]` -/
def P7741831908449857323.Spec : Prop :=
  ∀ n, P7741831908449857323.a n = A379476 (n + 1)

end A379476

/-! ## A379476.P9386495939003659783

`char[A379477(1+n)-1]`
-/

namespace A379476.P9386495939003659783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379477 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A379476.P9386495939003659783

namespace A379476

/-- `char[A379477(1+n)-1]` -/
def P9386495939003659783.Spec : Prop :=
  ∀ n, (P9386495939003659783.a n : ℤ) = A379476 (n + 1)

end A379476

/-! ## A379476.P16738808210701676128

`char[lt[1, A326057(1+n)]]`
-/

namespace A379476.P16738808210701676128
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326057 (1 + n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A379476.P16738808210701676128

namespace A379476

/-- `char[lt[1, A326057(1+n)]]` -/
def P16738808210701676128.Spec : Prop :=
  ∀ n, (P16738808210701676128.a n : ℤ) = A379476 (n + 1)

end A379476

/-! ## A379476.P3287168906195092096

`A000007(C(2, A326057(n+1)))`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A379476

/-- `A000007(C(2, A326057(n+1)))` -/
def P3287168906195092096.Spec : Prop :=
  ∀ n, P3287168906195092096.a n = A379476 (n + 1)

theorem P3287168906195092096.correct : P3287168906195092096.Spec := by
  intro n
  simp only [A379476, Nat.add_sub_cancel]

end A379476

/-! ## A379476.P7393191161872959311

`A008483(C(2, A326057(n+1)))`
-/

namespace A379476.P7393191161872959311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008483 (Nat.choose 2 (A326057 (n + 1)).toNat)

end

end A379476.P7393191161872959311

namespace A379476

/-- `A008483(C(2, A326057(n+1)))` -/
def P7393191161872959311.Spec : Prop :=
  ∀ n, P7393191161872959311.a n = A379476 (n + 1)

end A379476

/-! ## A379476.P9166987053099188106

`A379478(n+1)+A379475(n+1)`
-/

namespace A379476.P9166987053099188106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379478 (n + 1) + A379475 (n + 1)

end

end A379476.P9166987053099188106

namespace A379476

/-- `A379478(n+1)+A379475(n+1)` -/
def P9166987053099188106.Spec : Prop :=
  ∀ n, P9166987053099188106.a n = A379476 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9166987053099188106.correct : P9166987053099188106.Spec := by
  intro n
  simp only [A379476, Nat.add_sub_cancel, A379476.P9166987053099188106.a, A379476.P3287168906195092096.a, A000007, A000007.P6599383543502402472.a, A326057, A326057.P18334027102489358810.a, A379475, A379475.P1067079414493059860.a, A379478, A379478.P7624876134946239236.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A372565, A372565.P13131356966692451421.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A379476

/-! ## A379476.P4748438009666384128

`A060576(A326057(n+1))`
-/

namespace A379476.P4748438009666384128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060576 (A326057 (n + 1)).toNat

end

end A379476.P4748438009666384128

namespace A379476

/-- `A060576(A326057(n+1))` -/
def P4748438009666384128.Spec : Prop :=
  ∀ n, P4748438009666384128.a n = A379476 (n + 1)

end A379476

/-! ## A379476.P9080363928524475688

`A005171(A326057(n+1)+1)`
-/

namespace A379476.P9080363928524475688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (A326057 (n + 1) + 1).toNat

end

end A379476.P9080363928524475688

namespace A379476

/-- `A005171(A326057(n+1)+1)` -/
def P9080363928524475688.Spec : Prop :=
  ∀ n, P9080363928524475688.a n = A379476 (n + 1)

end A379476

/-! ## A379476.P2335007159713079405

`A066247(A326057(n+1)+1)`
-/

namespace A379476.P2335007159713079405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066247 (A326057 (n + 1) + 1).toNat

end

end A379476.P2335007159713079405

namespace A379476

/-- `A066247(A326057(n+1)+1)` -/
def P2335007159713079405.Spec : Prop :=
  ∀ n, P2335007159713079405.a n = A379476 (n + 1)

end A379476

/-! ## A379476.P6041203583870812464

`A252742(A326057(n+1)+A326057(n+1)²)`
-/

namespace A379476.P6041203583870812464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252742 (A326057 (n + 1) + A326057 (n + 1) ^ 2).toNat

end

end A379476.P6041203583870812464

namespace A379476

/-- `A252742(A326057(n+1)+A326057(n+1)²)` -/
def P6041203583870812464.Spec : Prop :=
  ∀ n, P6041203583870812464.a n = A379476 (n + 1)

end A379476

/-!
# A379477: Numbers k such that A003961(k)-2k and A003961(k)-sigma(k) have a common divisor > 1, where A003961 is fully multiplicative with a(prime(i)) = prime(i+1), and sigma is the sum of divisors function.

The programs for A379477, the canonical program `A379477.P1420737164069677363` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379477 has offset 1).

The definition of A379477 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A379477.P1420737164069677363

`eq[1, A379476(1+n)]+1`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A379477

/-- `eq[1, A379476(1+n)]+1` -/
def P1420737164069677363.Spec : Prop :=
  ∀ n, (P1420737164069677363.a n : ℤ) = A379477 (n + 1)

theorem P1420737164069677363.correct : P1420737164069677363.Spec := by
  intro n
  simp only [A379477, Nat.add_sub_cancel]

end A379477

/-! ## A379477.P7339608238218431485

`lt[1, A326057(1+n)]+1`
-/

namespace A379477.P7339608238218431485
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326057 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A379477.P7339608238218431485

namespace A379477

/-- `lt[1, A326057(1+n)]+1` -/
def P7339608238218431485.Spec : Prop :=
  ∀ n, (P7339608238218431485.a n : ℤ) = A379477 (n + 1)

end A379477

/-! ## A379477.P11346818361737800861

`filter[A344180(n), A379476(#)]`
-/

namespace A379477.P11346818361737800861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379476 (f1 j).toNat = 1) n)

end

end A379477.P11346818361737800861

namespace A379477

/-- `filter[A344180(n), A379476(#)]` -/
def P11346818361737800861.Spec : Prop :=
  ∀ n, P11346818361737800861.a n = A379477 (n + 1)

end A379477

/-! ## A379477.P2140372713293732072

`∪[A372566(n+1), A379479(n+1)]`
-/

namespace A379477.P2140372713293732072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372566 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379479 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A379477.P2140372713293732072

namespace A379477

/-- `∪[A372566(n+1), A379479(n+1)]` -/
def P2140372713293732072.Spec : Prop :=
  ∀ n, (P2140372713293732072.a n : ℤ) = A379477 (n + 1)

end A379477

/-! ## A379477.P8162081554647172229

`filter[A085971(n+1), A379476(#)]`
-/

namespace A379477.P8162081554647172229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085971 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379476 (f1 j).toNat = 1) n)

end

end A379477.P8162081554647172229

namespace A379477

/-- `filter[A085971(n+1), A379476(#)]` -/
def P8162081554647172229.Spec : Prop :=
  ∀ n, P8162081554647172229.a n = A379477 (n + 1)

end A379477

/-! ## A379477.P3581259705164134640

`filter[A005767(n+1), A379476(#)]`
-/

namespace A379477.P3581259705164134640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005767 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379476 (f1 j).toNat = 1) n)

end

end A379477.P3581259705164134640

namespace A379477

/-- `filter[A005767(n+1), A379476(#)]` -/
def P3581259705164134640.Spec : Prop :=
  ∀ n, P3581259705164134640.a n = A379477 (n + 1)

end A379477

/-! ## A379477.P11579830296861238069

`filter[A057716(n+1), A379476(#)]`
-/

namespace A379477.P11579830296861238069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057716 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379476 (f1 j).toNat = 1) n)

end

end A379477.P11579830296861238069

namespace A379477

/-- `filter[A057716(n+1), A379476(#)]` -/
def P11579830296861238069.Spec : Prop :=
  ∀ n, P11579830296861238069.a n = A379477 (n + 1)

end A379477

/-! ## A379477.P17015819985246292014

`filter[A138591(n+1), A379476(#)]`
-/

namespace A379477.P17015819985246292014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138591 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379476 (f1 j).toNat = 1) n)

end

end A379477.P17015819985246292014

namespace A379477

/-- `filter[A138591(n+1), A379476(#)]` -/
def P17015819985246292014.Spec : Prop :=
  ∀ n, P17015819985246292014.a n = A379477 (n + 1)

end A379477

/-! ## A379477.P15858012152039207801

`filter[A057717(n+1), A379476(#)]`
-/

namespace A379477.P15858012152039207801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057717 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379476 (f1 j).toNat = 1) n)

end

end A379477.P15858012152039207801

namespace A379477

/-- `filter[A057717(n+1), A379476(#)]` -/
def P15858012152039207801.Spec : Prop :=
  ∀ n, P15858012152039207801.a n = A379477 (n + 1)

end A379477

/-! ## A379477.P189967345696550749

`eq[1, A379476(A028310(n))]`
-/

namespace A379477.P189967345696550749
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379476 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A379477.P189967345696550749

namespace A379477

/-- `eq[1, A379476(A028310(n))]` -/
def P189967345696550749.Spec : Prop :=
  ∀ n, (P189967345696550749.a n : ℤ) = A379477 (n + 1)

end A379477

/-! ## A379477.P11439790980825090885

`A020725(eq[1, A379476(n+1)])`
-/

namespace A379477.P11439790980825090885
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379476 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A379477.P11439790980825090885

namespace A379477

/-- `A020725(eq[1, A379476(n+1)])` -/
def P11439790980825090885.Spec : Prop :=
  ∀ n, P11439790980825090885.a n = A379477 (n + 1)

end A379477

/-! ## A379477.P16503821643858082644

`filter[A060000(n+1), A379476(#)]`
-/

namespace A379477.P16503821643858082644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060000 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379476 (f1 j).toNat = 1) n)

end

end A379477.P16503821643858082644

namespace A379477

/-- `filter[A060000(n+1), A379476(#)]` -/
def P16503821643858082644.Spec : Prop :=
  ∀ n, P16503821643858082644.a n = A379477 (n + 1)

end A379477

/-! ## A379477.P695266148860762034

`filter[A078881(n+1), A379476(#)]`
-/

namespace A379477.P695266148860762034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078881 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379476 (f1 j).toNat = 1) n)

end

end A379477.P695266148860762034

namespace A379477

/-- `filter[A078881(n+1), A379476(#)]` -/
def P695266148860762034.Spec : Prop :=
  ∀ n, P695266148860762034.a n = A379477 (n + 1)

end A379477

/-! ## A379477.P7476081051087191765

`filter[A006165(n+1), A379476(#)]`
-/

namespace A379477.P7476081051087191765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006165 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379476 (f1 j).toNat = 1) n)

end

end A379477.P7476081051087191765

namespace A379477

/-- `filter[A006165(n+1), A379476(#)]` -/
def P7476081051087191765.Spec : Prop :=
  ∀ n, P7476081051087191765.a n = A379477 (n + 1)

end A379477

/-! ## A379477.P16946840898530662528

`filter[A019303(n), A379476(#)]`
-/

namespace A379477.P16946840898530662528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019303 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379476 (f1 j).toNat = 1) n)

end

end A379477.P16946840898530662528

namespace A379477

/-- `filter[A019303(n), A379476(#)]` -/
def P16946840898530662528.Spec : Prop :=
  ∀ n, P16946840898530662528.a n = A379477 (n + 1)

end A379477

/-! ## A379477.P12711567199072063963

`filter[A152271(n), A379476(#)]`
-/

namespace A379477.P12711567199072063963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379476 (f1 j).toNat = 1) n)

end

end A379477.P12711567199072063963

namespace A379477

/-- `filter[A152271(n), A379476(#)]` -/
def P12711567199072063963.Spec : Prop :=
  ∀ n, P12711567199072063963.a n = A379477 (n + 1)

end A379477

/-! ## A379477.P14198891385184645416

`filter[A158416(n), A379476(#)]`
-/

namespace A379477.P14198891385184645416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379476 (f1 j).toNat = 1) n)

end

end A379477.P14198891385184645416

namespace A379477

/-- `filter[A158416(n), A379476(#)]` -/
def P14198891385184645416.Spec : Prop :=
  ∀ n, P14198891385184645416.a n = A379477 (n + 1)

end A379477

/-! ## A379477.P13939892160126877771

`filter[A282738(n), A379476(#)]`
-/

namespace A379477.P13939892160126877771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282738 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379476 (f1 j).toNat = 1) n)

end

end A379477.P13939892160126877771

namespace A379477

/-- `filter[A282738(n), A379476(#)]` -/
def P13939892160126877771.Spec : Prop :=
  ∀ n, P13939892160126877771.a n = A379477 (n + 1)

end A379477

/-! ## A379477.P2803758388780024395

`filter[A038459(n+1), A379476(#)]`
-/

namespace A379477.P2803758388780024395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379476 (f1 j).toNat = 1) n)

end

end A379477.P2803758388780024395

namespace A379477

/-- `filter[A038459(n+1), A379476(#)]` -/
def P2803758388780024395.Spec : Prop :=
  ∀ n, P2803758388780024395.a n = A379477 (n + 1)

end A379477

/-! ## A379477.P9035906440346028242

`filter[A174571(n+1), A379476(#)]`
-/

namespace A379477.P9035906440346028242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174571 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379476 (f1 j).toNat = 1) n)

end

end A379477.P9035906440346028242

namespace A379477

/-- `filter[A174571(n+1), A379476(#)]` -/
def P9035906440346028242.Spec : Prop :=
  ∀ n, P9035906440346028242.a n = A379477 (n + 1)

end A379477

/-!
# A379478: a(n) = 1 if the greatest common divisor of n, sigma(n) and A003961(n) is 1 and gcd(A003961(n)-2n, A003961(n)-sigma(n)) > 1, otherwise 0.

The programs for A379478, the canonical program `A379478.P7624876134946239236` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379478 has offset 1).

The definition of A379478 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A379475, A379476, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A379478.P7624876134946239236

`A379476(n+1)-A379475(n+1)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A379478

/-- `A379476(n+1)-A379475(n+1)` -/
def P7624876134946239236.Spec : Prop :=
  ∀ n, P7624876134946239236.a n = A379478 (n + 1)

theorem P7624876134946239236.correct : P7624876134946239236.Spec := by
  intro n
  simp only [A379478, Nat.add_sub_cancel]

end A379478

/-! ## A379478.P12532053571806912911

`Δ[fp[A379479(n+1)]]`
-/

namespace A379478.P12532053571806912911
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379479 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A379478.P12532053571806912911

namespace A379478

/-- `Δ[fp[A379479(n+1)]]` -/
def P12532053571806912911.Spec : Prop :=
  ∀ n, P12532053571806912911.a n = A379478 (n + 1)

end A379478

/-! ## A379478.P1276382769680989829

`char[A379479(1+n)-1]`
-/

namespace A379478.P1276382769680989829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379479 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A379478.P1276382769680989829

namespace A379478

/-- `char[A379479(1+n)-1]` -/
def P1276382769680989829.Spec : Prop :=
  ∀ n, (P1276382769680989829.a n : ℤ) = A379478 (n + 1)

end A379478

/-! ## A379478.P3918191366156459445

`char[abs(A379479(A258076(n))-1)]`
-/

namespace A379478.P3918191366156459445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A379479 (A258076 n).toNat - 1|

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A379478.P3918191366156459445

namespace A379478

/-- `char[abs(A379479(A258076(n))-1)]` -/
def P3918191366156459445.Spec : Prop :=
  ∀ n, (P3918191366156459445.a n : ℤ) = A379478 (n + 1)

end A379478

/-! ## A379478.P11119184689224600695

`floor(A379476(n+1)/A372565(n+1))`
-/

namespace A379478.P11119184689224600695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A379476 (n + 1) : ℚ) / (A372565 (n + 1) : ℚ)⌋

end

end A379478.P11119184689224600695

namespace A379478

/-- `floor(A379476(n+1)/A372565(n+1))` -/
def P11119184689224600695.Spec : Prop :=
  ∀ n, P11119184689224600695.a n = A379478 (n + 1)

end A379478

/-! ## A379478.P11429224266466398129

`A014384(A372565(n+1)-A379476(n+1))`
-/

namespace A379478.P11429224266466398129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014384 (A372565 (n + 1) - A379476 (n + 1)).toNat

end

end A379478.P11429224266466398129

namespace A379478

/-- `A014384(A372565(n+1)-A379476(n+1))` -/
def P11429224266466398129.Spec : Prop :=
  ∀ n, P11429224266466398129.a n = A379478 (n + 1)

end A379478

/-! ## A379478.P1611386914714126775

`A000007(C(A053589(n+1), A326057(n+1)))`
-/

namespace A379478.P1611386914714126775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (Nat.choose (A053589 (n + 1)).toNat (A326057 (n + 1)).toNat)

end

end A379478.P1611386914714126775

namespace A379478

/-- `A000007(C(A053589(n+1), A326057(n+1)))` -/
def P1611386914714126775.Spec : Prop :=
  ∀ n, P1611386914714126775.a n = A379478 (n + 1)

end A379478

/-! ## A379478.P11926748417588549686

`A326057(A168650(n+4))%A326057(n+1)`
-/

namespace A379478.P11926748417588549686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A326057 (A168650 (n + 4)).toNat) (A326057 (n + 1))

end

end A379478.P11926748417588549686

namespace A379478

/-- `A326057(A168650(n+4))%A326057(n+1)` -/
def P11926748417588549686.Spec : Prop :=
  ∀ n, P11926748417588549686.a n = A379478 (n + 1)

end A379478

/-! ## A379478.P246787562686955040

`C(A211110(A326057(n+1)), A027443(n+1))`
-/

namespace A379478.P246787562686955040
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A211110 (A326057 (n + 1)).toNat).toNat (A027443 (n + 1)).toNat

end

end A379478.P246787562686955040

namespace A379478

/-- `C(A211110(A326057(n+1)), A027443(n+1))` -/
def P246787562686955040.Spec : Prop :=
  ∀ n, (P246787562686955040.a n : ℤ) = A379478 (n + 1)

end A379478

/-!
# A379479: Numbers k such that the greatest common divisor of k, sigma(k) and A003961(k) is 1 and gcd(A003961(k)-2k, A003961(k)-sigma(k)) > 1.

The programs for A379479, the canonical program `A379479.P310701363561203726` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379479 has offset 1).

The definition of A379479 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4816 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A379479.P14468397996502479413

`filter[A305901(n+1), A379478(#)]`
-/

namespace A379479.P14468397996502479413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305901 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379478 (f1 j).toNat = 1) n)

end

end A379479.P14468397996502479413

namespace A379479

/-- `filter[A305901(n+1), A379478(#)]` -/
def P14468397996502479413.Spec : Prop :=
  ∀ n, P14468397996502479413.a n = A379479 (n + 1)

end A379479

/-! ## A379479.P10775889330694261386

`filter[A379477(n+1), A379478(#)]`
-/

namespace A379479.P10775889330694261386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379477 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379478 (f1 j).toNat = 1) n)

end

end A379479.P10775889330694261386

namespace A379479

/-- `filter[A379477(n+1), A379478(#)]` -/
def P10775889330694261386.Spec : Prop :=
  ∀ n, P10775889330694261386.a n = A379479 (n + 1)

end A379479

/-! ## A379479.P14877240326095262893

`filter[A344180(n), A379478(#)]`
-/

namespace A379479.P14877240326095262893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379478 (f1 j).toNat = 1) n)

end

end A379479.P14877240326095262893

namespace A379479

/-- `filter[A344180(n), A379478(#)]` -/
def P14877240326095262893.Spec : Prop :=
  ∀ n, P14877240326095262893.a n = A379479 (n + 1)

end A379479

/-! ## A379479.P310701363561203726

`eq[1, A379478(n+1)]+1`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A379479

/-- `eq[1, A379478(n+1)]+1` -/
def P310701363561203726.Spec : Prop :=
  ∀ n, (P310701363561203726.a n : ℤ) = A379479 (n + 1)

theorem P310701363561203726.correct : P310701363561203726.Spec := by
  intro n
  simp only [A379479, Nat.add_sub_cancel]

end A379479

/-! ## A379479.P10939025336846350905

`filter[A319701(n+1), A379478(#)]`
-/

namespace A379479.P10939025336846350905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319701 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379478 (f1 j).toNat = 1) n)

end

end A379479.P10939025336846350905

namespace A379479

/-- `filter[A319701(n+1), A379478(#)]` -/
def P10939025336846350905.Spec : Prop :=
  ∀ n, P10939025336846350905.a n = A379479 (n + 1)

end A379479

/-! ## A379479.P11412561012725501117

`filter[A319702(n+1), A379478(#)]`
-/

namespace A379479.P11412561012725501117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319702 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379478 (f1 j).toNat = 1) n)

end

end A379479.P11412561012725501117

namespace A379479

/-- `filter[A319702(n+1), A379478(#)]` -/
def P11412561012725501117.Spec : Prop :=
  ∀ n, P11412561012725501117.a n = A379479 (n + 1)

end A379479

/-! ## A379479.P15077283362560215077

`filter[A326203(n+1), A379478(#)]`
-/

namespace A379479.P15077283362560215077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326203 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379478 (f1 j).toNat = 1) n)

end

end A379479.P15077283362560215077

namespace A379479

/-- `filter[A326203(n+1), A379478(#)]` -/
def P15077283362560215077.Spec : Prop :=
  ∀ n, P15077283362560215077.a n = A379479 (n + 1)

end A379479

/-! ## A379479.P8078481768848471342

`filter[A346488(n+1), A379478(#)]`
-/

namespace A379479.P8078481768848471342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346488 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379478 (f1 j).toNat = 1) n)

end

end A379479.P8078481768848471342

namespace A379479

/-- `filter[A346488(n+1), A379478(#)]` -/
def P8078481768848471342.Spec : Prop :=
  ∀ n, P8078481768848471342.a n = A379479 (n + 1)

end A379479

/-! ## A379479.P17001519553343565737

`filter[A319357(n+1), A379478(#)]`
-/

namespace A379479.P17001519553343565737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319357 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379478 (f1 j).toNat = 1) n)

end

end A379479.P17001519553343565737

namespace A379479

/-- `filter[A319357(n+1), A379478(#)]` -/
def P17001519553343565737.Spec : Prop :=
  ∀ n, P17001519553343565737.a n = A379479 (n + 1)

end A379479

/-! ## A379479.P10911853031841788004

`filter[A326202(n+1), A379478(#)]`
-/

namespace A379479.P10911853031841788004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326202 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379478 (f1 j).toNat = 1) n)

end

end A379479.P10911853031841788004

namespace A379479

/-- `filter[A326202(n+1), A379478(#)]` -/
def P10911853031841788004.Spec : Prop :=
  ∀ n, P10911853031841788004.a n = A379479 (n + 1)

end A379479

/-! ## A379479.P16401030375697538169

`filter[A305980(n+1), A379478(#)]`
-/

namespace A379479.P16401030375697538169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305980 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379478 (f1 j).toNat = 1) n)

end

end A379479.P16401030375697538169

namespace A379479

/-- `filter[A305980(n+1), A379478(#)]` -/
def P16401030375697538169.Spec : Prop :=
  ∀ n, P16401030375697538169.a n = A379479 (n + 1)

end A379479

/-! ## A379479.P7184663365448854773

`filter[A322810(n+1), A379478(#)]`
-/

namespace A379479.P7184663365448854773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379478 (f1 j).toNat = 1) n)

end

end A379479.P7184663365448854773

namespace A379479

/-- `filter[A322810(n+1), A379478(#)]` -/
def P7184663365448854773.Spec : Prop :=
  ∀ n, P7184663365448854773.a n = A379479 (n + 1)

end A379479

/-! ## A379479.P2269285314164801196

`filter[A326201(n+1), A379478(#)]`
-/

namespace A379479.P2269285314164801196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326201 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379478 (f1 j).toNat = 1) n)

end

end A379479.P2269285314164801196

namespace A379479

/-- `filter[A326201(n+1), A379478(#)]` -/
def P2269285314164801196.Spec : Prop :=
  ∀ n, P2269285314164801196.a n = A379479 (n + 1)

end A379479

/-! ## A379479.P8203687614329173085

`filter[A116451(n), A379478(#)]`
-/

namespace A379479.P8203687614329173085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116451 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379478 (f1 j).toNat = 1) n)

end

end A379479.P8203687614329173085

namespace A379479

/-- `filter[A116451(n), A379478(#)]` -/
def P8203687614329173085.Spec : Prop :=
  ∀ n, P8203687614329173085.a n = A379479 (n + 1)

end A379479

/-! ## A379479.P736256402547681379

`filter[A000414(n+1), A379478(#)]`
-/

namespace A379479.P736256402547681379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000414 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379478 (f1 j).toNat = 1) n)

end

end A379479.P736256402547681379

namespace A379479

/-- `filter[A000414(n+1), A379478(#)]` -/
def P736256402547681379.Spec : Prop :=
  ∀ n, P736256402547681379.a n = A379479 (n + 1)

end A379479

/-! ## A379479.P5559015221062743741

`filter[A005767(n+1), A379478(#)]`
-/

namespace A379479.P5559015221062743741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005767 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379478 (f1 j).toNat = 1) n)

end

end A379479.P5559015221062743741

namespace A379479

/-- `filter[A005767(n+1), A379478(#)]` -/
def P5559015221062743741.Spec : Prop :=
  ∀ n, P5559015221062743741.a n = A379479 (n + 1)

end A379479

/-! ## A379479.P6405477561535483706

`filter[A007412(n+1), A379478(#)]`
-/

namespace A379479.P6405477561535483706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007412 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379478 (f1 j).toNat = 1) n)

end

end A379479.P6405477561535483706

namespace A379479

/-- `filter[A007412(n+1), A379478(#)]` -/
def P6405477561535483706.Spec : Prop :=
  ∀ n, P6405477561535483706.a n = A379479 (n + 1)

end A379479

/-! ## A379479.P13218343822982906608

`filter[A078881(n+1), A379478(#)]`
-/

namespace A379479.P13218343822982906608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078881 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379478 (f1 j).toNat = 1) n)

end

end A379479.P13218343822982906608

namespace A379479

/-- `filter[A078881(n+1), A379478(#)]` -/
def P13218343822982906608.Spec : Prop :=
  ∀ n, P13218343822982906608.a n = A379479 (n + 1)

end A379479

/-! ## A379479.P8327542838667426042

`filter[A166079(n+1), A379478(#)]`
-/

namespace A379479.P8327542838667426042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166079 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379478 (f1 j).toNat = 1) n)

end

end A379479.P8327542838667426042

namespace A379479

/-- `filter[A166079(n+1), A379478(#)]` -/
def P8327542838667426042.Spec : Prop :=
  ∀ n, P8327542838667426042.a n = A379479 (n + 1)

end A379479

/-! ## A379479.P12590268018879707454

`filter[A092942(n+1), A379478(#)]`
-/

namespace A379479.P12590268018879707454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379478 (f1 j).toNat = 1) n)

end

end A379479.P12590268018879707454

namespace A379479

/-- `filter[A092942(n+1), A379478(#)]` -/
def P12590268018879707454.Spec : Prop :=
  ∀ n, P12590268018879707454.a n = A379479 (n + 1)

end A379479

/-!
# A379480: a(n) = 1 if n is twice a square, otherwise 0.

The programs for A379480, the canonical program `A379480.P16859997012465332885` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379480 has offset 0).

The definition of A379480 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A379480.P3614033190564219576

`char[2*n²]`
-/

namespace A379480.P3614033190564219576
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A379480.P3614033190564219576

namespace A379480

/-- `char[2*n²]` -/
def P3614033190564219576.Spec : Prop :=
  ∀ n, (P3614033190564219576.a n : ℤ) = A379480 n

end A379480

/-! ## A379480.P13475744756348465453

`T(n-2,k-1)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=0, a(4)=0`
-/

namespace A379480.P13475744756348465453
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1, 0, 0] fun n a =>
  SequenceMachineLib.triUp2Left a n

end

end A379480.P13475744756348465453

namespace A379480

/-- `T(n-2,k-1)` -/
def P13475744756348465453.Spec : Prop :=
  ∀ n, (P13475744756348465453.a n : ℤ) = A379480 n

end A379480

/-! ## A379480.P13035842189944286704

`Δ[ceil(sqrt(∑[n%2]))]`
-/

namespace A379480.P13035842189944286704
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A379480.P13035842189944286704

namespace A379480

/-- `Δ[ceil(sqrt(∑[n%2]))]` -/
def P13035842189944286704.Spec : Prop :=
  ∀ n, P13035842189944286704.a n = A379480 n

end A379480

/-! ## A379480.P5294175458637074072

`and(1, char[2*n*n])`
-/

namespace A379480.P5294175458637074072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (if ∃ j, f1 j = n then 1 else 0)

end

end A379480.P5294175458637074072

namespace A379480

/-- `and(1, char[2*n*n])` -/
def P5294175458637074072.Spec : Prop :=
  ∀ n, (P5294175458637074072.a n : ℤ) = A379480 n

end A379480

/-! ## A379480.P4513202011899542990

`∏{e}[2*n, log2(gcd(2, #))]`
-/

namespace A379480.P4513202011899542990
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), Real.logb 2 (Nat.gcd 2 (Nat.factorization (f1 n) p) : ℝ)

end

end A379480.P4513202011899542990

namespace A379480

/-- `∏{e}[2*n, log2(gcd(2, #))]` -/
def P4513202011899542990.Spec : Prop :=
  ∀ n, P4513202011899542990.a n = (A379480 n : ℝ)

end A379480

/-! ## A379480.P6476474868589763894

`Δ[fp[2*n²+1]]`
-/

namespace A379480.P6476474868589763894
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ 2 + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A379480.P6476474868589763894

namespace A379480

/-- `Δ[fp[2*n²+1]]` -/
def P6476474868589763894.Spec : Prop :=
  ∀ n, P6476474868589763894.a n = A379480 n

end A379480

/-! ## A379480.P1590337893378067123

`ceil(sin(char[n*2*n]))`
-/

namespace A379480.P1590337893378067123
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sin ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)⌉

end

end A379480.P1590337893378067123

namespace A379480

/-- `ceil(sin(char[n*2*n]))` -/
def P1590337893378067123.Spec : Prop :=
  ∀ n, P1590337893378067123.a n = A379480 n

end A379480

/-! ## A379480.P6368768817633285673

`floor(tan(char[n*2*n]))`
-/

namespace A379480.P6368768817633285673
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.tan ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)⌋

end

end A379480.P6368768817633285673

namespace A379480

/-- `floor(tan(char[n*2*n]))` -/
def P6368768817633285673.Spec : Prop :=
  ∀ n, P6368768817633285673.a n = A379480 n

end A379480

/-! ## A379480.P14426911530840063346

`round(sin(char[n*2*n]))`
-/

namespace A379480.P14426911530840063346
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sin ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))

end

end A379480.P14426911530840063346

namespace A379480

/-- `round(sin(char[n*2*n]))` -/
def P14426911530840063346.Spec : Prop :=
  ∀ n, P14426911530840063346.a n = A379480 n

end A379480

/-! ## A379480.P1628218018548843868

`floor(asin(char[n*2*n]))`
-/

namespace A379480.P1628218018548843868
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.arcsin ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)⌋

end

end A379480.P1628218018548843868

namespace A379480

/-- `floor(asin(char[n*2*n]))` -/
def P1628218018548843868.Spec : Prop :=
  ∀ n, P1628218018548843868.a n = A379480 n

end A379480

/-! ## A379480.P12929571337370559247

`ceil(atan(char[n*2*n]))`
-/

namespace A379480.P12929571337370559247
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arctan ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)⌉

end

end A379480.P12929571337370559247

namespace A379480

/-- `ceil(atan(char[n*2*n]))` -/
def P12929571337370559247.Spec : Prop :=
  ∀ n, P12929571337370559247.a n = A379480 n

end A379480

/-! ## A379480.P6067565568748534608

`round(atan(char[n*2*n]))`
-/

namespace A379480.P6067565568748534608
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.arctan ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))

end

end A379480.P6067565568748534608

namespace A379480

/-- `round(atan(char[n*2*n]))` -/
def P6067565568748534608.Spec : Prop :=
  ∀ n, P6067565568748534608.a n = A379480 n

end A379480

/-! ## A379480.P16748119254814012277

`floor(sinh(char[n*2*n]))`
-/

namespace A379480.P16748119254814012277
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sinh ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)⌋

end

end A379480.P16748119254814012277

namespace A379480

/-- `floor(sinh(char[n*2*n]))` -/
def P16748119254814012277.Spec : Prop :=
  ∀ n, P16748119254814012277.a n = A379480 n

end A379480

/-! ## A379480.P3154623453279831512

`round(sinh(char[n*2*n]))`
-/

namespace A379480.P3154623453279831512
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sinh ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))

end

end A379480.P3154623453279831512

namespace A379480

/-- `round(sinh(char[n*2*n]))` -/
def P3154623453279831512.Spec : Prop :=
  ∀ n, P3154623453279831512.a n = A379480 n

end A379480

/-! ## A379480.P8790835834596272915

`ceil(tanh(char[n*2*n]))`
-/

namespace A379480.P8790835834596272915
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.tanh ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)⌉

end

end A379480.P8790835834596272915

namespace A379480

/-- `ceil(tanh(char[n*2*n]))` -/
def P8790835834596272915.Spec : Prop :=
  ∀ n, P8790835834596272915.a n = A379480 n

end A379480

/-! ## A379480.P1645935230968303202

`round(tanh(char[n*2*n]))`
-/

namespace A379480.P1645935230968303202
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.tanh ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))

end

end A379480.P1645935230968303202

namespace A379480

/-- `round(tanh(char[n*2*n]))` -/
def P1645935230968303202.Spec : Prop :=
  ∀ n, P1645935230968303202.a n = A379480 n

end A379480

/-! ## A379480.P4896124938529032735

`acos(cos(char[n*2*n]))`
-/

namespace A379480.P4896124938529032735
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (2 * n)

open Classical in
def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arccos (Real.cos ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))

end

end A379480.P4896124938529032735

namespace A379480

/-- `acos(cos(char[n*2*n]))` -/
def P4896124938529032735.Spec : Prop :=
  ∀ n, P4896124938529032735.a n = (A379480 n : ℝ)

end A379480

/-! ## A379480.P1389238551899069342

`asin(sin(char[n*2*n]))`
-/

namespace A379480.P1389238551899069342
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (2 * n)

open Classical in
def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arcsin (Real.sin ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))

end

end A379480.P1389238551899069342

namespace A379480

/-- `asin(sin(char[n*2*n]))` -/
def P1389238551899069342.Spec : Prop :=
  ∀ n, P1389238551899069342.a n = (A379480 n : ℝ)

end A379480

/-! ## A379480.P480431097661479108

`atan(tan(char[n*2*n]))`
-/

namespace A379480.P480431097661479108
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (2 * n)

open Classical in
def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (Real.tan ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))

end

end A379480.P480431097661479108

namespace A379480

/-- `atan(tan(char[n*2*n]))` -/
def P480431097661479108.Spec : Prop :=
  ∀ n, P480431097661479108.a n = (A379480 n : ℝ)

end A379480

/-! ## A379480.P16859997012465332885

`∏{e}[2*n, (#+1)%2]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A379480

/-- `∏{e}[2*n, (#+1)%2]` -/
def P16859997012465332885.Spec : Prop :=
  ∀ n, (P16859997012465332885.a n : ℤ) = A379480 n

theorem P16859997012465332885.correct : P16859997012465332885.Spec := by
  intro n
  simp only [A379480]

end A379480

/-!
# A379481: Square of prime-shifted n, or equally, n squared, then prime-shifted one step towards larger primes.

The programs for A379481, the canonical program `A379481.P9717699503514180419` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379481 has offset 1).

The definition of A379481 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A379481.P14926497159072948803

`A003961(n+1)²`
-/

namespace A379481.P14926497159072948803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (n + 1) ^ 2

end

end A379481.P14926497159072948803

namespace A379481

/-- `A003961(n+1)²` -/
def P14926497159072948803.Spec : Prop :=
  ∀ n, P14926497159072948803.a n = A379481 (n + 1)

end A379481

/-! ## A379481.P8477541258625040191

`1/2*(A378231(n+1)+A379482(n+1))`
-/

namespace A379481.P8477541258625040191
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (A378231 (n + 1) + A379482 (n + 1) : ℚ)

end

end A379481.P8477541258625040191

namespace A379481

/-- `1/2*(A378231(n+1)+A379482(n+1))` -/
def P8477541258625040191.Spec : Prop :=
  ∀ n, P8477541258625040191.a n = (A379481 (n + 1) : ℚ)

end A379481

/-! ## A379481.P9717699503514180419

`A016754(A048673(n+1)-1)`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A379481

/-- `A016754(A048673(n+1)-1)` -/
def P9717699503514180419.Spec : Prop :=
  ∀ n, P9717699503514180419.a n = A379481 (n + 1)

theorem P9717699503514180419.correct : P9717699503514180419.Spec := by
  intro n
  simp only [A379481, Nat.add_sub_cancel]

end A379481

/-! ## A379481.P7030459746520058913

`A003961((n+1)²)`
-/

namespace A379481.P7030459746520058913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 ((n + 1) ^ 2)

end

end A379481.P7030459746520058913

namespace A379481

/-- `A003961((n+1)²)` -/
def P7030459746520058913.Spec : Prop :=
  ∀ n, P7030459746520058913.a n = A379481 (n + 1)

end A379481

/-! ## A379481.P2348119811538322055

`(1+A253885(n))²`
-/

namespace A379481.P2348119811538322055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + A253885 n) ^ 2

end

end A379481.P2348119811538322055

namespace A379481

/-- `(1+A253885(n))²` -/
def P2348119811538322055.Spec : Prop :=
  ∀ n, P2348119811538322055.a n = A379481 (n + 1)

end A379481

/-! ## A379481.P17278244362139963274

`(1-A243501(n+1))²`
-/

namespace A379481.P17278244362139963274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A243501 (n + 1)) ^ 2

end

end A379481.P17278244362139963274

namespace A379481

/-- `(1-A243501(n+1))²` -/
def P17278244362139963274.Spec : Prop :=
  ∀ n, P17278244362139963274.a n = A379481 (n + 1)

end A379481

/-! ## A379481.P3770984107135677071

`2*A337336(n+1)-1`
-/

namespace A379481.P3770984107135677071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A337336 (n + 1) - 1

end

end A379481.P3770984107135677071

namespace A379481

/-- `2*A337336(n+1)-1` -/
def P3770984107135677071.Spec : Prop :=
  ∀ n, P3770984107135677071.a n = A379481 (n + 1)

end A379481

/-! ## A379481.P14057187000932027827

`(A336853(n+1)+n+1)²`
-/

namespace A379481.P14057187000932027827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A336853 (n + 1) + (n + 1 : ℤ)) ^ 2

end

end A379481.P14057187000932027827

namespace A379481

/-- `(A336853(n+1)+n+1)²` -/
def P14057187000932027827.Spec : Prop :=
  ∀ n, P14057187000932027827.a n = A379481 (n + 1)

end A379481

/-! ## A379481.P7410281325311197413

`(A191002(n+1)/(n+1))²`
-/

namespace A379481.P7410281325311197413
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A191002 (n + 1) : ℚ) / (n + 1 : ℚ)) ^ 2

end

end A379481.P7410281325311197413

namespace A379481

/-- `(A191002(n+1)/(n+1))²` -/
def P7410281325311197413.Spec : Prop :=
  ∀ n, P7410281325311197413.a n = (A379481 (n + 1) : ℚ)

end A379481

/-! ## A379481.P265442625772457405

`∑{d}[n+1, A346234(#)*A361467((n+1)/#)]`
-/

namespace A379481.P265442625772457405
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A346234 d * A361467 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A379481.P265442625772457405

namespace A379481

/-- `∑{d}[n+1, A346234(#)*A361467((n+1)/#)]` -/
def P265442625772457405.Spec : Prop :=
  ∀ n, P265442625772457405.a n = A379481 (n + 1)

end A379481

/-! ## A379481.P9984765073095484237

`A389909(2*(n+1))²`
-/

namespace A379481.P9984765073095484237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389909 (2 * (n + 1)) ^ 2

end

end A379481.P9984765073095484237

namespace A379481

/-- `A389909(2*(n+1))²` -/
def P9984765073095484237.Spec : Prop :=
  ∀ n, P9984765073095484237.a n = A379481 (n + 1)

end A379481

/-! ## A379481.P5086676382015666942

`A003961(n+1)*A389909(2*(n+1))`
-/

namespace A379481.P5086676382015666942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (n + 1) * A389909 (2 * (n + 1))

end

end A379481.P5086676382015666942

namespace A379481

/-- `A003961(n+1)*A389909(2*(n+1))` -/
def P5086676382015666942.Spec : Prop :=
  ∀ n, P5086676382015666942.a n = A379481 (n + 1)

end A379481

/-! ## A379481.P6037344430192904136

`A243500(A243502(n+1))²`
-/

namespace A379481.P6037344430192904136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243500 (A243502 (n + 1)).toNat ^ 2

end

end A379481.P6037344430192904136

namespace A379481

/-- `A243500(A243502(n+1))²` -/
def P6037344430192904136.Spec : Prop :=
  ∀ n, P6037344430192904136.a n = A379481 (n + 1)

end A379481

/-! ## A379481.P8230722588628590802

`A000265(A045965(n+1))²`
-/

namespace A379481.P8230722588628590802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A045965 (n + 1)).toNat ^ 2

end

end A379481.P8230722588628590802

namespace A379481

/-- `A000265(A045965(n+1))²` -/
def P8230722588628590802.Spec : Prop :=
  ∀ n, P8230722588628590802.a n = A379481 (n + 1)

end A379481

/-! ## A379481.P11985509239652612026

`A280498(A008585(2*n+1))²`
-/

namespace A379481.P11985509239652612026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280498 (A008585 (2 * n + 1)).toNat ^ 2

end

end A379481.P11985509239652612026

namespace A379481

/-- `A280498(A008585(2*n+1))²` -/
def P11985509239652612026.Spec : Prop :=
  ∀ n, P11985509239652612026.a n = A379481 (n + 1)

end A379481

/-! ## A379481.P159408986017187150

`A297166(2*(n+1))²`
-/

namespace A379481.P159408986017187150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297166 (2 * (n + 1)) ^ 2

end

end A379481.P159408986017187150

namespace A379481

/-- `A297166(2*(n+1))²` -/
def P159408986017187150.Spec : Prop :=
  ∀ n, P159408986017187150.a n = A379481 (n + 1)

end A379481

/-! ## A379481.P2070029310717879658

`A297166(2*n+2)*A297166(2*n+2)`
-/

namespace A379481.P2070029310717879658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297166 (2 * n + 2) * A297166 (2 * n + 2)

end

end A379481.P2070029310717879658

namespace A379481

/-- `A297166(2*n+2)*A297166(2*n+2)` -/
def P2070029310717879658.Spec : Prop :=
  ∀ n, P2070029310717879658.a n = A379481 (n + 1)

end A379481

/-! ## A379481.P16127852536482359453

`A016754(A108228(n+1))`
-/

namespace A379481.P16127852536482359453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016754 (A108228 (n + 1)).toNat

end

end A379481.P16127852536482359453

namespace A379481

/-- `A016754(A108228(n+1))` -/
def P16127852536482359453.Spec : Prop :=
  ∀ n, P16127852536482359453.a n = A379481 (n + 1)

end A379481

/-! ## A379481.P14423220040254402781

`A250469(A266646(n+1))²`
-/

namespace A379481.P14423220040254402781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250469 (A266646 (n + 1)).toNat ^ 2

end

end A379481.P14423220040254402781

namespace A379481

/-- `A250469(A266646(n+1))²` -/
def P14423220040254402781.Spec : Prop :=
  ∀ n, P14423220040254402781.a n = A379481 (n + 1)

end A379481

/-! ## A379481.P8298611968884487396

`(1-A266646(2*(n+1)))²`
-/

namespace A379481.P8298611968884487396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A266646 (2 * (n + 1))) ^ 2

end

end A379481.P8298611968884487396

namespace A379481

/-- `(1-A266646(2*(n+1)))²` -/
def P8298611968884487396.Spec : Prop :=
  ∀ n, P8298611968884487396.a n = A379481 (n + 1)

end A379481

/-!
# A379482: a(n) = sigma(A003961(n^2)), where A003961 is fully multiplicative with a(prime(i)) = prime(i+1), and sigma is the sum of divisors function.

The programs for A379482, the canonical program `A379482.P7552146915512457481` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379482 has offset 1).

The definition of A379482 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000203(A003961((n+1)²))` (program `A379482.P7552146915512457481`, by `A379482.P7552146915512457481.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A379482.P18085503299487772929

`2*A379481(n+1)-A378231(n+1)`
-/

namespace A379482.P18085503299487772929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A379481 (n + 1) - A378231 (n + 1)

end

end A379482.P18085503299487772929

namespace A379482

/-- `2*A379481(n+1)-A378231(n+1)` -/
def P18085503299487772929.Spec : Prop :=
  ∀ n, P18085503299487772929.a n = A379482 (n + 1)

end A379482

/-! ## A379482.P13957531491932359090

`A379223(A048673(n+1))`
-/

namespace A379482.P13957531491932359090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379223 (A048673 (n + 1)).toNat

end

end A379482.P13957531491932359090

namespace A379482

/-- `A379223(A048673(n+1))` -/
def P13957531491932359090.Spec : Prop :=
  ∀ n, P13957531491932359090.a n = A379482 (n + 1)

end A379482

/-! ## A379482.P15808529635371321051

`A003973(A000290(n+1))`
-/

namespace A379482.P15808529635371321051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003973 (A000290 (n + 1)).toNat

end

end A379482.P15808529635371321051

namespace A379482

/-- `A003973(A000290(n+1))` -/
def P15808529635371321051.Spec : Prop :=
  ∀ n, P15808529635371321051.a n = A379482 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15808529635371321051.correct : P15808529635371321051.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A379482] [A379482.P15808529635371321051.a, A379482.P7552146915512457481.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000290, A000290.P12206242496348924484.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A003973, A003973.P4846480468008244812.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a]

end A379482

/-! ## A379482.P4959075219289162153

`A000203(A379481(n+1))`
-/

namespace A379482.P4959075219289162153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A379481 (n + 1)).toNat

end

end A379482.P4959075219289162153

namespace A379482

/-- `A000203(A379481(n+1))` -/
def P4959075219289162153.Spec : Prop :=
  ∀ n, P4959075219289162153.a n = A379482 (n + 1)

end A379482

/-! ## A379482.P7552146915512457481

`A000203(A003961((n+1)²))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A379482

/-- `A000203(A003961((n+1)²))` -/
def P7552146915512457481.Spec : Prop :=
  ∀ n, P7552146915512457481.a n = A379482 (n + 1)

theorem P7552146915512457481.correct : P7552146915512457481.Spec := by
  intro n
  simp only [A379482, Nat.add_sub_cancel]

end A379482

/-! ## A379482.P16565472628730003586

`A065764(A003961(n+1))`
-/

namespace A379482.P16565472628730003586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065764 (A003961 (n + 1)).toNat

end

end A379482.P16565472628730003586

namespace A379482

/-- `A065764(A003961(n+1))` -/
def P16565472628730003586.Spec : Prop :=
  ∀ n, P16565472628730003586.a n = A379482 (n + 1)

end A379482

/-! ## A379482.P10428317579002501140

`A003973((n+1)²)`
-/

namespace A379482.P10428317579002501140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003973 ((n + 1) ^ 2)

end

end A379482.P10428317579002501140

namespace A379482

/-- `A003973((n+1)²)` -/
def P10428317579002501140.Spec : Prop :=
  ∀ n, P10428317579002501140.a n = A379482 (n + 1)

end A379482

/-! ## A379482.P2682332955358688388

`A389076((n+1)²)+1`
-/

namespace A379482.P2682332955358688388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389076 ((n + 1) ^ 2) + 1

end

end A379482.P2682332955358688388

namespace A379482

/-- `A389076((n+1)²)+1` -/
def P2682332955358688388.Spec : Prop :=
  ∀ n, P2682332955358688388.a n = A379482 (n + 1)

end A379482

/-! ## A379482.P933832396684090059

`A341528((n+1)²)/(n+1)²`
-/

namespace A379482.P933832396684090059
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A341528 ((n + 1) ^ 2) : ℚ) / ((n + 1) ^ 2 : ℚ)

end

end A379482.P933832396684090059

namespace A379482

/-- `A341528((n+1)²)/(n+1)²` -/
def P933832396684090059.Spec : Prop :=
  ∀ n, P933832396684090059.a n = (A379482 (n + 1) : ℚ)

end A379482

/-! ## A379482.P14704258795904083870

`∑{d}[A379481(n+1), #]`
-/

namespace A379482.P14704258795904083870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379481 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A379482.P14704258795904083870

namespace A379482

/-- `∑{d}[A379481(n+1), #]` -/
def P14704258795904083870.Spec : Prop :=
  ∀ n, (P14704258795904083870.a n : ℤ) = A379482 (n + 1)

end A379482

/-!
# A379483: a(n) is the number of trailing 1-bits in the binary representation of sigma(A003961(n^2)), where A003961 is fully multiplicative with a(prime(i)) = prime(i+1), and sigma is the sum of divisors function.

The programs for A379483, the canonical program `A379483.P10370958527501415734` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379483 has offset 1).

The definition of A379483 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A379483.P5143400977206172899

`A379222(A048673(n+1))`
-/

namespace A379483.P5143400977206172899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379222 (A048673 (n + 1)).toNat

end

end A379483.P5143400977206172899

namespace A379483

/-- `A379222(A048673(n+1))` -/
def P5143400977206172899.Spec : Prop :=
  ∀ n, P5143400977206172899.a n = A379483 (n + 1)

end A379483

/-! ## A379483.P10370958527501415734

`A007814(1+A379482(n+1))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A379483

/-- `A007814(1+A379482(n+1))` -/
def P10370958527501415734.Spec : Prop :=
  ∀ n, P10370958527501415734.a n = A379483 (n + 1)

theorem P10370958527501415734.correct : P10370958527501415734.Spec := by
  intro n
  simp only [A379483, Nat.add_sub_cancel]

end A379483

/-! ## A379483.P12980096649234142121

`val(A337338(n+1), 2)`
-/

namespace A379483.P12980096649234142121
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A337338 (n + 1)).toNat 2

end

end A379483.P12980096649234142121

namespace A379483

/-- `val(A337338(n+1), 2)` -/
def P12980096649234142121.Spec : Prop :=
  ∀ n, (P12980096649234142121.a n : ℤ) = A379483 (n + 1)

end A379483

/-! ## A379483.P13568906665852327130

`val(A379482(n+1)+1, 2)`
-/

namespace A379483.P13568906665852327130
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A379482 (n + 1) + 1).toNat 2

end

end A379483.P13568906665852327130

namespace A379483

/-- `val(A379482(n+1)+1, 2)` -/
def P13568906665852327130.Spec : Prop :=
  ∀ n, (P13568906665852327130.a n : ℤ) = A379483 (n + 1)

end A379483

/-! ## A379483.P12049890627987512534

`A378999(A003961(n+1))`
-/

namespace A379483.P12049890627987512534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378999 (A003961 (n + 1)).toNat

end

end A379483.P12049890627987512534

namespace A379483

/-- `A378999(A003961(n+1))` -/
def P12049890627987512534.Spec : Prop :=
  ∀ n, P12049890627987512534.a n = A379483 (n + 1)

end A379483

/-! ## A379483.P10910504776233903740

`A033273(gcd(A164587(n+4), A337338(n+1)))`
-/

namespace A379483.P10910504776233903740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033273 (Int.gcd (A164587 (n + 4)) (A337338 (n + 1)))

end

end A379483.P10910504776233903740

namespace A379483

/-- `A033273(gcd(A164587(n+4), A337338(n+1)))` -/
def P10910504776233903740.Spec : Prop :=
  ∀ n, P10910504776233903740.a n = A379483 (n + 1)

end A379483

/-!
# A379484: a(n) is the highest power of 3 dividing sigma(A003961(n^2)), where A003961 is fully multiplicative with a(prime(i)) = prime(i+1), and sigma is the sum of divisors function.

The programs for A379484, the canonical program `A379484.P7184658253164234511` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379484 has offset 1).

The definition of A379484 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A379484.P7184658253164234511

`A379473(A379481(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A379484

/-- `A379473(A379481(n+1))` -/
def P7184658253164234511.Spec : Prop :=
  ∀ n, P7184658253164234511.a n = A379484 (n + 1)

theorem P7184658253164234511.correct : P7184658253164234511.Spec := by
  intro n
  simp only [A379484, Nat.add_sub_cancel]

end A379484

/-! ## A379484.P8471779064435167738

`gcd(9, A065764(A003961(n+1)))`
-/

namespace A379484.P8471779064435167738
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 9 (A065764 (A003961 (n + 1)).toNat)

end

end A379484.P8471779064435167738

namespace A379484

/-- `gcd(9, A065764(A003961(n+1)))` -/
def P8471779064435167738.Spec : Prop :=
  ∀ n, (P8471779064435167738.a n : ℤ) = A379484 (n + 1)

end A379484

/-! ## A379484.P914629455114472562

`gcd(A080338(n+1), A379482(n+1))`
-/

namespace A379484.P914629455114472562
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A080338 (n + 1)) (A379482 (n + 1))

end

end A379484.P914629455114472562

namespace A379484

/-- `gcd(A080338(n+1), A379482(n+1))` -/
def P914629455114472562.Spec : Prop :=
  ∀ n, (P914629455114472562.a n : ℤ) = A379484 (n + 1)

end A379484

/-! ## A379484.P18154487753163336460

`gcd(A175806(n), A379482(n+1))`
-/

namespace A379484.P18154487753163336460
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A175806 n) (A379482 (n + 1))

end

end A379484.P18154487753163336460

namespace A379484

/-- `gcd(A175806(n), A379482(n+1))` -/
def P18154487753163336460.Spec : Prop :=
  ∀ n, (P18154487753163336460.a n : ℤ) = A379484 (n + 1)

end A379484

/-! ## A379484.P14652953441244347170

`gcd(A026549(n), A379482(n+1))`
-/

namespace A379484.P14652953441244347170
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A026549 n) (A379482 (n + 1))

end

end A379484.P14652953441244347170

namespace A379484

/-- `gcd(A026549(n), A379482(n+1))` -/
def P14652953441244347170.Spec : Prop :=
  ∀ n, (P14652953441244347170.a n : ℤ) = A379484 (n + 1)

end A379484

/-! ## A379484.P7515945508539848612

`gcd(A026097(n), A379482(n+1))`
-/

namespace A379484.P7515945508539848612
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A026097 n) (A379482 (n + 1))

end

end A379484.P7515945508539848612

namespace A379484

/-- `gcd(A026097(n), A379482(n+1))` -/
def P7515945508539848612.Spec : Prop :=
  ∀ n, (P7515945508539848612.a n : ℤ) = A379484 (n + 1)

end A379484

/-! ## A379484.P13761397237642594129

`gcd(A000244(n), A379482(n+1))`
-/

namespace A379484.P13761397237642594129
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000244 n) (A379482 (n + 1))

end

end A379484.P13761397237642594129

namespace A379484

/-- `gcd(A000244(n), A379482(n+1))` -/
def P13761397237642594129.Spec : Prop :=
  ∀ n, (P13761397237642594129.a n : ℤ) = A379484 (n + 1)

end A379484

/-! ## A379484.P5711867970933422594

`gcd(A003973((n+1)²), A165830(n+1))`
-/

namespace A379484.P5711867970933422594
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003973 ((n + 1) ^ 2)) (A165830 (n + 1))

end

end A379484.P5711867970933422594

namespace A379484

/-- `gcd(A003973((n+1)²), A165830(n+1))` -/
def P5711867970933422594.Spec : Prop :=
  ∀ n, (P5711867970933422594.a n : ℤ) = A379484 (n + 1)

end A379484

/-!
# A379485: a(n) = 1 if gcd(n,A003961(n))*gcd(sigma(n),A276086(n)) is equal to gcd(n,A276086(n))*gcd(sigma(n),A003961(n)), otherwise 0, where A003961 is fully multiplicative with a(prime(i)) = prime(i+1), and A276086 is the primorial base exp-function.

The programs for A379485, the canonical program `A379485.P4633836280962340645` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379485 has offset 1).

The definition of A379485 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A379485.P8296896691015362525

`Δ[fp[A379486(n+1)]]`
-/

namespace A379485.P8296896691015362525
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379486 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A379485.P8296896691015362525

namespace A379485

/-- `Δ[fp[A379486(n+1)]]` -/
def P8296896691015362525.Spec : Prop :=
  ∀ n, P8296896691015362525.a n = A379485 (n + 1)

end A379485

/-! ## A379485.P4633836280962340645

`C(3, lcm(6, A379489(n+1)))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A379485

/-- `C(3, lcm(6, A379489(n+1)))` -/
def P4633836280962340645.Spec : Prop :=
  ∀ n, (P4633836280962340645.a n : ℤ) = A379485 (n + 1)

theorem P4633836280962340645.correct : P4633836280962340645.Spec := by
  intro n
  simp only [A379485, Nat.add_sub_cancel]

end A379485

/-! ## A379485.P17900907311340799940

`∏{d}[A379489(1+n), A001222(#)]`
-/

namespace A379485.P17900907311340799940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379489 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A001222 d

end

end A379485.P17900907311340799940

namespace A379485

/-- `∏{d}[A379489(1+n), A001222(#)]` -/
def P17900907311340799940.Spec : Prop :=
  ∀ n, P17900907311340799940.a n = A379485 (n + 1)

end A379485

/-! ## A379485.P4954028297536907680

`∏{d}[A379489(n+1), A010051(#)]`
-/

namespace A379485.P4954028297536907680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379489 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A010051 d

end

end A379485.P4954028297536907680

namespace A379485

/-- `∏{d}[A379489(n+1), A010051(#)]` -/
def P4954028297536907680.Spec : Prop :=
  ∀ n, P4954028297536907680.a n = A379485 (n + 1)

end A379485

/-! ## A379485.P18128773526858046018

`A001222(gcd(A005384(n+1), A379489(n+1)))`
-/

namespace A379485.P18128773526858046018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (Int.gcd (A005384 (n + 1)) (A379489 (n + 1)))

end

end A379485.P18128773526858046018

namespace A379485

/-- `A001222(gcd(A005384(n+1), A379489(n+1)))` -/
def P18128773526858046018.Spec : Prop :=
  ∀ n, P18128773526858046018.a n = A379485 (n + 1)

end A379485

/-! ## A379485.P2621688940102221926

`A000007(lcm(2, A379489(n+1)))`
-/

namespace A379485.P2621688940102221926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (Int.lcm 2 (A379489 (n + 1)))

end

end A379485.P2621688940102221926

namespace A379485

/-- `A000007(lcm(2, A379489(n+1)))` -/
def P2621688940102221926.Spec : Prop :=
  ∀ n, P2621688940102221926.a n = A379485 (n + 1)

end A379485

/-! ## A379485.P2772569884576934128

`∏{d}[A379489(n+1), A029837(#)]`
-/

namespace A379485.P2772569884576934128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379489 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A029837 d

end

end A379485.P2772569884576934128

namespace A379485

/-- `∏{d}[A379489(n+1), A029837(#)]` -/
def P2772569884576934128.Spec : Prop :=
  ∀ n, P2772569884576934128.a n = A379485 (n + 1)

end A379485

/-! ## A379485.P11787864390733350714

`∏{d}[A379489(n+1), A106002(#)]`
-/

namespace A379485.P11787864390733350714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379489 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A106002 d

end

end A379485.P11787864390733350714

namespace A379485

/-- `∏{d}[A379489(n+1), A106002(#)]` -/
def P11787864390733350714.Spec : Prop :=
  ∀ n, P11787864390733350714.a n = A379485 (n + 1)

end A379485

/-! ## A379485.P10033336451478734465

`∏{d}[A379489(n+1), A185114(#)]`
-/

namespace A379485.P10033336451478734465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379489 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A185114 d

end

end A379485.P10033336451478734465

namespace A379485

/-- `∏{d}[A379489(n+1), A185114(#)]` -/
def P10033336451478734465.Spec : Prop :=
  ∀ n, P10033336451478734465.a n = A379485 (n + 1)

end A379485

/-! ## A379485.P5559743083038059073

`A379480(A379489(n+1)²)`
-/

namespace A379485.P5559743083038059073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379480 (A379489 (n + 1) ^ 2).toNat

end

end A379485.P5559743083038059073

namespace A379485

/-- `A379480(A379489(n+1)²)` -/
def P5559743083038059073.Spec : Prop :=
  ∀ n, P5559743083038059073.a n = A379485 (n + 1)

end A379485

/-!
# A379486: Numbers k for which gcd(k,A003961(k))*gcd(sigma(k),A276086(k)) is equal to gcd(k,A276086(k))*gcd(sigma(k),A003961(k)), where A003961(n) is fully multiplicative with a(prime(i)) = prime(i+1), and A276086 is the primorial base exp-function.

The programs for A379486, the canonical program `A379486.P15785401160869906491` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379486 has offset 1).

The definition of A379486 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7747 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A379486.P15785401160869906491

`record[(n+1)*A379485(n+1)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A379486

/-- `record[(n+1)*A379485(n+1)]` -/
def P15785401160869906491.Spec : Prop :=
  ∀ n, P15785401160869906491.a n = A379486 (n + 1)

theorem P15785401160869906491.correct : P15785401160869906491.Spec := by
  intro n
  simp only [A379486, Nat.add_sub_cancel]

end A379486

/-! ## A379486.P17041599076853769185

`filter[A318500(n+1), A379485(#)]`
-/

namespace A379486.P17041599076853769185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318500 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379485 (f1 j).toNat = 1) n)

end

end A379486.P17041599076853769185

namespace A379486

/-- `filter[A318500(n+1), A379485(#)]` -/
def P17041599076853769185.Spec : Prop :=
  ∀ n, P17041599076853769185.a n = A379486 (n + 1)

end A379486

/-! ## A379486.P17048995529797492971

`eq[1, A379485(n+1)]+1`
-/

namespace A379486.P17048995529797492971
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379485 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A379486.P17048995529797492971

namespace A379486

/-- `eq[1, A379485(n+1)]+1` -/
def P17048995529797492971.Spec : Prop :=
  ∀ n, (P17048995529797492971.a n : ℤ) = A379486 (n + 1)

end A379486

/-! ## A379486.P14157720310792880003

`filter[A319701(n+1), A379485(#)]`
-/

namespace A379486.P14157720310792880003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319701 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379485 (f1 j).toNat = 1) n)

end

end A379486.P14157720310792880003

namespace A379486

/-- `filter[A319701(n+1), A379485(#)]` -/
def P14157720310792880003.Spec : Prop :=
  ∀ n, P14157720310792880003.a n = A379486 (n + 1)

end A379486

/-! ## A379486.P16822924439961940149

`filter[A326203(n+1), A379485(#)]`
-/

namespace A379486.P16822924439961940149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326203 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379485 (f1 j).toNat = 1) n)

end

end A379486.P16822924439961940149

namespace A379486

/-- `filter[A326203(n+1), A379485(#)]` -/
def P16822924439961940149.Spec : Prop :=
  ∀ n, P16822924439961940149.a n = A379486 (n + 1)

end A379486

/-! ## A379486.P12044241687476716503

`filter[A326202(n+1), A379485(#)]`
-/

namespace A379486.P12044241687476716503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326202 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379485 (f1 j).toNat = 1) n)

end

end A379486.P12044241687476716503

namespace A379486

/-- `filter[A326202(n+1), A379485(#)]` -/
def P12044241687476716503.Spec : Prop :=
  ∀ n, P12044241687476716503.a n = A379486 (n + 1)

end A379486

/-! ## A379486.P16901220516099920173

`filter[A322810(n+1), A379485(#)]`
-/

namespace A379486.P16901220516099920173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379485 (f1 j).toNat = 1) n)

end

end A379486.P16901220516099920173

namespace A379486

/-- `filter[A322810(n+1), A379485(#)]` -/
def P16901220516099920173.Spec : Prop :=
  ∀ n, P16901220516099920173.a n = A379486 (n + 1)

end A379486

/-! ## A379486.P11483083696477955030

`filter[A326201(n+1), A379485(#)]`
-/

namespace A379486.P11483083696477955030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326201 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379485 (f1 j).toNat = 1) n)

end

end A379486.P11483083696477955030

namespace A379486

/-- `filter[A326201(n+1), A379485(#)]` -/
def P11483083696477955030.Spec : Prop :=
  ∀ n, P11483083696477955030.a n = A379486 (n + 1)

end A379486

/-! ## A379486.P13750403304260756415

`eq[0, A379489(n+1)]+1`
-/

namespace A379486.P13750403304260756415
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379489 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A379486.P13750403304260756415

namespace A379486

/-- `eq[0, A379489(n+1)]+1` -/
def P13750403304260756415.Spec : Prop :=
  ∀ n, (P13750403304260756415.a n : ℤ) = A379486 (n + 1)

end A379486

/-! ## A379486.P10209045035085931699

`eq[A379487(n+1), A379488(n+1)]+1`
-/

namespace A379486.P10209045035085931699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379487 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379488 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A379486.P10209045035085931699

namespace A379486

/-- `eq[A379487(n+1), A379488(n+1)]+1` -/
def P10209045035085931699.Spec : Prop :=
  ∀ n, (P10209045035085931699.a n : ℤ) = A379486 (n + 1)

end A379486

/-! ## A379486.P894600186226085041

`filter[A004773(n+1), A379485(#)]`
-/

namespace A379486.P894600186226085041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004773 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379485 (f1 j).toNat = 1) n)

end

end A379486.P894600186226085041

namespace A379486

/-- `filter[A004773(n+1), A379485(#)]` -/
def P894600186226085041.Spec : Prop :=
  ∀ n, P894600186226085041.a n = A379486 (n + 1)

end A379486

/-! ## A379486.P16389192163351923864

`filter[A071959(n+1), A379485(#)]`
-/

namespace A379486.P16389192163351923864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071959 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379485 (f1 j).toNat = 1) n)

end

end A379486.P16389192163351923864

namespace A379486

/-- `filter[A071959(n+1), A379485(#)]` -/
def P16389192163351923864.Spec : Prop :=
  ∀ n, P16389192163351923864.a n = A379486 (n + 1)

end A379486

/-! ## A379486.P15326253892504105162

`filter[A332057(n+1), A379485(#)]`
-/

namespace A379486.P15326253892504105162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332057 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379485 (f1 j).toNat = 1) n)

end

end A379486.P15326253892504105162

namespace A379486

/-- `filter[A332057(n+1), A379485(#)]` -/
def P15326253892504105162.Spec : Prop :=
  ∀ n, P15326253892504105162.a n = A379486 (n + 1)

end A379486

/-! ## A379486.P13122395231993698018

`filter[A153343(n+2), A379485(#)]`
-/

namespace A379486.P13122395231993698018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153343 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379485 (f1 j).toNat = 1) n)

end

end A379486.P13122395231993698018

namespace A379486

/-- `filter[A153343(n+2), A379485(#)]` -/
def P13122395231993698018.Spec : Prop :=
  ∀ n, P13122395231993698018.a n = A379486 (n + 1)

end A379486

/-! ## A379486.P12778996468722701959

`filter[A065090(n+1), A379485(#)]`
-/

namespace A379486.P12778996468722701959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379485 (f1 j).toNat = 1) n)

end

end A379486.P12778996468722701959

namespace A379486

/-- `filter[A065090(n+1), A379485(#)]` -/
def P12778996468722701959.Spec : Prop :=
  ∀ n, P12778996468722701959.a n = A379486 (n + 1)

end A379486

/-! ## A379486.P3411652171476449127

`filter[A171581(n+1), A379485(#)]`
-/

namespace A379486.P3411652171476449127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171581 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379485 (f1 j).toNat = 1) n)

end

end A379486.P3411652171476449127

namespace A379486

/-- `filter[A171581(n+1), A379485(#)]` -/
def P3411652171476449127.Spec : Prop :=
  ∀ n, P3411652171476449127.a n = A379486 (n + 1)

end A379486

/-! ## A379486.P7642015820810837489

`filter[A338924(n+1), A379485(#)]`
-/

namespace A379486.P7642015820810837489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338924 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379485 (f1 j).toNat = 1) n)

end

end A379486.P7642015820810837489

namespace A379486

/-- `filter[A338924(n+1), A379485(#)]` -/
def P7642015820810837489.Spec : Prop :=
  ∀ n, P7642015820810837489.a n = A379486 (n + 1)

end A379486

/-! ## A379486.P8514009017794183168

`filter[A073900(n+1), A379485(#)]`
-/

namespace A379486.P8514009017794183168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379485 (f1 j).toNat = 1) n)

end

end A379486.P8514009017794183168

namespace A379486

/-- `filter[A073900(n+1), A379485(#)]` -/
def P8514009017794183168.Spec : Prop :=
  ∀ n, P8514009017794183168.a n = A379486 (n + 1)

end A379486

/-! ## A379486.P148147200902013031

`filter[A073899(n+1), A379485(#)]`
-/

namespace A379486.P148147200902013031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073899 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379485 (f1 j).toNat = 1) n)

end

end A379486.P148147200902013031

namespace A379486

/-- `filter[A073899(n+1), A379485(#)]` -/
def P148147200902013031.Spec : Prop :=
  ∀ n, P148147200902013031.a n = A379486 (n + 1)

end A379486

/-! ## A379486.P17667761719102223642

`filter[A275974(n+2), A379485(#)]`
-/

namespace A379486.P17667761719102223642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275974 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379485 (f1 j).toNat = 1) n)

end

end A379486.P17667761719102223642

namespace A379486

/-- `filter[A275974(n+2), A379485(#)]` -/
def P17667761719102223642.Spec : Prop :=
  ∀ n, P17667761719102223642.a n = A379486 (n + 1)

end A379486

/-!
# A379487: a(n) = gcd(n,A003961(n)) * gcd(sigma(n),A276086(n)), where A003961 is fully multiplicative with a(prime(i)) = prime(i+1), and A276086 is the primorial base exp-function.

The programs for A379487, the canonical program `A379487.P11509981562223596240` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379487 has offset 1).

The definition of A379487 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(n+1, A003961(n+1))*gcd(A000203(n+1), A276086(n+1))` (program `A379487.P11509981562223596240`, by `A379487.P11509981562223596240.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A379487.P12657790085953164597

`A322361(n+1)*A324644(n+1)`
-/

namespace A379487.P12657790085953164597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322361 (n + 1) * A324644 (n + 1)

end

end A379487.P12657790085953164597

namespace A379487

/-- `A322361(n+1)*A324644(n+1)` -/
def P12657790085953164597.Spec : Prop :=
  ∀ n, P12657790085953164597.a n = A379487 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12657790085953164597.correct : P12657790085953164597.Spec := by
  intro n
  simp only [A379487, Nat.add_sub_cancel, A379487.P12657790085953164597.a, A379487.P11509981562223596240.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A276086, A276086.P2628529171982043184.a, A322361, A322361.P3851522847531199506.a, A324644, A324644.P14423492273909074289.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A257993, A257993.P18260690725132556195.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A379487

/-! ## A379487.P11509981562223596240

`gcd(n+1, A003961(n+1))*gcd(A000203(n+1), A276086(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A379487

/-- `gcd(n+1, A003961(n+1))*gcd(A000203(n+1), A276086(n+1))` -/
def P11509981562223596240.Spec : Prop :=
  ∀ n, (P11509981562223596240.a n : ℤ) = A379487 (n + 1)

theorem P11509981562223596240.correct : P11509981562223596240.Spec := by
  intro n
  simp only [A379487, Nat.add_sub_cancel]

end A379487

/-! ## A379487.P9996956064294549166

`A379489(n+1)+A379488(n+1)`
-/

namespace A379487.P9996956064294549166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379489 (n + 1) + A379488 (n + 1)

end

end A379487.P9996956064294549166

namespace A379487

/-- `A379489(n+1)+A379488(n+1)` -/
def P9996956064294549166.Spec : Prop :=
  ∀ n, P9996956064294549166.a n = A379487 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9996956064294549166.correct : P9996956064294549166.Spec := by
  intro n
  simp only [A379487, Nat.add_sub_cancel, A379487.P9996956064294549166.a, A379487.P11509981562223596240.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A276086, A276086.P2628529171982043184.a, A379488, A379488.P16714666754279562112.a, A379489, A379489.P5639158952111483684.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A257993, A257993.P18260690725132556195.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A379487

/-! ## A379487.P7463696627201886686

`A342671(n+1)/A348994(n+1)*A349161(n+1)*A324644(n+1)`
-/

namespace A379487.P7463696627201886686
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A342671 (n + 1) : ℚ) / (A348994 (n + 1) : ℚ) * (A349161 (n + 1) : ℚ) * (A324644 (n + 1) : ℚ)

end

end A379487.P7463696627201886686

namespace A379487

/-- `A342671(n+1)/A348994(n+1)*A349161(n+1)*A324644(n+1)` -/
def P7463696627201886686.Spec : Prop :=
  ∀ n, P7463696627201886686.a n = (A379487 (n + 1) : ℚ)

end A379487

/-! ## A379487.P15241660377649931431

`A003557(A364909(n+2))*A324644(n+1)`
-/

namespace A379487.P15241660377649931431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (A364909 (n + 2)).toNat * A324644 (n + 1)

end

end A379487.P15241660377649931431

namespace A379487

/-- `A003557(A364909(n+2))*A324644(n+1)` -/
def P15241660377649931431.Spec : Prop :=
  ∀ n, P15241660377649931431.a n = A379487 (n + 1)

end A379487

/-!
# A379488: a(n) = gcd(n,A276086(n)) * gcd(sigma(n),A003961(n)), where A003961 is fully multiplicative with a(prime(i)) = prime(i+1), and A276086 is the primorial base exp-function.

The programs for A379488, the canonical program `A379488.P16714666754279562112` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379488 has offset 1).

The definition of A379488 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(n+1, A276086(n+1))*gcd(A000203(n+1), A003961(n+1))` (program `A379488.P16714666754279562112`, by `A379488.P16714666754279562112.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A379488.P1102038422756023436

`A324198(n+1)*A342671(n+1)`
-/

namespace A379488.P1102038422756023436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324198 (n + 1) * A342671 (n + 1)

end

end A379488.P1102038422756023436

namespace A379488

/-- `A324198(n+1)*A342671(n+1)` -/
def P1102038422756023436.Spec : Prop :=
  ∀ n, P1102038422756023436.a n = A379488 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1102038422756023436.correct : P1102038422756023436.Spec := by
  intro n
  simp only [A379488, Nat.add_sub_cancel, A379488.P1102038422756023436.a, A379488.P16714666754279562112.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A276086, A276086.P2628529171982043184.a, A324198, A324198.P3143808062619626115.a, A342671, A342671.P9094584972548148984.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A257993, A257993.P18260690725132556195.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A379488

/-! ## A379488.P16714666754279562112

`gcd(n+1, A276086(n+1))*gcd(A000203(n+1), A003961(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A379488

/-- `gcd(n+1, A276086(n+1))*gcd(A000203(n+1), A003961(n+1))` -/
def P16714666754279562112.Spec : Prop :=
  ∀ n, (P16714666754279562112.a n : ℤ) = A379488 (n + 1)

theorem P16714666754279562112.correct : P16714666754279562112.Spec := by
  intro n
  simp only [A379488, Nat.add_sub_cancel]

end A379488

/-! ## A379488.P17367204666432172633

`A379487(1+n)-A379489(n+1)`
-/

namespace A379488.P17367204666432172633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379487 (1 + n) - A379489 (n + 1)

end

end A379488.P17367204666432172633

namespace A379488

/-- `A379487(1+n)-A379489(n+1)` -/
def P17367204666432172633.Spec : Prop :=
  ∀ n, P17367204666432172633.a n = A379488 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17367204666432172633.correct : P17367204666432172633.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A379488] [A379488.P17367204666432172633.a, A379488.P16714666754279562112.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A276086, A276086.P2628529171982043184.a, A379487, A379487.P11509981562223596240.a, A379489, A379489.P5639158952111483684.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A257993, A257993.P18260690725132556195.a]

end A379488

/-!
# A379489: a(n) = gcd(n,A003961(n))*gcd(sigma(n),A276086(n)) - gcd(n,A276086(n))*gcd(sigma(n),A003961(n)), where A003961 is fully multiplicative with a(prime(i)) = prime(i+1), and A276086 is the primorial base exp-function.

The programs for A379489, the canonical program `A379489.P5639158952111483684` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379489 has offset 1).

The definition of A379489 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(n+1, A003961(n+1))*gcd(A000203(n+1), A276086(n+1))-gcd(n+1, A276086(n+1))*gcd(A000203(n+1), A003961(n+1))` (program `A379489.P5639158952111483684`, by `A379489.P5639158952111483684.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A379489.P5216588665912335294

`A379487(n+1)-A379488(n+1)`
-/

namespace A379489.P5216588665912335294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379487 (n + 1) - A379488 (n + 1)

end

end A379489.P5216588665912335294

namespace A379489

/-- `A379487(n+1)-A379488(n+1)` -/
def P5216588665912335294.Spec : Prop :=
  ∀ n, P5216588665912335294.a n = A379489 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5216588665912335294.correct : P5216588665912335294.Spec := by
  intro n
  simp only [A379489, Nat.add_sub_cancel, A379489.P5216588665912335294.a, A379489.P5639158952111483684.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A276086, A276086.P2628529171982043184.a, A379487, A379487.P11509981562223596240.a, A379488, A379488.P16714666754279562112.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A257993, A257993.P18260690725132556195.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A379489

/-! ## A379489.P10701192457468342487

`A322361(n+1)*A324644(n+1)-A324198(n+1)*A342671(n+1)`
-/

namespace A379489.P10701192457468342487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322361 (n + 1) * A324644 (n + 1) - A324198 (n + 1) * A342671 (n + 1)

end

end A379489.P10701192457468342487

namespace A379489

/-- `A322361(n+1)*A324644(n+1)-A324198(n+1)*A342671(n+1)` -/
def P10701192457468342487.Spec : Prop :=
  ∀ n, P10701192457468342487.a n = A379489 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10701192457468342487.correct : P10701192457468342487.Spec := by
  intro n
  simp only [A379489, Nat.add_sub_cancel, A379489.P10701192457468342487.a, A379489.P5639158952111483684.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A276086, A276086.P2628529171982043184.a, A322361, A322361.P3851522847531199506.a, A324198, A324198.P3143808062619626115.a, A324644, A324644.P14423492273909074289.a, A342671, A342671.P9094584972548148984.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A257993, A257993.P18260690725132556195.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A379489

/-! ## A379489.P5639158952111483684

`gcd(n+1, A003961(n+1))*gcd(A000203(n+1), A276086(n+1))-gcd(n+1, A276086(n+1))*gcd(A000203(n+1), A003961(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A379489

/-- `gcd(n+1, A003961(n+1))*gcd(A000203(n+1), A276086(n+1))-gcd(n+1, A276086(n+1))*gcd(A000203(n+1), A003961(n+1))` -/
def P5639158952111483684.Spec : Prop :=
  ∀ n, P5639158952111483684.a n = A379489 (n + 1)

theorem P5639158952111483684.correct : P5639158952111483684.Spec := by
  intro n
  simp only [A379489, Nat.add_sub_cancel]

end A379489

/-!
# A379491: Multiperfect numbers k for which gcd(k,A003961(k))*gcd(sigma(k),A276086(k)) is equal to gcd(k,A276086(k))*gcd(sigma(k),A003961(k)), where A003961(n) is fully multiplicative with a(prime(i)) = prime(i+1), and A276086 is the primorial base exp-function.

The programs for A379491, there is no canonical definition to state claims against.
-/

/-! ## A379491.P12854509363060848331

`A336702(n+1)/A109152(A185254(n))`
-/

namespace A379491.P12854509363060848331
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A336702 (n + 1) : ℚ) / (A109152 (A185254 n).toNat : ℚ)

end

end A379491.P12854509363060848331

/-! ## A379491.P5771669798405689529

`A336702(n+1)/A059895(A002992(n+3))`
-/

namespace A379491.P5771669798405689529
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A336702 (n + 1) : ℚ) / (A059895 (A002992 (n + 3)).toNat : ℚ)

end

end A379491.P5771669798405689529

/-!
# A379492: Multiperfect numbers k for which gcd(k,A003961(k))*gcd(sigma(k),A276086(k)) is not equal to gcd(k,A276086(k))*gcd(sigma(k),A003961(k)), where A003961(n) is fully multiplicative with a(prime(i)) = prime(i+1), and A276086 is the primorial base exp-function.

The programs for A379492, there is no canonical definition to state claims against.
-/

/-! ## A379492.P11022086927572502896

`A065997(eq[(2*n+7-3*(-1)^n)/4, A377862(n+5)])`
-/

namespace A379492.P11022086927572502896
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * n : ℤ) + (7 - 3 * (-1) ^ n) : ℚ) / 4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377862 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065997 (SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℚ)) n)

end

end A379492.P11022086927572502896

/-!
# A379493: a(n) = A276086(A001065(n)), where A276086 is the primorial base exp-function, and A001065 is the sum of proper divisors of n.

The programs for A379493, the canonical program `A379493.P1723010228938902965` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379493 has offset 1).

The definition of A379493 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A276086(A001065(n+1))` (program `A379493.P1723010228938902965`, by `A379493.P1723010228938902965.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A379493.P1723010228938902965

`A276086(A001065(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A379493

/-- `A276086(A001065(n+1))` -/
def P1723010228938902965.Spec : Prop :=
  ∀ n, P1723010228938902965.a n = A379493 (n + 1)

theorem P1723010228938902965.correct : P1723010228938902965.Spec := by
  intro n
  simp only [A379493, Nat.add_sub_cancel]

end A379493

/-! ## A379493.P12603316514038591293

`A276086(A000203(n+1)-(n+1))`
-/

namespace A379493.P12603316514038591293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 (A000203 (n + 1) - (n + 1 : ℤ)).toNat

end

end A379493.P12603316514038591293

namespace A379493

/-- `A276086(A000203(n+1)-(n+1))` -/
def P12603316514038591293.Spec : Prop :=
  ∀ n, P12603316514038591293.a n = A379493 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P12603316514038591293.correct : P12603316514038591293.Spec := by
  sequence_tactic Tactics.offset_window_closers [A379493] [A379493.P12603316514038591293.a, A379493.P1723010228938902965.a] []

end A379493

/-! ## A379493.P11570182925318815059

`A388282(n+1)/A276086(n+1)`
-/

namespace A379493.P11570182925318815059
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A388282 (n + 1) : ℚ) / (A276086 (n + 1) : ℚ)

end

end A379493.P11570182925318815059

namespace A379493

/-- `A388282(n+1)/A276086(n+1)` -/
def P11570182925318815059.Spec : Prop :=
  ∀ n, P11570182925318815059.a n = (A379493 (n + 1) : ℚ)

end A379493

/-! ## A379493.P1146564244446995064

`A276086(n+1)+A276086(n+1)-A379494(n+1)`
-/

namespace A379493.P1146564244446995064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 (n + 1) + (A276086 (n + 1) - A379494 (n + 1))

end

end A379493.P1146564244446995064

namespace A379493

/-- `A276086(n+1)+A276086(n+1)-A379494(n+1)` -/
def P1146564244446995064.Spec : Prop :=
  ∀ n, P1146564244446995064.a n = A379493 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1146564244446995064.correct : P1146564244446995064.Spec := by
  intro n
  simp only [A379493, Nat.add_sub_cancel, A379493.P1146564244446995064.a, A379493.P1723010228938902965.a, A001065, A001065.P4097147489331274860.a, A276086, A276086.P2628529171982043184.a, A379494, A379494.P5155282194616770280.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A379493

/-! ## A379493.P4238882822344578574

`(A388281(n+1)+A388031(n+1))/A276086(n+1)`
-/

namespace A379493.P4238882822344578574
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A388281 (n + 1) + A388031 (n + 1) : ℚ) / (A276086 (n + 1) : ℚ)

end

end A379493.P4238882822344578574

namespace A379493

/-- `(A388281(n+1)+A388031(n+1))/A276086(n+1)` -/
def P4238882822344578574.Spec : Prop :=
  ∀ n, P4238882822344578574.a n = (A379493 (n + 1) : ℚ)

end A379493

/-! ## A379493.P5695681966928642046

`A276086(n+2)-A379498(n+1)`
-/

namespace A379493.P5695681966928642046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 (n + 2) - A379498 (n + 1)

end

end A379493.P5695681966928642046

namespace A379493

/-- `A276086(n+2)-A379498(n+1)` -/
def P5695681966928642046.Spec : Prop :=
  ∀ n, P5695681966928642046.a n = A379493 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5695681966928642046.correct : P5695681966928642046.Spec := by
  intro n
  simp only [A379493, Nat.add_sub_cancel, A379493.P5695681966928642046.a, A379493.P1723010228938902965.a, A001065, A001065.P4097147489331274860.a, A276086, A276086.P2628529171982043184.a, A379498, A379498.P14632226456217932407.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A379493

/-! ## A379493.P8106246478390612311

`A351225(∑{d}[n+1, #]-(1+n))+∑{d}[n+1, #]-(1+n)`
-/

namespace A379493.P8106246478390612311
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351225 (∑ d ∈ Nat.divisors (f1 n), d - (1 + n)) + (((∑ d ∈ Nat.divisors (f2 n), d : ℕ) : ℤ) - (1 + n : ℤ))

end

end A379493.P8106246478390612311

namespace A379493

/-- `A351225(∑{d}[n+1, #]-(1+n))+∑{d}[n+1, #]-(1+n)` -/
def P8106246478390612311.Spec : Prop :=
  ∀ n, P8106246478390612311.a n = A379493 (n + 1)

end A379493

/-! ## A379493.P16756312324663523351

`A276086(∑[Δ[∑{d}[n, #]]-1])`
-/

namespace A379493.P16756312324663523351
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), d

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A379493.P16756312324663523351

namespace A379493

/-- `A276086(∑[Δ[∑{d}[n, #]]-1])` -/
def P16756312324663523351.Spec : Prop :=
  ∀ n, P16756312324663523351.a n = A379493 (n + 1)

end A379493

/-!
# A379494: a(n) = 2*A276086(n) - A276086(A001065(n)), where A276086 is the primorial base exp-function, and A001065 is the sum of proper divisors of n.

The programs for A379494, the canonical program `A379494.P5155282194616770280` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379494 has offset 1).

The definition of A379494 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*A276086(n+1)-A276086(A001065(n+1))` (program `A379494.P5155282194616770280`, by `A379494.P5155282194616770280.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A379494.P15004926702664272723

`2*A276086(n+1)-A379493(n+1)`
-/

namespace A379494.P15004926702664272723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A276086 (n + 1) - A379493 (n + 1)

end

end A379494.P15004926702664272723

namespace A379494

/-- `2*A276086(n+1)-A379493(n+1)` -/
def P15004926702664272723.Spec : Prop :=
  ∀ n, P15004926702664272723.a n = A379494 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P15004926702664272723.correct : P15004926702664272723.Spec := by
  sequence_tactic Tactics.offset_window_closers [A379494] [A379494.P15004926702664272723.a, A379494.P5155282194616770280.a] []

end A379494

/-! ## A379494.P5155282194616770280

`2*A276086(n+1)-A276086(A001065(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A379494

/-- `2*A276086(n+1)-A276086(A001065(n+1))` -/
def P5155282194616770280.Spec : Prop :=
  ∀ n, P5155282194616770280.a n = A379494 (n + 1)

theorem P5155282194616770280.correct : P5155282194616770280.Spec := by
  intro n
  simp only [A379494, Nat.add_sub_cancel]

end A379494

/-! ## A379494.P16556733211193341464

`2*A276086(n+1)-A276086(A000203(n+1)-(n+1))`
-/

namespace A379494.P16556733211193341464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A276086 (n + 1) - A276086 (A000203 (n + 1) - (n + 1 : ℤ)).toNat

end

end A379494.P16556733211193341464

namespace A379494

/-- `2*A276086(n+1)-A276086(A000203(n+1)-(n+1))` -/
def P16556733211193341464.Spec : Prop :=
  ∀ n, P16556733211193341464.a n = A379494 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P16556733211193341464.correct : P16556733211193341464.Spec := by
  sequence_tactic Tactics.offset_window_closers [A379494] [A379494.P16556733211193341464.a, A379494.P5155282194616770280.a] []

end A379494

/-!
# A379495: a(n) = A019565(A001065(n)), where A019565 is the base-2 exp-function, and A001065 is the sum of proper divisors of n.

The programs for A379495, there is no canonical definition to state claims against.
-/

/-! ## A379495.P801572349445086045

`A019565(A001065(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A379495.P801572349445086045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 (A001065 (n + 1)).toNat

end

end A379495.P801572349445086045

/-! ## A379495.P6428857119137467618

`A019565(A000203(n+1)-(n+1))`
-/

namespace A379495.P6428857119137467618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 (A000203 (n + 1) - (n + 1 : ℤ)).toNat

end

end A379495.P6428857119137467618

/-! ## A379495.P18128249738559499832

`A019565(n+2)-A379496(n+1)`
-/

namespace A379495.P18128249738559499832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 (n + 2) - A379496 (n + 1)

end

end A379495.P18128249738559499832

/-! ## A379495.P223724591812465746

`A019565(∑[Δ[∑{d}[n, #]]-1])`
-/

namespace A379495.P223724591812465746
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), d

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A379495.P223724591812465746

/-! ## A379495.P4028468571603815107

`A339809(∑[Δ[∑{d}[n, #]]-1])+1`
-/

namespace A379495.P4028468571603815107
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), d

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339809 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + 1

end

end A379495.P4028468571603815107

/-! ## A379495.P12654680858896929553

`sqrt(A334110(∑{d}[n+1, #]-(1+n)))`
-/

namespace A379495.P12654680858896929553
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A334110 (∑ d ∈ Nat.divisors (f1 n), d - (1 + n)) : ℝ)

end

end A379495.P12654680858896929553

/-! ## A379495.P12297993337891930506

`A339809(∑{d}[n+1, #]-(1+n))+1`
-/

namespace A379495.P12297993337891930506
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339809 (∑ d ∈ Nat.divisors (f1 n), d - (1 + n)) + 1

end

end A379495.P12297993337891930506

/-!
# A379496: a(n) = A019565(1+n) - A019565(A001065(n)), where A019565 is the base-2 exp-function, and A001065 is the sum of proper divisors of n.

The programs for A379496, there is no canonical definition to state claims against.
-/

/-! ## A379496.P12154966130234334210

`A019565(1+n+1)-A379495(n+1)`
-/

namespace A379496.P12154966130234334210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 (1 + (n + 1)) - A379495 (n + 1)

end

end A379496.P12154966130234334210

/-! ## A379496.P18152339080155139600

`A019565(1+n+1)-A019565(A001065(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A379496.P18152339080155139600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 (1 + (n + 1)) - A019565 (A001065 (n + 1)).toNat

end

end A379496.P18152339080155139600

/-! ## A379496.P6379117772730256041

`A019565(1+n+1)-A019565(A000203(n+1)-(n+1))`
-/

namespace A379496.P6379117772730256041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 (1 + (n + 1)) - A019565 (A000203 (n + 1) - (n + 1 : ℤ)).toNat

end

end A379496.P6379117772730256041

/-! ## A379496.P5330902921928542998

`A019565(n+2)-A019565(∑{d}[n+1, #]-(n+1))`
-/

namespace A379496.P5330902921928542998
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 (n + 2) - A019565 (∑ d ∈ Nat.divisors (f1 n), d - (n + 1))

end

end A379496.P5330902921928542998

/-!
# A379497: Dirichlet inverse of A046897, where A046897 is the sum of divisors of n that are not divisible by 4.

The programs for A379497, there is no canonical definition to state claims against.
-/

/-! ## A379497.P3123765263907163135

`A158523(n+1)/A237271(A033196(n+5))`
-/

namespace A379497.P3123765263907163135
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A158523 (n + 1) : ℚ) / (A237271 (A033196 (n + 5)).toNat : ℚ)

end

end A379497.P3123765263907163135

/-!
# A379498: a(n) = A276086(1+n) - A276086(A001065(n)), where A276086 is the primorial base exp-function, and A001065 is the sum of proper divisors of n.

The programs for A379498, the canonical program `A379498.P14632226456217932407` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A379498 has offset 1).

The definition of A379498 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A276086(1+n+1)-A276086(A001065(n+1))` (program `A379498.P14632226456217932407`, by `A379498.P14632226456217932407.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A379498.P8962419501550930007

`A276086(1+n+1)-A379493(n+1)`
-/

namespace A379498.P8962419501550930007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 (1 + (n + 1)) - A379493 (n + 1)

end

end A379498.P8962419501550930007

namespace A379498

/-- `A276086(1+n+1)-A379493(n+1)` -/
def P8962419501550930007.Spec : Prop :=
  ∀ n, P8962419501550930007.a n = A379498 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P8962419501550930007.correct : P8962419501550930007.Spec := by
  sequence_tactic Tactics.offset_window_closers [A379498] [A379498.P8962419501550930007.a, A379498.P14632226456217932407.a] []

end A379498

/-! ## A379498.P14632226456217932407

`A276086(1+n+1)-A276086(A001065(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A379498

/-- `A276086(1+n+1)-A276086(A001065(n+1))` -/
def P14632226456217932407.Spec : Prop :=
  ∀ n, P14632226456217932407.a n = A379498 (n + 1)

theorem P14632226456217932407.correct : P14632226456217932407.Spec := by
  intro n
  simp only [A379498, Nat.add_sub_cancel]

end A379498

/-! ## A379498.P17523319544798874384

`A276086(1+n+1)-A276086(A000203(n+1)-(n+1))`
-/

namespace A379498.P17523319544798874384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 (1 + (n + 1)) - A276086 (A000203 (n + 1) - (n + 1 : ℤ)).toNat

end

end A379498.P17523319544798874384

namespace A379498

/-- `A276086(1+n+1)-A276086(A000203(n+1)-(n+1))` -/
def P17523319544798874384.Spec : Prop :=
  ∀ n, P17523319544798874384.a n = A379498 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P17523319544798874384.correct : P17523319544798874384.Spec := by
  sequence_tactic Tactics.offset_window_closers [A379498] [A379498.P17523319544798874384.a, A379498.P14632226456217932407.a] []

end A379498

/-! ## A379498.P18213595932971046292

`A388282(n+2)/A379493(n+2)-A379493(n+1)`
-/

namespace A379498.P18213595932971046292
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A388282 (n + 2) : ℚ) / (A379493 (n + 2) : ℚ) - (A379493 (n + 1) : ℚ)

end

end A379498.P18213595932971046292

namespace A379498

/-- `A388282(n+2)/A379493(n+2)-A379493(n+1)` -/
def P18213595932971046292.Spec : Prop :=
  ∀ n, P18213595932971046292.a n = (A379498 (n + 1) : ℚ)

end A379498

/-! ## A379498.P9637400495558218221

`A276086(n+2)-A276086(∑{d}[n+1, #]-(1+n))`
-/

namespace A379498.P9637400495558218221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 (n + 2) - A276086 (∑ d ∈ Nat.divisors (f1 n), d - (1 + n))

end

end A379498.P9637400495558218221

namespace A379498

/-- `A276086(n+2)-A276086(∑{d}[n+1, #]-(1+n))` -/
def P9637400495558218221.Spec : Prop :=
  ∀ n, P9637400495558218221.a n = A379498 (n + 1)

end A379498

/-!
# A379499: Square array A(n, k) = A064987(A246278(n, k)), read by falling antidiagonals; A064987(n) = n*sigma(n), applied to the prime shift array.

The programs for A379499, there is no canonical definition to state claims against.
-/

/-! ## A379499.P16843538750948510981

`A355925(n+1)²*A379500(n+1)`
-/

namespace A379499.P16843538750948510981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355925 (n + 1) ^ 2 * A379500 (n + 1)

end

end A379499.P16843538750948510981

/-! ## A379499.P9141784481901386911

`(A388285(n+1)-A378979(n+1))*A355927(n+1)`
-/

namespace A379499.P9141784481901386911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A388285 (n + 1) - A378979 (n + 1)) * A355927 (n + 1)

end

end A379499.P9141784481901386911

/-! ## A379499.P27201845911249856

`A341606(n+1)*A355925(n+1)*A355927(n+1)`
-/

namespace A379499.P27201845911249856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341606 (n + 1) * A355925 (n + 1) * A355927 (n + 1)

end

end A379499.P27201845911249856

/-! ## A379499.P184359128089374432

`A341606(n+1)/A341605(n+1)*A355927(n+1)*A355927(n+1)`
-/

namespace A379499.P184359128089374432
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A341606 (n + 1) : ℚ) / (A341605 (n + 1) : ℚ) * (A355927 (n + 1) : ℚ) * (A355927 (n + 1) : ℚ)

end

end A379499.P184359128089374432

/-! ## A379499.P18092361357865917506

`A246278(n+2)*A355927(n+1)`
-/

namespace A379499.P18092361357865917506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246278 (n + 2) * A355927 (n + 1)

end

end A379499.P18092361357865917506

/-! ## A379499.P12633196624625630385

`A341605(n+1)*A355925(n+1)*A246278(n+2)`
-/

namespace A379499.P12633196624625630385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341605 (n + 1) * A355925 (n + 1) * A246278 (n + 2)

end

end A379499.P12633196624625630385

/-! ## A379499.P821580776183452850

`(A249816(A083221(n+2)-1)+1)*A355927(n+1)`
-/

namespace A379499.P821580776183452850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A249816 (A083221 (n + 2) - 1).toNat + 1) * A355927 (n + 1)

end

end A379499.P821580776183452850

/-! ## A379499.P15657737350369463268

`A064987(A246278(n+2))`
-/

namespace A379499.P15657737350369463268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064987 (A246278 (n + 2)).toNat

end

end A379499.P15657737350369463268

