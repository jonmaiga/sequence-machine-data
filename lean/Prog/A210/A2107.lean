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
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C050
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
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
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B006.C000
import Seq.B006.C002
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
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A210700: A047160(3n): smallest m >= 0 with both 3n - m and 3n + m prime.

The programs for A210700, there is no canonical definition to state claims against.
-/

/-! ## A210700.P6683408417234453546

`A047160(3*(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A210700.P6683408417234453546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047160 (3 * (n + 1))

end

end A210700.P6683408417234453546

/-! ## A210700.P1908226476779698920

`A325142((1+n)*3)`
-/

namespace A210700.P1908226476779698920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325142 ((1 + n) * 3)

end

end A210700.P1908226476779698920

/-! ## A210700.P15737320951559836872

`A066285(3*(n+1))/2`
-/

namespace A210700.P15737320951559836872
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066285 (3 * (n + 1)) : ℚ) / 2

end

end A210700.P15737320951559836872

/-! ## A210700.P18383101180116884755

`3*(n+1)-A002374(3*(n+1))`
-/

namespace A210700.P18383101180116884755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * (n + 1) : ℤ) - A002374 (3 * (n + 1))

end

end A210700.P18383101180116884755

/-! ## A210700.P4988028493173529479

`A234345(3*(n+1))-3*(n+1)`
-/

namespace A210700.P4988028493173529479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234345 (3 * (n + 1)) - (3 * (n + 1) : ℤ)

end

end A210700.P4988028493173529479

/-!
# A210702: Records in A210700.

The programs for A210702, there is no canonical definition to state claims against.
-/

/-! ## A210702.P16006347522567732834

`A210700(A210701(n+1))`
-/

namespace A210702.P16006347522567732834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210700 (A210701 (n + 1)).toNat

end

end A210702.P16006347522567732834

/-! ## A210702.P12667038395414015934

`record[A210700(n+1)]`
-/

namespace A210702.P12667038395414015934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210700 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A210702.P12667038395414015934

/-! ## A210702.P13003934474385774303

`record[A047160(A008486(n+1))]`
-/

namespace A210702.P13003934474385774303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047160 (A008486 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A210702.P13003934474385774303

/-! ## A210702.P11178298081677698737

`record[A325142(A016789(n)+1)]`
-/

namespace A210702.P11178298081677698737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325142 (A016789 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A210702.P11178298081677698737

/-! ## A210702.P2824792799110699206

`record[A047160(A016777(n)+2)]`
-/

namespace A210702.P2824792799110699206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047160 (A016777 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A210702.P2824792799110699206

/-!
# A210703: Triangular array D(n,k) counting disconnected k-regular simple graphs on n vertices with girth exactly 3.

The programs for A210703, there is no canonical definition to state claims against.
-/

/-! ## A210703.P7986947810446145527

`A230106(and(A133263(n), A344392(n)))`
-/

namespace A210703.P7986947810446145527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230106 (Int.land (A133263 n) (A344392 n)).toNat

end

end A210703.P7986947810446145527

/-! ## A210703.P12737380713492659968

`round(p?[A223708(A191392(n))]/7)`
-/

namespace A210703.P12737380713492659968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223708 (A191392 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ) / 7)

end

end A210703.P12737380713492659968

/-! ## A210703.P2781175095519529272

`A027868(p?[A223708(A191392(n))])`
-/

namespace A210703.P2781175095519529272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223708 (A191392 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027868 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A210703.P2781175095519529272

/-! ## A210703.P10189765524004988993

`and(A007953(A270831(n+4)), A025877(n))`
-/

namespace A210703.P10189765524004988993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007953 (A270831 (n + 4)).toNat) (A025877 n)

end

end A210703.P10189765524004988993

/-! ## A210703.P12097632491710269896

`A236840(A361277(2*n+3))%A328806(n+2)`
-/

namespace A210703.P12097632491710269896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A236840 (A361277 (2 * n + 3)).toNat) (A328806 (n + 2))

end

end A210703.P12097632491710269896

/-!
# A210705: Number of partitions of n into parts congruent to +-3, +-7, +-15, +-21, +-33, +-35, +-39, +-49, +-51, +-57 (mod 126).

The programs for A210705, there is no canonical definition to state claims against.
-/

/-! ## A210705.P12726107006126973968

`A001878(3^A029293(n))`
-/

namespace A210705.P12726107006126973968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001878 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A029293 n : ℤ))).toNat

end

end A210705.P12726107006126973968

/-! ## A210705.P1338614396582382391

`A102671(3^A029293(n))`
-/

namespace A210705.P1338614396582382391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102671 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A029293 n : ℤ))).toNat

end

end A210705.P1338614396582382391

/-! ## A210705.P3199522955237269491

`A308064(3^A029293(n))`
-/

namespace A210705.P3199522955237269491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308064 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A029293 n : ℤ))).toNat

end

end A210705.P3199522955237269491

/-! ## A210705.P9148889913441916446

`Δ[A089052((7*n+1)²+n²)]`
-/

namespace A210705.P9148889913441916446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089052 ((7 * n + 1) ^ 2 + n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A210705.P9148889913441916446

/-! ## A210705.P8111041349761509042

`A340102(A391960(n))`
-/

namespace A210705.P8111041349761509042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340102 (A391960 n).toNat

end

end A210705.P8111041349761509042

/-!
# A210707: a(1) and a(3) are 0. For all other n, a(n) is the smallest k such that 10*k is adjacent to a multiple of the n-th prime.

The programs for A210707, there is no canonical definition to state claims against.
-/

/-! ## A210707.P10938655776466533028

`floor(A284150(A001748(n+1))/10)`
-/

namespace A210707.P10938655776466533028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A284150 (A001748 (n + 1)).toNat : ℚ) / 10⌋

end

end A210707.P10938655776466533028

/-! ## A210707.P12556205912643660470

`A134172(A334495(1+n))`
-/

namespace A210707.P12556205912643660470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134172 (A334495 (1 + n)).toNat

end

end A210707.P12556205912643660470

/-!
# A210709: Number of trivalent connected simple graphs with 2n nodes and girth at least 9.

The programs for A210709, there is no canonical definition to state claims against.
-/

/-! ## A210709.P4079143940880705617

`C(∏{digits}[n, #], ceil(π*sqrt(n)))`
-/

namespace A210709.P4079143940880705617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).prod ⌈Real.pi * Real.sqrt (n : ℝ)⌉.toNat

end

end A210709.P4079143940880705617

/-! ## A210709.P15727539444601215904

`(a(n-1)+18)*char[29]` with `a(0)=1`
-/

namespace A210709.P15727539444601215904
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  29

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (a (n - 1) + 18) * (if ∃ j, f1 j = n then 1 else 0)

end

end A210709.P15727539444601215904

/-! ## A210709.P7798456241185345279

`(18-a(n-1))*char[29]` with `a(0)=1`
-/

namespace A210709.P7798456241185345279
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  29

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (18 - a (n - 1)) * ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A210709.P7798456241185345279

/-! ## A210709.P7719180396125068230

`floor((2*n+1)^(n-1-sinh(4)))`
-/

namespace A210709.P7719180396125068230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n + 1 : ℝ) ^ (((n : ℤ) - 1 : ℝ) - Real.sinh (4 : ℝ))⌋

end

end A210709.P7719180396125068230

/-! ## A210709.P13810959652423373816

`round((2*n+1)^(n-1-sinh(4)))`
-/

namespace A210709.P13810959652423373816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 * n + 1 : ℝ) ^ (((n : ℤ) - 1 : ℝ) - Real.sinh (4 : ℝ)))

end

end A210709.P13810959652423373816

/-!
# A210713: Number of disconnected regular simple graphs on n vertices with girth exactly 3.

The programs for A210713, there is no canonical definition to state claims against.
-/

/-! ## A210713.P3198497999831322447

`A068932(n)-A185214(n)`
-/

namespace A210713.P3198497999831322447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068932 n - A185214 n

end

end A210713.P3198497999831322447

/-! ## A210713.P10665839897004956737

`A068932(n)-(A210714(n)+A185215(n))`
-/

namespace A210713.P10665839897004956737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068932 n - (A210714 n + A185215 n)

end

end A210713.P10665839897004956737

/-! ## A210713.P6586741008348414252

`A068932(n)-(A185216(n)+A210715(n)+A210714(n))`
-/

namespace A210713.P6586741008348414252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068932 n - (A185216 n + (A210715 n + A210714 n))

end

end A210713.P6586741008348414252

/-!
# A210714: Number of disconnected regular simple graphs on n vertices with girth exactly 4.

The programs for A210714, there is no canonical definition to state claims against.
-/

/-! ## A210714.P10490283602073241844

`A185214(n)-A185215(n)`
-/

namespace A210714.P10490283602073241844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185214 n - A185215 n

end

end A210714.P10490283602073241844

/-! ## A210714.P4998611266902707162

`A185214(n)-(A210715(n)+A185216(n))`
-/

namespace A210714.P4998611266902707162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185214 n - (A210715 n + A185216 n)

end

end A210714.P4998611266902707162

/-! ## A210714.P9308503037515860668

`A185214(n)+A057428(n)*A185215(n)`
-/

namespace A210714.P9308503037515860668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185214 n + A057428 n * A185215 n

end

end A210714.P9308503037515860668

/-! ## A210714.P10452824850044303067

`A185214(n)-(A185217(n)+A210716(n)+A210715(n))`
-/

namespace A210714.P10452824850044303067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185214 n - (A185217 n + (A210716 n + A210715 n))

end

end A210714.P10452824850044303067

/-!
# A210715: Number of disconnected regular simple graphs on n vertices with girth exactly 5.

The programs for A210715, there is no canonical definition to state claims against.
-/

/-! ## A210715.P15702862295175834957

`A185215(n)-A185216(n)`
-/

namespace A210715.P15702862295175834957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185215 n - A185216 n

end

end A210715.P15702862295175834957

/-! ## A210715.P5638879717742468629

`A185215(n)-(A210716(n)+A185217(n))`
-/

namespace A210715.P5638879717742468629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185215 n - (A210716 n + A185217 n)

end

end A210715.P5638879717742468629

/-! ## A210715.P6049310155441333130

`A185215(n)+A057428(n)*A185216(n)`
-/

namespace A210715.P6049310155441333130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185215 n + A057428 n * A185216 n

end

end A210715.P6049310155441333130

/-! ## A210715.P12593639838144094598

`A185215(n)-(A185218(n)+A210717(n)+A210716(n))`
-/

namespace A210715.P12593639838144094598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185215 n - (A185218 n + (A210717 n + A210716 n))

end

end A210715.P12593639838144094598

/-! ## A210715.P3649165423570752245

`A198315(n)-A186745(n)`
-/

namespace A210715.P3649165423570752245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198315 n - A186745 n

end

end A210715.P3649165423570752245

/-!
# A210716: Number of disconnected regular simple graphs on n vertices with girth exactly 6.

The programs for A210716, there is no canonical definition to state claims against.
-/

/-! ## A210716.P204187665219665967

`A185216(n)-A185217(n)`
-/

namespace A210716.P204187665219665967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185216 n - A185217 n

end

end A210716.P204187665219665967

/-! ## A210716.P14613150399477615883

`A185216(n)-(A210717(n)+A185218(n))`
-/

namespace A210716.P14613150399477615883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185216 n - (A210717 n + A185218 n)

end

end A210716.P14613150399477615883

/-! ## A210716.P14269806673546784780

`A185216(n)+A057428(n)*A185217(n)`
-/

namespace A210716.P14269806673546784780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185216 n + A057428 n * A185217 n

end

end A210716.P14269806673546784780

/-! ## A210716.P4621107212683367417

`A185216(n)+A153881(n+1)*A185217(n)`
-/

namespace A210716.P4621107212683367417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185216 n + A153881 (n + 1) * A185217 n

end

end A210716.P4621107212683367417

/-! ## A210716.P6139501707459919617

`A185215(n)-(A210715(n)+A185217(n))`
-/

namespace A210716.P6139501707459919617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185215 n - (A210715 n + A185217 n)

end

end A210716.P6139501707459919617

/-!
# A210717: Number of disconnected regular simple graphs on n vertices with girth exactly 7.

The programs for A210717, there is no canonical definition to state claims against.
-/

/-! ## A210717.P5495751079855521744

`A185217(n)-A185218(n)`
-/

namespace A210717.P5495751079855521744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185217 n - A185218 n

end

end A210717.P5495751079855521744

/-! ## A210717.P14760410675341237637

`A185217(n)-(A210718(n)+A185219(n))`
-/

namespace A210717.P14760410675341237637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185217 n - (A210718 n + A185219 n)

end

end A210717.P14760410675341237637

/-! ## A210717.P4803106994869982071

`A185217(n)+A057428(n)*A185218(n)`
-/

namespace A210717.P4803106994869982071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185217 n + A057428 n * A185218 n

end

end A210717.P4803106994869982071

/-! ## A210717.P2534553615600356057

`A185217(n)+A153881(n+1)*A185218(n)`
-/

namespace A210717.P2534553615600356057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185217 n + A153881 (n + 1) * A185218 n

end

end A210717.P2534553615600356057

/-! ## A210717.P14125247497395706148

`A185216(n)-(A210716(n)+A185218(n))`
-/

namespace A210717.P14125247497395706148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185216 n - (A210716 n + A185218 n)

end

end A210717.P14125247497395706148

/-!
# A210718: Number of disconnected regular simple graphs on n vertices with girth exactly 8.

The programs for A210718, there is no canonical definition to state claims against.
-/

/-! ## A210718.P6555708419819940801

`A185218(n)-A185219(n)`
-/

namespace A210718.P6555708419819940801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185218 n - A185219 n

end

end A210718.P6555708419819940801

/-! ## A210718.P16628316331335428484

`A185218(n)+A057428(n)*A185219(n)`
-/

namespace A210718.P16628316331335428484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185218 n + A057428 n * A185219 n

end

end A210718.P16628316331335428484

/-! ## A210718.P6528331159556122081

`A185218(n)+A153881(n+1)*A185219(n)`
-/

namespace A210718.P6528331159556122081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185218 n + A153881 (n + 1) * A185219 n

end

end A210718.P6528331159556122081

/-! ## A210718.P17807858857199203309

`A185217(n)-(A210717(n)+A185219(n))`
-/

namespace A210718.P17807858857199203309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185217 n - (A210717 n + A185219 n)

end

end A210718.P17807858857199203309

/-! ## A210718.P6734635368056820832

`dr(A186729(n))*A026801(A028310(n))`
-/

namespace A210718.P6734635368056820832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.digitalRoot (A186729 n) : ℤ) * A026801 (A028310 n).toNat

end

end A210718.P6734635368056820832

/-! ## A210718.P14346953799492197120

`A185218(n)+A186729(n)-A185319(n)`
-/

namespace A210718.P14346953799492197120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185218 n + (A186729 n - A185319 n)

end

end A210718.P14346953799492197120

/-! ## A210718.P4674393456851835135

`A026801(A028310(n)^A186729(n))`
-/

namespace A210718.P4674393456851835135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026801 (SequenceMachineLib.roundAway ((A028310 n : ℚ) ^ (A186729 n : ℤ))).toNat

end

end A210718.P4674393456851835135

/-!
# A210719: Numbers n for which phi(n) is different from phi(m) for all m < n.

The programs for A210719, there is no canonical definition to state claims against.
-/

/-! ## A210719.P10554332514602063210

`record[A015126(1+n)]`
-/

namespace A210719.P10554332514602063210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015126 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A210719.P10554332514602063210

/-! ## A210719.P3172456455946772912

`comp[A066659(1+n)]`
-/

namespace A210719.P3172456455946772912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066659 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A210719.P3172456455946772912

/-! ## A210719.P14413343068015688537

`fp[A061070(n+1)]+1`
-/

namespace A210719.P14413343068015688537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061070 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A210719.P14413343068015688537

/-! ## A210719.P13632452939189640021

`fp[A286610(n+1)]+1`
-/

namespace A210719.P13632452939189640021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286610 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A210719.P13632452939189640021

/-! ## A210719.P10057361323211898206

`fp[A303777(n+1)]+1`
-/

namespace A210719.P10057361323211898206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303777 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A210719.P10057361323211898206

/-! ## A210719.P7963890017980298516

`eq[1, char[A002181(n+1)]]`
-/

namespace A210719.P7963890017980298516
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002181 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A210719.P7963890017980298516

/-! ## A210719.P7899676487754299680

`eq[0, A066705(n+1)]+1`
-/

namespace A210719.P7899676487754299680
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066705 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A210719.P7899676487754299680

/-! ## A210719.P7957394853081598757

`eq[0, A171934(n+1)]+1`
-/

namespace A210719.P7957394853081598757
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171934 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A210719.P7957394853081598757

/-! ## A210719.P1389734880591227675

`eq[1, A081373(1+n)]+1`
-/

namespace A210719.P1389734880591227675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081373 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A210719.P1389734880591227675

/-! ## A210719.P9988862301375565457

`filter[2*n+1, A081373(#)]`
-/

namespace A210719.P9988862301375565457
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A081373 (f1 j) = 1) n)

end

end A210719.P9988862301375565457

/-! ## A210719.P14724861021056934697

`filter[2*n+1, A303757(#)]`
-/

namespace A210719.P14724861021056934697
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A303757 (f1 j) = 1) n)

end

end A210719.P14724861021056934697

/-! ## A210719.P10945274296946649755

`eq[n%2, A303757(or(1, n))]`
-/

namespace A210719.P10945274296946649755
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303757 (Nat.lor 1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A210719.P10945274296946649755

/-! ## A210719.P5276124722419317543

`record[or(1, n)/A303757(n+1)]`
-/

namespace A210719.P5276124722419317543
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 n : ℚ) / (A303757 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A210719.P5276124722419317543

/-! ## A210719.P18077267819013021338

`A049283(A090127(n+1))`
-/

namespace A210719.P18077267819013021338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049283 (A090127 (n + 1)).toNat

end

end A210719.P18077267819013021338

/-! ## A210719.P16578543441275097993

`record[A049283(A000010(n+1))]`
-/

namespace A210719.P16578543441275097993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049283 (A000010 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A210719.P16578543441275097993

/-! ## A210719.P6980710861540055651

`record[A074987(A109043(n+1))]`
-/

namespace A210719.P6980710861540055651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074987 (A109043 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A210719.P6980710861540055651

/-! ## A210719.P10692897564263441175

`record[A061026(A000010(n+2))]`
-/

namespace A210719.P10692897564263441175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061026 (A000010 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A210719.P10692897564263441175

/-! ## A210719.P2320577754927536591

`lt[n*A171934(A028310(n)), n]`
-/

namespace A210719.P2320577754927536591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A171934 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A210719.P2320577754927536591

/-! ## A210719.P14610872611573825061

`∪[A006005(n+1), A069823(n+1)]`
-/

namespace A210719.P14610872611573825061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069823 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A210719.P14610872611573825061

/-! ## A210719.P12467119861730529475

`∪[A065091(n+1), A069823(n+1)]`
-/

namespace A210719.P12467119861730529475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069823 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A210719.P12467119861730529475

/-!
# A210721: a(n) is the smallest trial division companion for the n-th prime number.

The programs for A210721, there is no canonical definition to state claims against.
-/

/-! ## A210721.P12724858650127894151

`A111630(A210529(n+1))`
-/

namespace A210721.P12724858650127894151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111630 (A210529 (n + 1)).toNat

end

end A210721.P12724858650127894151

/-!
# A210722: Number of ways to write n = (2-(n mod 2))p+q+2^k with p, q-1, q+1 all prime, and p-1, p+1, q all practical.

The programs for A210722, there is no canonical definition to state claims against.
-/

/-! ## A210722.P4721117533339382806

`A037844(A114340(n+1)+1)`
-/

namespace A210722.P4721117533339382806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037844 (A114340 (n + 1) + 1).toNat

end

end A210722.P4721117533339382806

/-! ## A210722.P2364603255403320572

`A087436(A008862(n))+A014473(A098983(n))`
-/

namespace A210722.P2364603255403320572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087436 (A008862 n).toNat + A014473 (A098983 n).toNat

end

end A210722.P2364603255403320572

/-!
# A210724: Number of domino tilings of the 11 X n grid with upper left corner removed iff n is odd.

The programs for A210724, there is no canonical definition to state claims against.
-/

/-! ## A210724.P12035113767001547260

`A189006(eq[11, A002262(n)])`
-/

namespace A210724.P12035113767001547260
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189006 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A210724.P12035113767001547260

/-!
# A210725: Triangle read by rows: T(n,k) = number of forests of labeled rooted trees with n nodes and height at most k (n>=1, 0<=k<=n-1).

The programs for A210725, there is no canonical definition to state claims against.
-/

/-! ## A210725.P7127667102453053285

`A236396(comp[∑[n]]+1)/A003057(n+2)`
-/

namespace A210725.P7127667102453053285
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A236396 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1) : ℚ) / (A003057 (n + 2) : ℚ)

end

end A210725.P7127667102453053285

/-! ## A210725.P14366336558724681199

`A236396(A007401(n+1)+2)/(A003056(n)+2)`
-/

namespace A210725.P14366336558724681199
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A236396 (A007401 (n + 1) + 2).toNat : ℚ) / (A003056 n + 2 : ℚ)

end

end A210725.P14366336558724681199

/-!
# A210726: a(2)=1, a(3)=2; thereafter a(n) = 2a(n-1)-a(n-2)+A046919(n).

The programs for A210726, there is no canonical definition to state claims against.
-/

/-! ## A210726.P16770263576760265027

`2*a(n-1)-a(n-2)+A046919(n+2)` with `a(0)=1, a(1)=2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A210726.P16770263576760265027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * a (n - 1) - a (n - 2) + A046919 (n + 2)

end

end A210726.P16770263576760265027

/-! ## A210726.P3338620926882301101

`A067434(A150070(n))`
-/

namespace A210726.P3338620926882301101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067434 (A150070 n).toNat

end

end A210726.P3338620926882301101

/-! ## A210726.P4680101265225599417

`∑[row(A231672(A000142(n)))]`
-/

namespace A210726.P4680101265225599417
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A231672 (A000142 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A210726.P4680101265225599417

/-!
# A210728: a(n) = a(n-1) + a(n-2) + n + 2 with n>1, a(0)=1, a(1)=2.

The programs for A210728, the canonical program `A210728.P6040219847845149419` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A210728 has offset 0).

The definition of A210728 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)+n+2` (program `A210728.P6040219847845149419`, by `A210728.P6040219847845149419.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A210728.P17797204376578218379

`ogf((1-x+3x^2-2x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A210728.P17797204376578218379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 3, -2] [1, -3, 2, 1, -1] n

end

end A210728.P17797204376578218379

namespace A210728

/-- `ogf((1-x+3x^2-2x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P17797204376578218379.Spec : Prop :=
  ∀ n, P17797204376578218379.a n = A210728 n

/-- Found by the tactic `generating_function`. -/
theorem P17797204376578218379.correct : P17797204376578218379.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A210728, Nat.add_sub_cancel, A210728.P17797204376578218379.a, A210728.P6040219847845149419.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A210728

/-! ## A210728.P6040219847845149419

`a(n-1)+a(n-2)+n+2` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A210728

/-- `a(n-1)+a(n-2)+n+2` -/
def P6040219847845149419.Spec : Prop :=
  ∀ n, (P6040219847845149419.a n : ℤ) = A210728 n

theorem P6040219847845149419.correct : P6040219847845149419.Spec := by
  intro n
  simp only [A210728]

end A210728

/-! ## A210728.P3952695036780569227

`∑[1+a(n-1)+a(n-2)]` with `a(0)=1, a(1)=1, a(2)=5`
-/

namespace A210728.P3952695036780569227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 5] fun n f1 =>
  1 + (f1 (n - 1) + f1 (n - 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A210728.P3952695036780569227

namespace A210728

/-- `∑[1+a(n-1)+a(n-2)]` -/
def P3952695036780569227.Spec : Prop :=
  ∀ n, (P3952695036780569227.a n : ℤ) = A210728 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3952695036780569227.correct : P3952695036780569227.Spec := by
  sequence_tactic Tactics.keepers_merged [A210728] [A210728.P3952695036780569227.f1, A210728.P3952695036780569227.a, A210728.P6040219847845149419.a] []

end A210728

/-! ## A210728.P4319341076517042089

`2+a(n-1)+a(n-2)+n` with `a(0)=1, a(1)=2`
-/

namespace A210728.P4319341076517042089
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 + a (n - 1) + a (n - 2) + n

end

end A210728.P4319341076517042089

namespace A210728

/-- `2+a(n-1)+a(n-2)+n` -/
def P4319341076517042089.Spec : Prop :=
  ∀ n, (P4319341076517042089.a n : ℤ) = A210728 n

/-- Found by the tactic `unfold_ring`. -/
theorem P4319341076517042089.correct : P4319341076517042089.Spec := by
  intro n
  simp only [A210728, Nat.add_sub_cancel, A210728.P4319341076517042089.a, A210728.P6040219847845149419.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A210728

/-! ## A210728.P18444267287289623926

`∑[3-(2%n-a(n-1)-a(n-2))]` with `a(0)=1, a(1)=1`
-/

namespace A210728.P18444267287289623926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  3 - (((2 % n : ℕ) : ℤ) - f1 (n - 1) - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A210728.P18444267287289623926

namespace A210728

/-- `∑[3-(2%n-a(n-1)-a(n-2))]` -/
def P18444267287289623926.Spec : Prop :=
  ∀ n, P18444267287289623926.a n = A210728 n

end A210728

/-! ## A210728.P17699018399009874833

`record[2*n-(n-a(n-1)-a(n-2))]` with `a(0)=1, a(1)=-2`
-/

namespace A210728.P17699018399009874833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -2] fun n f1 =>
  (2 * n : ℤ) - ((n : ℤ) - f1 (n - 1) - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A210728.P17699018399009874833

namespace A210728

/-- `record[2*n-(n-a(n-1)-a(n-2))]` -/
def P17699018399009874833.Spec : Prop :=
  ∀ n, P17699018399009874833.a n = A210728 n

end A210728

/-! ## A210728.P12578059610272616627

`2*n-(n-2-a(n-1)-a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A210728.P12578059610272616627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (2 * n : ℤ) - ((n : ℤ) - 2 - a (n - 1) - a (n - 2))

end

end A210728.P12578059610272616627

namespace A210728

/-- `2*n-(n-2-a(n-1)-a(n-2))` -/
def P12578059610272616627.Spec : Prop :=
  ∀ n, P12578059610272616627.a n = A210728 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12578059610272616627.correct : P12578059610272616627.Spec := by
  sequence_tactic Tactics.keepers_merged [A210728] [A210728.P12578059610272616627.a, A210728.P6040219847845149419.a] []

end A210728

/-! ## A210728.P15210149204121805116

`A192762(n)+1`
-/

namespace A210728.P15210149204121805116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192762 n + 1

end

end A210728.P15210149204121805116

namespace A210728

/-- `A192762(n)+1` -/
def P15210149204121805116.Spec : Prop :=
  ∀ n, P15210149204121805116.a n = A210728 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15210149204121805116.correct : P15210149204121805116.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210728] [A210728.P15210149204121805116.a, A210728.P6040219847845149419.a] [A192762, A192762.P11696652505136177306.a]

end A210728

/-! ## A210728.P11284615656324593285

`A192954(n)+n`
-/

namespace A210728.P11284615656324593285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192954 n + (n : ℤ)

end

end A210728.P11284615656324593285

namespace A210728

/-- `A192954(n)+n` -/
def P11284615656324593285.Spec : Prop :=
  ∀ n, P11284615656324593285.a n = A210728 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11284615656324593285.correct : P11284615656324593285.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210728] [A210728.P11284615656324593285.a, A210728.P6040219847845149419.a] [A192954, A192954.P6151483265708356681.a]

end A210728

/-! ## A210728.P1486265446969086212

`A179991(n+1)-1`
-/

namespace A210728.P1486265446969086212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179991 (n + 1) - 1

end

end A210728.P1486265446969086212

namespace A210728

/-- `A179991(n+1)-1` -/
def P1486265446969086212.Spec : Prop :=
  ∀ n, P1486265446969086212.a n = A210728 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1486265446969086212.correct : P1486265446969086212.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210728] [A210728.P1486265446969086212.a, A210728.P6040219847845149419.a] [A179991, A179991.P7533001981995731436.a]

end A210728

/-! ## A210728.P1405480439988569199

`∑[n]+A193044(n)+n`
-/

namespace A210728.P1405480439988569199
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (A193044 n + (n : ℤ))

end

end A210728.P1405480439988569199

namespace A210728

/-- `∑[n]+A193044(n)+n` -/
def P1405480439988569199.Spec : Prop :=
  ∀ n, P1405480439988569199.a n = A210728 n

end A210728

/-! ## A210728.P144927185475650783

`A168674(n+1)-(n+3)`
-/

namespace A210728.P144927185475650783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168674 (n + 1) - (n + 3 : ℤ)

end

end A210728.P144927185475650783

namespace A210728

/-- `A168674(n+1)-(n+3)` -/
def P144927185475650783.Spec : Prop :=
  ∀ n, P144927185475650783.a n = A210728 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P144927185475650783.correct : P144927185475650783.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210728] [A210728.P144927185475650783.a, A210728.P6040219847845149419.a] [A168674, A168674.P4972307837167662134.a, A001610, A001610.P768124038299274592.a]

end A210728

/-! ## A210728.P17929322629913542615

`2*A014739(n)-(n+1)`
-/

namespace A210728.P17929322629913542615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A014739 n - (n + 1 : ℤ)

end

end A210728.P17929322629913542615

namespace A210728

/-- `2*A014739(n)-(n+1)` -/
def P17929322629913542615.Spec : Prop :=
  ∀ n, P17929322629913542615.a n = A210728 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17929322629913542615.correct : P17929322629913542615.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210728] [A210728.P17929322629913542615.a, A210728.P6040219847845149419.a] [A014739, A014739.P6366722670631811608.a]

end A210728

/-! ## A210728.P693905219898260725

`∑[2*A000032(n)-1]-2`
-/

namespace A210728.P693905219898260725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000032 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A210728.P693905219898260725

namespace A210728

/-- `∑[2*A000032(n)-1]-2` -/
def P693905219898260725.Spec : Prop :=
  ∀ n, P693905219898260725.a n = A210728 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P693905219898260725.correct : P693905219898260725.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210728] [A210728.P693905219898260725.f1, A210728.P693905219898260725.a, A210728.P6040219847845149419.a] [A000032, A000032.P8352177345629330861.a]

end A210728

/-! ## A210728.P17994914248314242349

`2*A000032(n+2)-(n+5)`
-/

namespace A210728.P17994914248314242349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000032 (n + 2) - (n + 5 : ℤ)

end

end A210728.P17994914248314242349

namespace A210728

/-- `2*A000032(n+2)-(n+5)` -/
def P17994914248314242349.Spec : Prop :=
  ∀ n, P17994914248314242349.a n = A210728 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17994914248314242349.correct : P17994914248314242349.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210728] [A210728.P17994914248314242349.a, A210728.P6040219847845149419.a] [A000032, A000032.P8352177345629330861.a]

end A210728

/-! ## A210728.P9293061328214209945

`A030119(n)+A001911(n)`
-/

namespace A210728.P9293061328214209945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030119 n + A001911 n

end

end A210728.P9293061328214209945

namespace A210728

/-- `A030119(n)+A001911(n)` -/
def P9293061328214209945.Spec : Prop :=
  ∀ n, P9293061328214209945.a n = A210728 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9293061328214209945.correct : P9293061328214209945.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210728] [A210728.P9293061328214209945.a, A210728.P6040219847845149419.a] [A001911, A001911.P2299546665043418976.a, A030119, A030119.P11249973913337593535.a, A000045, A000045.P11838749114346432762.a]

end A210728

/-! ## A210728.P10144545944894362151

`A111314(n)+A001924(n)`
-/

namespace A210728.P10144545944894362151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111314 n + A001924 n

end

end A210728.P10144545944894362151

namespace A210728

/-- `A111314(n)+A001924(n)` -/
def P10144545944894362151.Spec : Prop :=
  ∀ n, P10144545944894362151.a n = A210728 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10144545944894362151.correct : P10144545944894362151.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210728] [A210728.P10144545944894362151.a, A210728.P6040219847845149419.a] [A001924, A001924.P6748893244149044388.a, A111314, A111314.P12517068158908780936.a]

end A210728

/-! ## A210728.P10263907231958338899

`A193044(n)+A000096(n)`
-/

namespace A210728.P10263907231958338899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193044 n + A000096 n

end

end A210728.P10263907231958338899

namespace A210728

/-- `A193044(n)+A000096(n)` -/
def P10263907231958338899.Spec : Prop :=
  ∀ n, P10263907231958338899.a n = A210728 n

end A210728

/-! ## A210728.P16130659278486157689

`A192760(n)+A001595(n)`
-/

namespace A210728.P16130659278486157689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192760 n + A001595 n

end

end A210728.P16130659278486157689

namespace A210728

/-- `A192760(n)+A001595(n)` -/
def P16130659278486157689.Spec : Prop :=
  ∀ n, P16130659278486157689.a n = A210728 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P16130659278486157689.correct : P16130659278486157689.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A210728] [A210728.P16130659278486157689.a, A210728.P6040219847845149419.a] [A001595, A001595.P7415644279485961533.a, A192760, A192760.P1234874715477310428.a, A000045, A000045.P11838749114346432762.a]

end A210728

/-! ## A210728.P1611242947390119735

`A192956(n)+A002062(n)`
-/

namespace A210728.P1611242947390119735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192956 n + A002062 n

end

end A210728.P1611242947390119735

namespace A210728

/-- `A192956(n)+A002062(n)` -/
def P1611242947390119735.Spec : Prop :=
  ∀ n, P1611242947390119735.a n = A210728 n

end A210728

/-!
# A210729: a(n) = a(n-1) + a(n-2) + n + 3 with n>1, a(0)=1, a(1)=2.

The programs for A210729, the canonical program `A210729.P9558890215228474818` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A210729 has offset 0).

The definition of A210729 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)+n+3` (program `A210729.P9558890215228474818`, by `A210729.P9558890215228474818.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A210729.P12115736101997747593

`ogf((1-x+4x^2-3x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A210729.P12115736101997747593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 4, -3] [1, -3, 2, 1, -1] n

end

end A210729.P12115736101997747593

namespace A210729

/-- `ogf((1-x+4x^2-3x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P12115736101997747593.Spec : Prop :=
  ∀ n, P12115736101997747593.a n = A210729 n

/-- Found by the tactic `generating_function`. -/
theorem P12115736101997747593.correct : P12115736101997747593.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A210729, Nat.add_sub_cancel, A210729.P12115736101997747593.a, A210729.P9558890215228474818.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A210729

/-! ## A210729.P9558890215228474818

`a(n-1)+a(n-2)+n+3` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A210729

/-- `a(n-1)+a(n-2)+n+3` -/
def P9558890215228474818.Spec : Prop :=
  ∀ n, (P9558890215228474818.a n : ℤ) = A210729 n

theorem P9558890215228474818.correct : P9558890215228474818.Spec := by
  intro n
  simp only [A210729]

end A210729

/-! ## A210729.P10987976213963392461

`2*A000032(n+2)+A000045(n+1)-(n+6)`
-/

namespace A210729.P10987976213963392461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000032 (n + 2) + A000045 (n + 1) - (n + 6 : ℤ)

end

end A210729.P10987976213963392461

namespace A210729

/-- `2*A000032(n+2)+A000045(n+1)-(n+6)` -/
def P10987976213963392461.Spec : Prop :=
  ∀ n, P10987976213963392461.a n = A210729 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10987976213963392461.correct : P10987976213963392461.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210729] [A210729.P10987976213963392461.a, A210729.P9558890215228474818.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A210729

/-! ## A210729.P8429263571562040831

`2*A000045(n+3)+3*A000045(n+1)-n-6`
-/

namespace A210729.P8429263571562040831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 (n + 3) + 3 * A000045 (n + 1) - (n : ℤ) - 6

end

end A210729.P8429263571562040831

namespace A210729

/-- `2*A000045(n+3)+3*A000045(n+1)-n-6` -/
def P8429263571562040831.Spec : Prop :=
  ∀ n, P8429263571562040831.a n = A210729 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P8429263571562040831.correct : P8429263571562040831.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A210729] [A210729.P8429263571562040831.a, A210729.P9558890215228474818.a] [A000045, A000045.P11838749114346432762.a]

end A210729

/-! ## A210729.P16774066432811660222

`∑[a(n-2)+a(n-1)+1]` with `a(0)=1, a(1)=1, a(2)=6`
-/

namespace A210729.P16774066432811660222
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 6] fun n f1 =>
  f1 (n - 2) + f1 (n - 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A210729.P16774066432811660222

namespace A210729

/-- `∑[a(n-2)+a(n-1)+1]` -/
def P16774066432811660222.Spec : Prop :=
  ∀ n, (P16774066432811660222.a n : ℤ) = A210729 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16774066432811660222.correct : P16774066432811660222.Spec := by
  sequence_tactic Tactics.keepers_merged [A210729] [A210729.P16774066432811660222.f1, A210729.P16774066432811660222.a, A210729.P9558890215228474818.a] []

end A210729

/-! ## A210729.P437375396544314161

`2*n-(n-3-a(n-1)-a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A210729.P437375396544314161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (2 * n : ℤ) - ((n : ℤ) - 3 - a (n - 1) - a (n - 2))

end

end A210729.P437375396544314161

namespace A210729

/-- `2*n-(n-3-a(n-1)-a(n-2))` -/
def P437375396544314161.Spec : Prop :=
  ∀ n, P437375396544314161.a n = A210729 n

/-- Found by the tactic `keepers_merged`. -/
theorem P437375396544314161.correct : P437375396544314161.Spec := by
  sequence_tactic Tactics.keepers_merged [A210729] [A210729.P437375396544314161.a, A210729.P9558890215228474818.a] []

end A210729

/-! ## A210729.P6462980006423796714

`A210675(n)+1`
-/

namespace A210729.P6462980006423796714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210675 n + 1

end

end A210729.P6462980006423796714

namespace A210729

/-- `A210675(n)+1` -/
def P6462980006423796714.Spec : Prop :=
  ∀ n, P6462980006423796714.a n = A210729 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6462980006423796714.correct : P6462980006423796714.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210729] [A210729.P6462980006423796714.a, A210729.P9558890215228474818.a] [A210675, A210675.P1225516485260691960.a]

end A210729

/-! ## A210729.P264317639416098249

`A022320(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A210729.P264317639416098249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A022320 (n - 1) + a (n - 1)

end

end A210729.P264317639416098249

namespace A210729

/-- `A022320(n-1)+a(n-1)` -/
def P264317639416098249.Spec : Prop :=
  ∀ n, P264317639416098249.a n = A210729 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P264317639416098249.correct : P264317639416098249.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210729] [A210729.P264317639416098249.a, A210729.P9558890215228474818.a] [A022320, A022320.P2754928452966867062.a]

end A210729

/-! ## A210729.P472294091933202759

`A192761(n)+A001595(n)`
-/

namespace A210729.P472294091933202759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192761 n + A001595 n

end

end A210729.P472294091933202759

namespace A210729

/-- `A192761(n)+A001595(n)` -/
def P472294091933202759.Spec : Prop :=
  ∀ n, P472294091933202759.a n = A210729 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P472294091933202759.correct : P472294091933202759.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210729] [A210729.P472294091933202759.a, A210729.P9558890215228474818.a] [A001595, A001595.P7415644279485961533.a, A192761, A192761.P3688288370924065045.a]

end A210729

/-! ## A210729.P16170369982223171096

`A210677(n)+A001911(n)`
-/

namespace A210729.P16170369982223171096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210677 n + A001911 n

end

end A210729.P16170369982223171096

namespace A210729

/-- `A210677(n)+A001911(n)` -/
def P16170369982223171096.Spec : Prop :=
  ∀ n, P16170369982223171096.a n = A210729 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16170369982223171096.correct : P16170369982223171096.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210729] [A210729.P16170369982223171096.a, A210729.P9558890215228474818.a] [A001911, A001911.P2299546665043418976.a, A210677, A210677.P3032730701818167226.a, A000045, A000045.P11838749114346432762.a]

end A210729

/-! ## A210729.P15791915469361929936

`A192760(n)+A111314(n)`
-/

namespace A210729.P15791915469361929936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192760 n + A111314 n

end

end A210729.P15791915469361929936

namespace A210729

/-- `A192760(n)+A111314(n)` -/
def P15791915469361929936.Spec : Prop :=
  ∀ n, P15791915469361929936.a n = A210729 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P15791915469361929936.correct : P15791915469361929936.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A210729] [A210729.P15791915469361929936.a, A210729.P9558890215228474818.a] [A111314, A111314.P12517068158908780936.a, A192760, A192760.P1234874715477310428.a, A000045, A000045.P11838749114346432762.a]

end A210729

/-! ## A210729.P1089672389965915013

`A210673(n)+A111733(n)`
-/

namespace A210729.P1089672389965915013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210673 n + A111733 n

end

end A210729.P1089672389965915013

namespace A210729

/-- `A210673(n)+A111733(n)` -/
def P1089672389965915013.Spec : Prop :=
  ∀ n, P1089672389965915013.a n = A210729 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1089672389965915013.correct : P1089672389965915013.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210729] [A210729.P1089672389965915013.a, A210729.P9558890215228474818.a] [A111733, A111733.P2359672636634858164.a, A210673, A210673.P16713211653767744176.a]

end A210729

/-! ## A210729.P4549558905654485035

`A192967(n)+A168193(n)`
-/

namespace A210729.P4549558905654485035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192967 n + A168193 n

end

end A210729.P4549558905654485035

namespace A210729

/-- `A192967(n)+A168193(n)` -/
def P4549558905654485035.Spec : Prop :=
  ∀ n, P4549558905654485035.a n = A210729 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4549558905654485035.correct : P4549558905654485035.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210729] [A210729.P4549558905654485035.a, A210729.P9558890215228474818.a] [A168193, A168193.P10033512296613066054.a, A192967, A192967.P321848668491388483.a]

end A210729

/-! ## A210729.P5837607010132222267

`A192960(n)-A210673(n)`
-/

namespace A210729.P5837607010132222267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192960 n - A210673 n

end

end A210729.P5837607010132222267

namespace A210729

/-- `A192960(n)-A210673(n)` -/
def P5837607010132222267.Spec : Prop :=
  ∀ n, P5837607010132222267.a n = A210729 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5837607010132222267.correct : P5837607010132222267.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210729] [A210729.P5837607010132222267.a, A210729.P9558890215228474818.a] [A192960, A192960.P12818881350754432385.a, A210673, A210673.P16713211653767744176.a]

end A210729

/-! ## A210729.P14296080502207737762

`∑[A022319(n)]-A022309(n)`
-/

namespace A210729.P14296080502207737762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022319 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A022309 n

end

end A210729.P14296080502207737762

namespace A210729

/-- `∑[A022319(n)]-A022309(n)` -/
def P14296080502207737762.Spec : Prop :=
  ∀ n, P14296080502207737762.a n = A210729 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14296080502207737762.correct : P14296080502207737762.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210729] [A210729.P14296080502207737762.f1, A210729.P14296080502207737762.a, A210729.P9558890215228474818.a] [A022309, A022309.P16069793036239963023.a, A022319, A022319.P18148402883930728064.a]

end A210729

/-! ## A210729.P13834169277168118917

`A192762(n)+A000045(n+1)`
-/

namespace A210729.P13834169277168118917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192762 n + A000045 (n + 1)

end

end A210729.P13834169277168118917

namespace A210729

/-- `A192762(n)+A000045(n+1)` -/
def P13834169277168118917.Spec : Prop :=
  ∀ n, P13834169277168118917.a n = A210729 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13834169277168118917.correct : P13834169277168118917.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210729] [A210729.P13834169277168118917.a, A210729.P9558890215228474818.a] [A000045, A000045.P11838749114346432762.a, A192762, A192762.P11696652505136177306.a]

end A210729

/-! ## A210729.P1282938580077617489

`A210728(n)+A000071(n+1)`
-/

namespace A210729.P1282938580077617489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210728 n + A000071 (n + 1)

end

end A210729.P1282938580077617489

namespace A210729

/-- `A210728(n)+A000071(n+1)` -/
def P1282938580077617489.Spec : Prop :=
  ∀ n, P1282938580077617489.a n = A210729 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1282938580077617489.correct : P1282938580077617489.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210729] [A210729.P1282938580077617489.a, A210729.P9558890215228474818.a] [A000071, A000071.P17543778731970887199.a, A210728, A210728.P6040219847845149419.a, A000045, A000045.P11838749114346432762.a]

end A210729

/-! ## A210729.P13702541487529595147

`A192969(n)+A019274(n+1)`
-/

namespace A210729.P13702541487529595147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192969 n + A019274 (n + 1)

end

end A210729.P13702541487529595147

namespace A210729

/-- `A192969(n)+A019274(n+1)` -/
def P13702541487529595147.Spec : Prop :=
  ∀ n, P13702541487529595147.a n = A210729 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13702541487529595147.correct : P13702541487529595147.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210729] [A210729.P13702541487529595147.a, A210729.P9558890215228474818.a] [A019274, A019274.P14139806031149399444.a, A192969, A192969.P7873228549813334430.a]

end A210729

/-! ## A210729.P3379998075779362352

`A001911(n)+A210730(n)+1`
-/

namespace A210729.P3379998075779362352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001911 n + (A210730 n + 1)

end

end A210729.P3379998075779362352

namespace A210729

/-- `A001911(n)+A210730(n)+1` -/
def P3379998075779362352.Spec : Prop :=
  ∀ n, P3379998075779362352.a n = A210729 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3379998075779362352.correct : P3379998075779362352.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210729] [A210729.P3379998075779362352.a, A210729.P9558890215228474818.a] [A001911, A001911.P2299546665043418976.a, A210730, A210730.P6473718467525883520.a, A000045, A000045.P11838749114346432762.a]

end A210729

/-! ## A210729.P9830641422457974704

`A023548(n+1)-A001588(n)`
-/

namespace A210729.P9830641422457974704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023548 (n + 1) - A001588 n

end

end A210729.P9830641422457974704

namespace A210729

/-- `A023548(n+1)-A001588(n)` -/
def P9830641422457974704.Spec : Prop :=
  ∀ n, P9830641422457974704.a n = A210729 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9830641422457974704.correct : P9830641422457974704.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210729] [A210729.P9830641422457974704.a, A210729.P9558890215228474818.a] [A001588, A001588.P17789746109592414280.a, A023548, A023548.P5104912419160239020.a, A000045, A000045.P11838749114346432762.a]

end A210729

/-!
# A210730: a(n) = a(n-1) + a(n-2) + n + 2 with n>1, a(0)=a(1)=0.

The programs for A210730, the canonical program `A210730.P6473718467525883520` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A210730 has offset 0).

The definition of A210730 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)+n+2` (program `A210730.P6473718467525883520`, by `A210730.P6473718467525883520.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A210730.P1077621149801036804

`ogf((4x^2-3x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A210730.P1077621149801036804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 4, -3] [1, -3, 2, 1, -1] n

end

end A210730.P1077621149801036804

namespace A210730

/-- `ogf((4x^2-3x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P1077621149801036804.Spec : Prop :=
  ∀ n, P1077621149801036804.a n = A210730 n

/-- Found by the tactic `generating_function`. -/
theorem P1077621149801036804.correct : P1077621149801036804.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A210730, Nat.add_sub_cancel, A210730.P1077621149801036804.a, A210730.P6473718467525883520.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A210730

/-! ## A210730.P6473718467525883520

`a(n-1)+a(n-2)+n+2` with `a(0)=0, a(1)=0`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A210730

/-- `a(n-1)+a(n-2)+n+2` -/
def P6473718467525883520.Spec : Prop :=
  ∀ n, (P6473718467525883520.a n : ℤ) = A210730 n

theorem P6473718467525883520.correct : P6473718467525883520.Spec := by
  intro n
  simp only [A210730]

end A210730

/-! ## A210730.P1777267656753562362

`A210677(n)-1`
-/

namespace A210730.P1777267656753562362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210677 n - 1

end

end A210730.P1777267656753562362

namespace A210730

/-- `A210677(n)-1` -/
def P1777267656753562362.Spec : Prop :=
  ∀ n, P1777267656753562362.a n = A210730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1777267656753562362.correct : P1777267656753562362.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210730] [A210730.P1777267656753562362.a, A210730.P6473718467525883520.a] [A210677, A210677.P3032730701818167226.a]

end A210730

/-! ## A210730.P4509986035508378975

`A000045(n+3)+3*A000045(n+1)-n-5`
-/

namespace A210730.P4509986035508378975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 3) + 3 * A000045 (n + 1) - (n : ℤ) - 5

end

end A210730.P4509986035508378975

namespace A210730

/-- `A000045(n+3)+3*A000045(n+1)-n-5` -/
def P4509986035508378975.Spec : Prop :=
  ∀ n, P4509986035508378975.a n = A210730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4509986035508378975.correct : P4509986035508378975.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210730] [A210730.P4509986035508378975.a, A210730.P6473718467525883520.a] [A000045, A000045.P11838749114346432762.a]

end A210730

/-! ## A210730.P4026903415100496377

`∑[a(n-1)+a(n-2)+1]` with `a(0)=0, a(1)=0, a(2)=4`
-/

namespace A210730.P4026903415100496377
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 4] fun n f1 =>
  f1 (n - 1) + f1 (n - 2) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A210730.P4026903415100496377

namespace A210730

/-- `∑[a(n-1)+a(n-2)+1]` -/
def P4026903415100496377.Spec : Prop :=
  ∀ n, (P4026903415100496377.a n : ℤ) = A210730 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4026903415100496377.correct : P4026903415100496377.Spec := by
  sequence_tactic Tactics.keepers_merged [A210730] [A210730.P4026903415100496377.f1, A210730.P4026903415100496377.a, A210730.P6473718467525883520.a] []

end A210730

/-! ## A210730.P13599889294732402212

`1-(a(n-3)-2*a(n-1))` with `a(0)=0, a(1)=0, a(2)=4`
-/

namespace A210730.P13599889294732402212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 4] fun n a =>
  1 - (a (n - 3) - 2 * a (n - 1))

end

end A210730.P13599889294732402212

namespace A210730

/-- `1-(a(n-3)-2*a(n-1))` -/
def P13599889294732402212.Spec : Prop :=
  ∀ n, P13599889294732402212.a n = A210730 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13599889294732402212.correct : P13599889294732402212.Spec := by
  sequence_tactic Tactics.keepers_merged [A210730] [A210730.P13599889294732402212.a, A210730.P6473718467525883520.a] []

end A210730

/-! ## A210730.P7129615451611073716

`1-(a(n-3)-a(n-1)-a(n-1))` with `a(0)=0, a(1)=0, a(2)=4`
-/

namespace A210730.P7129615451611073716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 4] fun n a =>
  1 - (a (n - 3) - a (n - 1) - a (n - 1))

end

end A210730.P7129615451611073716

namespace A210730

/-- `1-(a(n-3)-a(n-1)-a(n-1))` -/
def P7129615451611073716.Spec : Prop :=
  ∀ n, P7129615451611073716.a n = A210730 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7129615451611073716.correct : P7129615451611073716.Spec := by
  sequence_tactic Tactics.keepers_merged [A210730] [A210730.P7129615451611073716.a, A210730.P6473718467525883520.a] []

end A210730

/-! ## A210730.P2498206695408276408

`A182415(n)-(n+1)`
-/

namespace A210730.P2498206695408276408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182415 n - (n + 1 : ℤ)

end

end A210730.P2498206695408276408

namespace A210730

/-- `A182415(n)-(n+1)` -/
def P2498206695408276408.Spec : Prop :=
  ∀ n, P2498206695408276408.a n = A210730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2498206695408276408.correct : P2498206695408276408.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210730] [A210730.P2498206695408276408.a, A210730.P6473718467525883520.a] [A182415, A182415.P17969464901256259987.a]

end A210730

/-! ## A210730.P15730764990240855175

`A192964(n)-1+n`
-/

namespace A210730.P15730764990240855175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192964 n - 1 + (n : ℤ)

end

end A210730.P15730764990240855175

namespace A210730

/-- `A192964(n)-1+n` -/
def P15730764990240855175.Spec : Prop :=
  ∀ n, P15730764990240855175.a n = A210730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15730764990240855175.correct : P15730764990240855175.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210730] [A210730.P15730764990240855175.a, A210730.P6473718467525883520.a] [A192964, A192964.P13304285455171180663.a]

end A210730

/-! ## A210730.P9820232038105288571

`A171237(n)-(n+2)`
-/

namespace A210730.P9820232038105288571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171237 n - (n + 2 : ℤ)

end

end A210730.P9820232038105288571

namespace A210730

/-- `A171237(n)-(n+2)` -/
def P9820232038105288571.Spec : Prop :=
  ∀ n, P9820232038105288571.a n = A210730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9820232038105288571.correct : P9820232038105288571.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210730] [A210730.P9820232038105288571.a, A210730.P6473718467525883520.a] [A171237, A171237.P626281817406296960.a]

end A210730

/-! ## A210730.P3447161573760375400

`A192964(n)+A023443(n)`
-/

namespace A210730.P3447161573760375400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192964 n + A023443 n

end

end A210730.P3447161573760375400

namespace A210730

/-- `A192964(n)+A023443(n)` -/
def P3447161573760375400.Spec : Prop :=
  ∀ n, P3447161573760375400.a n = A210730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3447161573760375400.correct : P3447161573760375400.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210730] [A210730.P3447161573760375400.a, A210730.P6473718467525883520.a] [A023443, A023443.P2966051066474347068.a, A192964, A192964.P13304285455171180663.a]

end A210730

/-! ## A210730.P7329880806606445633

`A192761(n)-A000045(n)`
-/

namespace A210730.P7329880806606445633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192761 n - A000045 n

end

end A210730.P7329880806606445633

namespace A210730

/-- `A192761(n)-A000045(n)` -/
def P7329880806606445633.Spec : Prop :=
  ∀ n, P7329880806606445633.a n = A210730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7329880806606445633.correct : P7329880806606445633.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210730] [A210730.P7329880806606445633.a, A210730.P6473718467525883520.a] [A000045, A000045.P11838749114346432762.a, A192761, A192761.P3688288370924065045.a]

end A210730

/-! ## A210730.P12345030981548086684

`A192969(n)-A001611(n)`
-/

namespace A210730.P12345030981548086684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192969 n - A001611 n

end

end A210730.P12345030981548086684

namespace A210730

/-- `A192969(n)-A001611(n)` -/
def P12345030981548086684.Spec : Prop :=
  ∀ n, P12345030981548086684.a n = A210730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12345030981548086684.correct : P12345030981548086684.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210730] [A210730.P12345030981548086684.a, A210730.P6473718467525883520.a] [A001611, A001611.P16593652898942925329.a, A192969, A192969.P7873228549813334430.a, A000045, A000045.P11838749114346432762.a]

end A210730

/-! ## A210730.P9037912386472046281

`A192964(n)-A024000(n)`
-/

namespace A210730.P9037912386472046281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192964 n - A024000 n

end

end A210730.P9037912386472046281

namespace A210730

/-- `A192964(n)-A024000(n)` -/
def P9037912386472046281.Spec : Prop :=
  ∀ n, P9037912386472046281.a n = A210730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9037912386472046281.correct : P9037912386472046281.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210730] [A210730.P9037912386472046281.a, A210730.P6473718467525883520.a] [A024000, A024000.P8748414335487061084.a, A192964, A192964.P13304285455171180663.a]

end A210730

/-! ## A210730.P4587763815810256335

`A192969(n)-(A000045(n)+1)`
-/

namespace A210730.P4587763815810256335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192969 n - (A000045 n + 1)

end

end A210730.P4587763815810256335

namespace A210730

/-- `A192969(n)-(A000045(n)+1)` -/
def P4587763815810256335.Spec : Prop :=
  ∀ n, P4587763815810256335.a n = A210730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4587763815810256335.correct : P4587763815810256335.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210730] [A210730.P4587763815810256335.a, A210730.P6473718467525883520.a] [A000045, A000045.P11838749114346432762.a, A192969, A192969.P7873228549813334430.a]

end A210730

/-! ## A210730.P4721490369853408962

`A001911(n)+A192967(n)-1`
-/

namespace A210730.P4721490369853408962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001911 n + (A192967 n - 1)

end

end A210730.P4721490369853408962

namespace A210730

/-- `A001911(n)+A192967(n)-1` -/
def P4721490369853408962.Spec : Prop :=
  ∀ n, P4721490369853408962.a n = A210730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4721490369853408962.correct : P4721490369853408962.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210730] [A210730.P4721490369853408962.a, A210730.P6473718467525883520.a] [A001911, A001911.P2299546665043418976.a, A192967, A192967.P321848668491388483.a, A000045, A000045.P11838749114346432762.a]

end A210730

/-! ## A210730.P6952400865229708836

`A210678(n)-A000045(n+1)`
-/

namespace A210730.P6952400865229708836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210678 n - A000045 (n + 1)

end

end A210730.P6952400865229708836

namespace A210730

/-- `A210678(n)-A000045(n+1)` -/
def P6952400865229708836.Spec : Prop :=
  ∀ n, P6952400865229708836.a n = A210730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6952400865229708836.correct : P6952400865229708836.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210730] [A210730.P6952400865229708836.a, A210730.P6473718467525883520.a] [A000045, A000045.P11838749114346432762.a, A210678, A210678.P13397637260736914319.a]

end A210730

/-! ## A210730.P4190606625995286928

`A210731(n)-A000071(n+1)`
-/

namespace A210730.P4190606625995286928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210731 n - A000071 (n + 1)

end

end A210730.P4190606625995286928

namespace A210730

/-- `A210731(n)-A000071(n+1)` -/
def P4190606625995286928.Spec : Prop :=
  ∀ n, P4190606625995286928.a n = A210730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4190606625995286928.correct : P4190606625995286928.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210730] [A210730.P4190606625995286928.a, A210730.P6473718467525883520.a] [A000071, A000071.P17543778731970887199.a, A210731, A210731.P15806880978871814020.a, A000045, A000045.P11838749114346432762.a]

end A210730

/-! ## A210730.P15564481060393822621

`A192979(n)-(A065220(n)+1)`
-/

namespace A210730.P15564481060393822621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192979 n - (A065220 n + 1)

end

end A210730.P15564481060393822621

namespace A210730

/-- `A192979(n)-(A065220(n)+1)` -/
def P15564481060393822621.Spec : Prop :=
  ∀ n, P15564481060393822621.a n = A210730 n

end A210730

/-! ## A210730.P8020199048511770398

`A192760(n)+A212804(n)-1`
-/

namespace A210730.P8020199048511770398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192760 n + (A212804 n - 1)

end

end A210730.P8020199048511770398

namespace A210730

/-- `A192760(n)+A212804(n)-1` -/
def P8020199048511770398.Spec : Prop :=
  ∀ n, P8020199048511770398.a n = A210730 n

end A210730

/-!
# A210731: a(n) = a(n-1) + a(n-2) + n + 3 with n>1, a(0) = a(1) = 0.

The programs for A210731, the canonical program `A210731.P15806880978871814020` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A210731 has offset 0).

The definition of A210731 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)+n+3` (program `A210731.P15806880978871814020`, by `A210731.P15806880978871814020.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A210731.P2480017473030483545

`ogf((5x^2-4x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A210731.P2480017473030483545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 5, -4] [1, -3, 2, 1, -1] n

end

end A210731.P2480017473030483545

namespace A210731

/-- `ogf((5x^2-4x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P2480017473030483545.Spec : Prop :=
  ∀ n, P2480017473030483545.a n = A210731 n

/-- Found by the tactic `generating_function`. -/
theorem P2480017473030483545.correct : P2480017473030483545.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A210731, Nat.add_sub_cancel, A210731.P2480017473030483545.a, A210731.P15806880978871814020.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A210731

/-! ## A210731.P15806880978871814020

`a(n-1)+a(n-2)+n+3` with `a(0)=0, a(1)=0`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A210731

/-- `a(n-1)+a(n-2)+n+3` -/
def P15806880978871814020.Spec : Prop :=
  ∀ n, (P15806880978871814020.a n : ℤ) = A210731 n

theorem P15806880978871814020.correct : P15806880978871814020.Spec := by
  intro n
  simp only [A210731]

end A210731

/-! ## A210731.P3680672367244152076

`A000045(n+3)+4*A000045(n+1)-(n+6)`
-/

namespace A210731.P3680672367244152076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 3) + 4 * A000045 (n + 1) - (n + 6 : ℤ)

end

end A210731.P3680672367244152076

namespace A210731

/-- `A000045(n+3)+4*A000045(n+1)-(n+6)` -/
def P3680672367244152076.Spec : Prop :=
  ∀ n, P3680672367244152076.a n = A210731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3680672367244152076.correct : P3680672367244152076.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210731] [A210731.P3680672367244152076.a, A210731.P15806880978871814020.a] [A000045, A000045.P11838749114346432762.a]

end A210731

/-! ## A210731.P1786800482319240030

`∑[a(n-2)+1+a(n-1)]` with `a(0)=0, a(1)=0, a(2)=5`
-/

namespace A210731.P1786800482319240030
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 5] fun n f1 =>
  f1 (n - 2) + 1 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A210731.P1786800482319240030

namespace A210731

/-- `∑[a(n-2)+1+a(n-1)]` -/
def P1786800482319240030.Spec : Prop :=
  ∀ n, (P1786800482319240030.a n : ℤ) = A210731 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1786800482319240030.correct : P1786800482319240030.Spec := by
  sequence_tactic Tactics.keepers_merged [A210731] [A210731.P1786800482319240030.f1, A210731.P1786800482319240030.a, A210731.P15806880978871814020.a] []

end A210731

/-! ## A210731.P18011964078497641803

`3+a(n-1)+a(n-2)+n` with `a(0)=0, a(1)=0`
-/

namespace A210731.P18011964078497641803
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0] fun n a =>
  3 + (a (n - 1) + a (n - 2)) + n

end

end A210731.P18011964078497641803

namespace A210731

/-- `3+a(n-1)+a(n-2)+n` -/
def P18011964078497641803.Spec : Prop :=
  ∀ n, (P18011964078497641803.a n : ℤ) = A210731 n

/-- Found by the tactic `unfold_ring`. -/
theorem P18011964078497641803.correct : P18011964078497641803.Spec := by
  intro n
  simp only [A210731, Nat.add_sub_cancel, A210731.P18011964078497641803.a, A210731.P15806880978871814020.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A210731

/-! ## A210731.P14187141391957943295

`1-(a(n-3)-a(n-1)-a(n-1))` with `a(0)=0, a(1)=0, a(2)=5`
-/

namespace A210731.P14187141391957943295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 5] fun n a =>
  1 - (a (n - 3) - a (n - 1) - a (n - 1))

end

end A210731.P14187141391957943295

namespace A210731

/-- `1-(a(n-3)-a(n-1)-a(n-1))` -/
def P14187141391957943295.Spec : Prop :=
  ∀ n, P14187141391957943295.a n = A210731 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14187141391957943295.correct : P14187141391957943295.Spec := by
  sequence_tactic Tactics.keepers_merged [A210731] [A210731.P14187141391957943295.a, A210731.P15806880978871814020.a] []

end A210731

/-! ## A210731.P10187251364017960900

`A210678(n)-1`
-/

namespace A210731.P10187251364017960900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210678 n - 1

end

end A210731.P10187251364017960900

namespace A210731

/-- `A210678(n)-1` -/
def P10187251364017960900.Spec : Prop :=
  ∀ n, P10187251364017960900.a n = A210731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10187251364017960900.correct : P10187251364017960900.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210731] [A210731.P10187251364017960900.a, A210731.P15806880978871814020.a] [A210678, A210678.P13397637260736914319.a]

end A210731

/-! ## A210731.P10403632270036398024

`A192956(n)-1+n`
-/

namespace A210731.P10403632270036398024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192956 n - 1 + (n : ℤ)

end

end A210731.P10403632270036398024

namespace A210731

/-- `A192956(n)-1+n` -/
def P10403632270036398024.Spec : Prop :=
  ∀ n, P10403632270036398024.a n = A210731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10403632270036398024.correct : P10403632270036398024.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210731] [A210731.P10403632270036398024.a, A210731.P15806880978871814020.a] [A192956, A192956.P5250262210065637541.a]

end A210731

/-! ## A210731.P3828863528327348691

`A192956(n)+A023443(n)`
-/

namespace A210731.P3828863528327348691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192956 n + A023443 n

end

end A210731.P3828863528327348691

namespace A210731

/-- `A192956(n)+A023443(n)` -/
def P3828863528327348691.Spec : Prop :=
  ∀ n, P3828863528327348691.a n = A210731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3828863528327348691.correct : P3828863528327348691.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210731] [A210731.P3828863528327348691.a, A210731.P15806880978871814020.a] [A023443, A023443.P2966051066474347068.a, A192956, A192956.P5250262210065637541.a]

end A210731

/-! ## A210731.P11372753955868950630

`A192762(n)-A000045(n)`
-/

namespace A210731.P11372753955868950630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192762 n - A000045 n

end

end A210731.P11372753955868950630

namespace A210731

/-- `A192762(n)-A000045(n)` -/
def P11372753955868950630.Spec : Prop :=
  ∀ n, P11372753955868950630.a n = A210731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11372753955868950630.correct : P11372753955868950630.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210731] [A210731.P11372753955868950630.a, A210731.P15806880978871814020.a] [A000045, A000045.P11838749114346432762.a, A192762, A192762.P11696652505136177306.a]

end A210731

/-! ## A210731.P14895143815016834582

`A210728(n)-A001611(n)`
-/

namespace A210731.P14895143815016834582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210728 n - A001611 n

end

end A210731.P14895143815016834582

namespace A210731

/-- `A210728(n)-A001611(n)` -/
def P14895143815016834582.Spec : Prop :=
  ∀ n, P14895143815016834582.a n = A210731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14895143815016834582.correct : P14895143815016834582.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210731] [A210731.P14895143815016834582.a, A210731.P15806880978871814020.a] [A001611, A001611.P16593652898942925329.a, A210728, A210728.P6040219847845149419.a, A000045, A000045.P11838749114346432762.a]

end A210731

/-! ## A210731.P11237947484928207803

`A001891(n)-A210673(n)`
-/

namespace A210731.P11237947484928207803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001891 n - A210673 n

end

end A210731.P11237947484928207803

namespace A210731

/-- `A001891(n)-A210673(n)` -/
def P11237947484928207803.Spec : Prop :=
  ∀ n, P11237947484928207803.a n = A210731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11237947484928207803.correct : P11237947484928207803.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210731] [A210731.P11237947484928207803.a, A210731.P15806880978871814020.a] [A001891, A001891.P1203612219658713837.a, A210673, A210673.P16713211653767744176.a]

end A210731

/-! ## A210731.P3083474264396006352

`A192956(n)-A024000(n)`
-/

namespace A210731.P3083474264396006352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192956 n - A024000 n

end

end A210731.P3083474264396006352

namespace A210731

/-- `A192956(n)-A024000(n)` -/
def P3083474264396006352.Spec : Prop :=
  ∀ n, P3083474264396006352.a n = A210731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3083474264396006352.correct : P3083474264396006352.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210731] [A210731.P3083474264396006352.a, A210731.P15806880978871814020.a] [A024000, A024000.P8748414335487061084.a, A192956, A192956.P5250262210065637541.a]

end A210731

/-! ## A210731.P8066506413236805031

`A210730(n)+A000071(n+1)`
-/

namespace A210731.P8066506413236805031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210730 n + A000071 (n + 1)

end

end A210731.P8066506413236805031

namespace A210731

/-- `A210730(n)+A000071(n+1)` -/
def P8066506413236805031.Spec : Prop :=
  ∀ n, P8066506413236805031.a n = A210731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8066506413236805031.correct : P8066506413236805031.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210731] [A210731.P8066506413236805031.a, A210731.P15806880978871814020.a] [A000071, A000071.P17543778731970887199.a, A210730, A210730.P6473718467525883520.a, A000045, A000045.P11838749114346432762.a]

end A210731

/-! ## A210731.P9888069126662513754

`A065220(n)+A111721(n)-1`
-/

namespace A210731.P9888069126662513754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065220 n + (A111721 n - 1)

end

end A210731.P9888069126662513754

namespace A210731

/-- `A065220(n)+A111721(n)-1` -/
def P9888069126662513754.Spec : Prop :=
  ∀ n, P9888069126662513754.a n = A210731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9888069126662513754.correct : P9888069126662513754.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210731] [A210731.P9888069126662513754.a, A210731.P15806880978871814020.a] [A065220, A065220.P6653459094866898540.a, A111721, A111721.P8996990318149202434.a, A000045, A000045.P11838749114346432762.a]

end A210731

/-! ## A210731.P16520317494222235099

`A002062(n)+A192958(n)-1`
-/

namespace A210731.P16520317494222235099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002062 n + (A192958 n - 1)

end

end A210731.P16520317494222235099

namespace A210731

/-- `A002062(n)+A192958(n)-1` -/
def P16520317494222235099.Spec : Prop :=
  ∀ n, P16520317494222235099.a n = A210731 n

end A210731

/-! ## A210731.P15861368197154932110

`A210728(n)-(A000045(n)+1)`
-/

namespace A210731.P15861368197154932110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210728 n - (A000045 n + 1)

end

end A210731.P15861368197154932110

namespace A210731

/-- `A210728(n)-(A000045(n)+1)` -/
def P15861368197154932110.Spec : Prop :=
  ∀ n, P15861368197154932110.a n = A210731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15861368197154932110.correct : P15861368197154932110.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210731] [A210731.P15861368197154932110.a, A210731.P15806880978871814020.a] [A000045, A000045.P11838749114346432762.a, A210728, A210728.P6040219847845149419.a]

end A210731

/-! ## A210731.P13081608595214185607

`A192954(n)-(A065220(n)+1)`
-/

namespace A210731.P13081608595214185607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192954 n - (A065220 n + 1)

end

end A210731.P13081608595214185607

namespace A210731

/-- `A192954(n)-(A065220(n)+1)` -/
def P13081608595214185607.Spec : Prop :=
  ∀ n, P13081608595214185607.a n = A210731 n

end A210731

/-! ## A210731.P5801792383205668784

`A179991(n+1)-A157725(n)`
-/

namespace A210731.P5801792383205668784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179991 (n + 1) - A157725 n

end

end A210731.P5801792383205668784

namespace A210731

/-- `A179991(n+1)-A157725(n)` -/
def P5801792383205668784.Spec : Prop :=
  ∀ n, P5801792383205668784.a n = A210731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5801792383205668784.correct : P5801792383205668784.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210731] [A210731.P5801792383205668784.a, A210731.P15806880978871814020.a] [A157725, A157725.P13486500630838488650.a, A179991, A179991.P7533001981995731436.a, A000045, A000045.P11838749114346432762.a]

end A210731

/-! ## A210731.P18186656376963860857

`A192761(n)+A212804(n)-1`
-/

namespace A210731.P18186656376963860857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192761 n + (A212804 n - 1)

end

end A210731.P18186656376963860857

namespace A210731

/-- `A192761(n)+A212804(n)-1` -/
def P18186656376963860857.Spec : Prop :=
  ∀ n, P18186656376963860857.a n = A210731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18186656376963860857.correct : P18186656376963860857.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210731] [A210731.P18186656376963860857.a, A210731.P15806880978871814020.a] [A192761, A192761.P3688288370924065045.a, A212804, A212804.P11720252403142705008.a]

end A210731

/-!
# A210732: Numbers n for which sigma*(n)=sigma*(x)+sigma*(y), where n=x+y and sigma*(n) is the sum of the anti-divisors of n.

The programs for A210732, there is no canonical definition to state claims against.
-/

/-! ## A210732.P9158399351797128608

`lt[exp(A319826(3*(n+1))), A334032(2*n+3)]`
-/

namespace A210732.P9158399351797128608
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp (A319826 (3 * (n + 1)) : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334032 (2 * n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A210732.P9158399351797128608

/-! ## A210732.P10346858356631018220

`lt[A034693(A341916(2*n+1)), A334032(2*n+3)]`
-/

namespace A210732.P10346858356631018220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034693 (A341916 (2 * n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334032 (2 * n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A210732.P10346858356631018220

/-! ## A210732.P10782107541355108777

`lt[A333161(2*n+3)², A109087(n)]`
-/

namespace A210732.P10782107541355108777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333161 (2 * n + 3) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109087 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A210732.P10782107541355108777

/-! ## A210732.P476081886490936299

`lt[A397358(n+3), A119288(2*n+3)²]`
-/

namespace A210732.P476081886490936299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397358 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119288 (2 * n + 3) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A210732.P476081886490936299

/-! ## A210732.P6276661525195678146

`lt[A074440(A061395(2*n+3)), A109087(n)]`
-/

namespace A210732.P6276661525195678146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074440 (A061395 (2 * n + 3)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109087 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A210732.P6276661525195678146

/-!
# A210735: Number of Dyck n-paths all of whose ascents and descents have prime lengths.

The programs for A210735, there is no canonical definition to state claims against.
-/

/-! ## A210735.P10002263994946935338

`A053616(A293007(n)+A061896(n))`
-/

namespace A210735.P10002263994946935338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053616 (A293007 n + A061896 n).toNat

end

end A210735.P10002263994946935338

/-!
# A210736: Expansion of (1 + sqrt( (1 + 2*x) / (1 - 2*x))) / 2 in powers of x.

The programs for A210736, the canonical program `A210736.P1250447749793702526` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A210736 has offset 0).

The definition of A210736 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 338 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A210736.P16492554523705936768

`(n-1)*a(n-1)/floor(n/2)` with `a(0)=1, a(1)=1`
-/

namespace A210736.P16492554523705936768
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  ((n : ℤ) - 1 : ℚ) * (a (n - 1) / (⌊(n : ℚ) / 2⌋ : ℚ))

end

end A210736.P16492554523705936768

namespace A210736

/-- `(n-1)*a(n-1)/floor(n/2)` -/
def P16492554523705936768.Spec : Prop :=
  ∀ n, P16492554523705936768.a n = (A210736 n : ℚ)

end A210736

/-! ## A210736.P5158488882556901502

`4*a(n-2)+2*(a(n-1)-4*a(n-2))/n` with `a(0)=1, a(1)=1`
-/

namespace A210736.P5158488882556901502
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  4 * a (n - 2) + 2 * (a (n - 1) - 4 * a (n - 2)) / (n : ℚ)

end

end A210736.P5158488882556901502

namespace A210736

/-- `4*a(n-2)+2*(a(n-1)-4*a(n-2))/n` -/
def P5158488882556901502.Spec : Prop :=
  ∀ n, P5158488882556901502.a n = (A210736 n : ℚ)

end A210736

/-! ## A210736.P1250447749793702526

`A001405(abs(1-n))`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A210736

/-- `A001405(abs(1-n))` -/
def P1250447749793702526.Spec : Prop :=
  ∀ n, P1250447749793702526.a n = A210736 n

theorem P1250447749793702526.correct : P1250447749793702526.Spec := by
  intro n
  simp only [A210736]

end A210736

/-! ## A210736.P3877204485721097308

`abs(A126930(abs(1-n)))`
-/

namespace A210736.P3877204485721097308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(A126930 |1 - (n : ℤ)|.toNat)|

end

end A210736.P3877204485721097308

namespace A210736

/-- `abs(A126930(abs(1-n)))` -/
def P3877204485721097308.Spec : Prop :=
  ∀ n, P3877204485721097308.a n = A210736 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3877204485721097308.correct : P3877204485721097308.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A210736] [A210736.P3877204485721097308.a, A210736.P1250447749793702526.a] [A001405, A001405.P5205018418992951678.a, A126930, A126930.P10974584581349947886.a]

end A210736

/-! ## A210736.P4410218744648022095

`abs(A193382(2*n+1))`
-/

namespace A210736.P4410218744648022095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A193382 (2 * n + 1)|

end

end A210736.P4410218744648022095

namespace A210736

/-- `abs(A193382(2*n+1))` -/
def P4410218744648022095.Spec : Prop :=
  ∀ n, P4410218744648022095.a n = A210736 n

end A210736

/-! ## A210736.P15597897886971266330

`A128014(n)/A040001(n)`
-/

namespace A210736.P15597897886971266330
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128014 n : ℚ) / (A040001 n : ℚ)

end

end A210736.P15597897886971266330

namespace A210736

/-- `A128014(n)/A040001(n)` -/
def P15597897886971266330.Spec : Prop :=
  ∀ n, P15597897886971266330.a n = (A210736 n : ℚ)

end A210736

/-! ## A210736.P9561555398550967574

`A051920(A004273(n)-n)-1`
-/

namespace A210736.P9561555398550967574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051920 (A004273 n - (n : ℤ)).toNat - 1

end

end A210736.P9561555398550967574

namespace A210736

/-- `A051920(A004273(n)-n)-1` -/
def P9561555398550967574.Spec : Prop :=
  ∀ n, P9561555398550967574.a n = A210736 n

end A210736

/-! ## A210736.P7536614674455546000

`A191529(n+1)-A210628(n+1)`
-/

namespace A210736.P7536614674455546000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191529 (n + 1) - A210628 (n + 1)

end

end A210736.P7536614674455546000

namespace A210736

/-- `A191529(n+1)-A210628(n+1)` -/
def P7536614674455546000.Spec : Prop :=
  ∀ n, P7536614674455546000.a n = A210736 n

end A210736

/-! ## A210736.P921018068704131123

`ceil(A063886(n)/2)`
-/

namespace A210736.P921018068704131123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A063886 n : ℚ) / 2⌉

end

end A210736.P921018068704131123

namespace A210736

/-- `ceil(A063886(n)/2)` -/
def P921018068704131123.Spec : Prop :=
  ∀ n, P921018068704131123.a n = A210736 n

end A210736

/-! ## A210736.P15678922684660846508

`A182027(n+1)/2`
-/

namespace A210736.P15678922684660846508
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A182027 (n + 1) : ℚ) / 2

end

end A210736.P15678922684660846508

namespace A210736

/-- `A182027(n+1)/2` -/
def P15678922684660846508.Spec : Prop :=
  ∀ n, P15678922684660846508.a n = (A210736 n : ℚ)

end A210736

/-! ## A210736.P15436671447281791032

`A063886(n)/A040000(n)`
-/

namespace A210736.P15436671447281791032
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063886 n : ℚ) / (A040000 n : ℚ)

end

end A210736.P15436671447281791032

namespace A210736

/-- `A063886(n)/A040000(n)` -/
def P15436671447281791032.Spec : Prop :=
  ∀ n, P15436671447281791032.a n = (A210736 n : ℚ)

end A210736

/-! ## A210736.P2875253232645945554

`A063886(n)/A036453(n+1)`
-/

namespace A210736.P2875253232645945554
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063886 n : ℚ) / (A036453 (n + 1) : ℚ)

end

end A210736.P2875253232645945554

namespace A210736

/-- `A063886(n)/A036453(n+1)` -/
def P2875253232645945554.Spec : Prop :=
  ∀ n, P2875253232645945554.a n = (A210736 n : ℚ)

end A210736

/-! ## A210736.P11929734904917529667

`A063886(A000007(n)+n)/2`
-/

namespace A210736.P11929734904917529667
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063886 (A000007 n + (n : ℤ)).toNat : ℚ) / 2

end

end A210736.P11929734904917529667

namespace A210736

/-- `A063886(A000007(n)+n)/2` -/
def P11929734904917529667.Spec : Prop :=
  ∀ n, P11929734904917529667.a n = (A210736 n : ℚ)

end A210736

/-! ## A210736.P1092922814938750571

`(A097331(n)+A001405(n))/2`
-/

namespace A210736.P1092922814938750571
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097331 n + A001405 n : ℚ) / 2

end

end A210736.P1092922814938750571

namespace A210736

/-- `(A097331(n)+A001405(n))/2` -/
def P1092922814938750571.Spec : Prop :=
  ∀ n, P1092922814938750571.a n = (A210736 n : ℚ)

end A210736

/-! ## A210736.P6195305784641358061

`A063886(n)/A280560(2*n)`
-/

namespace A210736.P6195305784641358061
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063886 n : ℚ) / (A280560 (2 * n) : ℚ)

end

end A210736.P6195305784641358061

namespace A210736

/-- `A063886(n)/A280560(2*n)` -/
def P6195305784641358061.Spec : Prop :=
  ∀ n, P6195305784641358061.a n = (A210736 n : ℚ)

end A210736

/-! ## A210736.P15583697916895577368

`A047074(n)+A063886(n)-A047073(n)`
-/

namespace A210736.P15583697916895577368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047074 n + (A063886 n - A047073 n)

end

end A210736.P15583697916895577368

namespace A210736

/-- `A047074(n)+A063886(n)-A047073(n)` -/
def P15583697916895577368.Spec : Prop :=
  ∀ n, P15583697916895577368.a n = A210736 n

end A210736

/-! ## A210736.P17937234498030793404

`A116406(n)+A116406(n)-A027306(n)`
-/

namespace A210736.P17937234498030793404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116406 n + (A116406 n - A027306 n)

end

end A210736.P17937234498030793404

namespace A210736

/-- `A116406(n)+A116406(n)-A027306(n)` -/
def P17937234498030793404.Spec : Prop :=
  ∀ n, P17937234498030793404.a n = A210736 n

end A210736

/-! ## A210736.P4139330894392082277

`A164991(n+1)-A307768(n)`
-/

namespace A210736.P4139330894392082277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164991 (n + 1) - A307768 n

end

end A210736.P4139330894392082277

namespace A210736

/-- `A164991(n+1)-A307768(n)` -/
def P4139330894392082277.Spec : Prop :=
  ∀ n, P4139330894392082277.a n = A210736 n

end A210736

/-! ## A210736.P13352446520932300415

`A001405(n)+A340568(n)-A107373(n+1)`
-/

namespace A210736.P13352446520932300415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001405 n + (A340568 n - A107373 (n + 1))

end

end A210736.P13352446520932300415

namespace A210736

/-- `A001405(n)+A340568(n)-A107373(n+1)` -/
def P13352446520932300415.Spec : Prop :=
  ∀ n, P13352446520932300415.a n = A210736 n

end A210736

/-! ## A210736.P6353149052905812401

`A152548(n)-A305612(n)`
-/

namespace A210736.P6353149052905812401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152548 n - A305612 n

end

end A210736.P6353149052905812401

namespace A210736

/-- `A152548(n)-A305612(n)` -/
def P6353149052905812401.Spec : Prop :=
  ∀ n, P6353149052905812401.a n = A210736 n

/-- Found by the tactic `unfold_references`. -/
theorem P6353149052905812401.correct : P6353149052905812401.Spec := by
  intro n
  simp only [A210736, Nat.add_sub_cancel, A210736.P6353149052905812401.a, A210736.P1250447749793702526.a, A001405, A001405.P5205018418992951678.a, A152548, A152548.P4262828979464187588.a, A305612, A305612.P1112257045889294607.a, A063886, A063886.P2008880257839641201.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A210736

/-!
# A210737: Number of Dyck n-paths all of whose ascents have prime lengths.

The programs for A210737, there is no canonical definition to state claims against.
-/

/-! ## A210737.P11338274321089574608

`abs(A078570(A279559(n))-A240085(n+1))`
-/

namespace A210737.P11338274321089574608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A078570 (A279559 n).toNat - A240085 (n + 1)|

end

end A210737.P11338274321089574608

/-!
# A210738: Triangle of coefficients of polynomials v(n,x) jointly generated with A210603; see the Formula section.

The programs for A210738, there is no canonical definition to state claims against.
-/

/-! ## A210738.P12664822289378394431

`A210749(n+1)-(A210603(n+1)-A210750(n+1))`
-/

namespace A210738.P12664822289378394431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210749 (n + 1) - (A210603 (n + 1) - A210750 (n + 1))

end

end A210738.P12664822289378394431

/-! ## A210738.P11498974886070951921

`Δ[∑[A210750(n+1)]-A210603(n+1)]`
-/

namespace A210738.P11498974886070951921
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210750 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A210603 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A210738.P11498974886070951921

/-!
# A210739: Triangle of coefficients of polynomials u(n,x) jointly generated with A210740; see the Formula section.

The programs for A210739, the canonical program `A210739.P5638980486107754997` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A210739 has offset 1).

The definition of A210739 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A210739.P6826070241696953497

`A210563(1+n)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A210739.P6826070241696953497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A210563 (1 + n) + SequenceMachineLib.triUpLeft a n

end

end A210739.P6826070241696953497

namespace A210739

/-- `A210563(1+n)+T(n-1,k-1)` -/
def P6826070241696953497.Spec : Prop :=
  ∀ n, P6826070241696953497.a n = A210739 (n + 1)

end A210739

/-! ## A210739.P14163072357232554671

`A210564(1+n)-T(n-1,k)` with `a(0)=1`
-/

namespace A210739.P14163072357232554671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A210564 (1 + n) - SequenceMachineLib.triUp a n

end

end A210739.P14163072357232554671

namespace A210739

/-- `A210564(1+n)-T(n-1,k)` -/
def P14163072357232554671.Spec : Prop :=
  ∀ n, P14163072357232554671.a n = A210739 (n + 1)

end A210739

/-! ## A210739.P3643677303075085685

`A209760(n+1)+T(n-2,k-1)` with `a(0)=1`
-/

namespace A210739.P3643677303075085685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A209760 (n + 1) + SequenceMachineLib.triUp2Left a n

end

end A210739.P3643677303075085685

namespace A210739

/-- `A209760(n+1)+T(n-2,k-1)` -/
def P3643677303075085685.Spec : Prop :=
  ∀ n, P3643677303075085685.a n = A210739 (n + 1)

end A210739

/-! ## A210739.P5638980486107754997

`A010054(n)+3*T(n-1,k-1)+T(n-2,k-1)-T(row(n)-2, col(n)-2)` with `a(0)=1`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A210739

/-- `A010054(n)+3*T(n-1,k-1)+T(n-2,k-1)-T(row(n)-2, col(n)-2)` -/
def P5638980486107754997.Spec : Prop :=
  ∀ n, P5638980486107754997.a n = A210739 (n + 1)

theorem P5638980486107754997.correct : P5638980486107754997.Spec := by
  intro n
  simp only [A210739, Nat.add_sub_cancel]

end A210739

/-! ## A210739.P8512289438185210238

`A334415(A209760(n+1))+A056556(2*A194576(n+1))`
-/

namespace A210739.P8512289438185210238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334415 (A209760 (n + 1)).toNat + A056556 (2 * A194576 (n + 1)).toNat

end

end A210739.P8512289438185210238

namespace A210739

/-- `A334415(A209760(n+1))+A056556(2*A194576(n+1))` -/
def P8512289438185210238.Spec : Prop :=
  ∀ n, P8512289438185210238.a n = A210739 (n + 1)

end A210739

/-!
# A210741: Triangle of coefficients of polynomials u(n,x) jointly generated with A210742; see the Formula section.

The programs for A210741, the canonical program `A210741.P10472535256537515410` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A210741 has offset 1).

The definition of A210741 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9871 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A210741.P6781019330570402896

`T(n-1,k-1)+T(n-1,k)+2*T(n-1,k-1)-T(n-2,k-1)-T(row(n)-2, col(n)-2)` with `a(0)=1`
-/

namespace A210741.P6781019330570402896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2Left a n - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2))

end

end A210741.P6781019330570402896

namespace A210741

/-- `T(n-1,k-1)+T(n-1,k)+2*T(n-1,k-1)-T(n-2,k-1)-T(row(n)-2, col(n)-2)` -/
def P6781019330570402896.Spec : Prop :=
  ∀ n, P6781019330570402896.a n = A210741 (n + 1)

end A210741

/-! ## A210741.P4740732458488545707

`A210752(n+1)+A210751(n+2)-A210752(n+2)`
-/

namespace A210741.P4740732458488545707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210752 (n + 1) + (A210751 (n + 2) - A210752 (n + 2))

end

end A210741.P4740732458488545707

namespace A210741

/-- `A210752(n+1)+A210751(n+2)-A210752(n+2)` -/
def P4740732458488545707.Spec : Prop :=
  ∀ n, P4740732458488545707.a n = A210741 (n + 1)

end A210741

/-! ## A210741.P10472535256537515410

`A206800((n²+n)%A080036(n))`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A210741

/-- `A206800((n²+n)%A080036(n))` -/
def P10472535256537515410.Spec : Prop :=
  ∀ n, P10472535256537515410.a n = A210741 (n + 1)

theorem P10472535256537515410.correct : P10472535256537515410.Spec := by
  intro n
  simp only [A210741, Nat.add_sub_cancel]

end A210741

/-! ## A210741.P11439037083416373780

`A206800(∑[2*n]%comp[∑[n]])`
-/

namespace A210741.P11439037083416373780
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206800 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

end

end A210741.P11439037083416373780

namespace A210741

/-- `A206800(∑[2*n]%comp[∑[n]])` -/
def P11439037083416373780.Spec : Prop :=
  ∀ n, P11439037083416373780.a n = A210741 (n + 1)

end A210741

/-!
# A210742: Triangle of coefficients of polynomials v(n,x) jointly generated with A210741; see the Formula section.

The programs for A210742, the canonical program `A210742.P5665246390072830262` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A210742 has offset 1).

The definition of A210742 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9859 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A210742.P13985337293031458556

`A210752(n+2)-Δ[A210751(n+1)]`
-/

namespace A210742.P13985337293031458556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210751 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210752 (n + 2) - (f1 (n + 1) - f1 n)

end

end A210742.P13985337293031458556

namespace A210742

/-- `A210752(n+2)-Δ[A210751(n+1)]` -/
def P13985337293031458556.Spec : Prop :=
  ∀ n, P13985337293031458556.a n = A210742 (n + 1)

end A210742

/-! ## A210742.P5492936784299077000

`A210751(n+1)+A210752(n+2)-A210751(n+2)`
-/

namespace A210742.P5492936784299077000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210751 (n + 1) + (A210752 (n + 2) - A210751 (n + 2))

end

end A210742.P5492936784299077000

namespace A210742

/-- `A210751(n+1)+A210752(n+2)-A210751(n+2)` -/
def P5492936784299077000.Spec : Prop :=
  ∀ n, P5492936784299077000.a n = A210742 (n + 1)

end A210742

/-! ## A210742.P5665246390072830262

`A199479(A014132(1+n))`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A210742

/-- `A199479(A014132(1+n))` -/
def P5665246390072830262.Spec : Prop :=
  ∀ n, P5665246390072830262.a n = A210742 (n + 1)

theorem P5665246390072830262.correct : P5665246390072830262.Spec := by
  intro n
  simp only [A210742, Nat.add_sub_cancel]

end A210742

/-! ## A210742.P7952776376337116605

`A147703(A099375(n)+n)`
-/

namespace A210742.P7952776376337116605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147703 (A099375 n + (n : ℤ)).toNat

end

end A210742.P7952776376337116605

namespace A210742

/-- `A147703(A099375(n)+n)` -/
def P7952776376337116605.Spec : Prop :=
  ∀ n, P7952776376337116605.a n = A210742 (n + 1)

end A210742

/-! ## A210742.P14858688537534440038

`A147703(A380649(n+1))`
-/

namespace A210742.P14858688537534440038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147703 (A380649 (n + 1)).toNat

end

end A210742.P14858688537534440038

namespace A210742

/-- `A147703(A380649(n+1))` -/
def P14858688537534440038.Spec : Prop :=
  ∀ n, P14858688537534440038.a n = A210742 (n + 1)

end A210742

/-!
# A210743: Triangle of coefficients of polynomials u(n,x) jointly generated with A210744; see the Formula section.

The programs for A210743, there is no canonical definition to state claims against.
-/

/-! ## A210743.P8583379355980808034

`A209168(n+1)+A209169(n+1)-A209139(n+1)`
-/

namespace A210743.P8583379355980808034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209168 (n + 1) + (A209169 (n + 1) - A209139 (n + 1))

end

end A210743.P8583379355980808034

/-!
# A210744: Triangle of coefficients of polynomials v(n,x) jointly generated with A210743; see the Formula section.

The programs for A210744, the canonical program `A210744.P16420734875795206796` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A210744 has offset 1).

The definition of A210744 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A210744.P16420734875795206796

`A209139(1+n)+T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A210744

/-- `A209139(1+n)+T(n-1,k)` -/
def P16420734875795206796.Spec : Prop :=
  ∀ n, P16420734875795206796.a n = A210744 (n + 1)

theorem P16420734875795206796.correct : P16420734875795206796.Spec := by
  intro n
  simp only [A210744, Nat.add_sub_cancel]

end A210744

/-!
# A210747: Triangle of coefficients of polynomials u(n,x) jointly generated with A210748; see the Formula section.

The programs for A210747, there is no canonical definition to state claims against.
-/

/-! ## A210747.P9812869494022748678

`A368150(n+1)+T(n-1,k)` with `a(0)=1`
-/

namespace A210747.P9812869494022748678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A368150 (n + 1) + SequenceMachineLib.triUp a n

end

end A210747.P9812869494022748678

/-! ## A210747.P16584270745154979253

`A309012(A032555(n+1))+A139706(n+1)`
-/

namespace A210747.P16584270745154979253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309012 (A032555 (n + 1)).toNat + A139706 (n + 1)

end

end A210747.P16584270745154979253

/-! ## A210747.P8453233607063736662

`A309012(A032555(n+1))+A139708(n+1)`
-/

namespace A210747.P8453233607063736662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309012 (A032555 (n + 1)).toNat + A139708 (n + 1)

end

end A210747.P8453233607063736662

/-! ## A210747.P11938857795911564671

`and(A294674(A167614(n+1)), A320038(n+1))`
-/

namespace A210747.P11938857795911564671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A294674 (A167614 (n + 1)).toNat) (A320038 (n + 1))

end

end A210747.P11938857795911564671

/-!
# A210749: Triangle of coefficients of polynomials u(n,x) jointly generated with A210750; see the Formula section.

The programs for A210749, there is no canonical definition to state claims against.
-/

/-! ## A210749.P2576930379667670805

`A210738(n+1)+A210603(n+1)-A210750(n+1)`
-/

namespace A210749.P2576930379667670805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210738 (n + 1) + A210603 (n + 1) - A210750 (n + 1)

end

end A210749.P2576930379667670805

/-!
# A210750: Triangle of coefficients of polynomials v(n,x) jointly generated with A210749; see the Formula section.

The programs for A210750, there is no canonical definition to state claims against.
-/

/-! ## A210750.P15770452411193527973

`A210603(n+1)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A210750.P15770452411193527973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A210603 (n + 1) + SequenceMachineLib.triUpLeft a n

end

end A210750.P15770452411193527973

/-! ## A210750.P3288860930032376275

`A210738(n+1)+Δ[A210749(n+1)-A210738(n+1)]`
-/

namespace A210750.P3288860930032376275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210749 (n + 1) - A210738 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210738 (n + 1) + (f1 (n + 1) - f1 n)

end

end A210750.P3288860930032376275

/-! ## A210750.P15417951264311773617

`A210738(A014132(n+1))-A210603(A014132(n+1))`
-/

namespace A210750.P15417951264311773617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210738 (A014132 (n + 1)).toNat - A210603 (A014132 (n + 1)).toNat

end

end A210750.P15417951264311773617

/-!
# A210751: Triangle of coefficients of polynomials u(n,x) jointly generated with A210752; see the Formula section.

The programs for A210751, the canonical program `A210751.P2764757808362907398` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A210751 has offset 1).

The definition of A210751 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A210751.P2764757808362907398

`a(n-1)-(A210742(n)-A210752(n+1))` with `a(0)=1`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A210751

/-- `a(n-1)-(A210742(n)-A210752(n+1))` -/
def P2764757808362907398.Spec : Prop :=
  ∀ n, P2764757808362907398.a n = A210751 (n + 1)

theorem P2764757808362907398.correct : P2764757808362907398.Spec := by
  intro n
  simp only [A210751, Nat.add_sub_cancel]

end A210751

/-! ## A210751.P2829179470907833320

`A210741(n+1)+A210742(n+1)-A210752(n+1)`
-/

namespace A210751.P2829179470907833320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210741 (n + 1) + (A210742 (n + 1) - A210752 (n + 1))

end

end A210751.P2829179470907833320

namespace A210751

/-- `A210741(n+1)+A210742(n+1)-A210752(n+1)` -/
def P2829179470907833320.Spec : Prop :=
  ∀ n, P2829179470907833320.a n = A210751 (n + 1)

end A210751

/-! ## A210751.P15139706192990674190

`A210742(n+1)+A206800(A114327(n)+n)-A210752(n+1)`
-/

namespace A210751.P15139706192990674190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210742 (n + 1) + A206800 (A114327 n + (n : ℤ)).toNat - A210752 (n + 1)

end

end A210751.P15139706192990674190

namespace A210751

/-- `A210742(n+1)+A206800(A114327(n)+n)-A210752(n+1)` -/
def P15139706192990674190.Spec : Prop :=
  ∀ n, P15139706192990674190.a n = A210751 (n + 1)

end A210751

/-!
# A210752: Triangle of coefficients of polynomials v(n,x) jointly generated with A210751; see the Formula section.

The programs for A210752, the canonical program `A210752.P8904713891376622137` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A210752 has offset 1).

The definition of A210752 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A210752.P8904713891376622137

`A210741(1+n)+T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A210752

/-- `A210741(1+n)+T(n-1,k)` -/
def P8904713891376622137.Spec : Prop :=
  ∀ n, P8904713891376622137.a n = A210752 (n + 1)

theorem P8904713891376622137.correct : P8904713891376622137.Spec := by
  intro n
  simp only [A210752, Nat.add_sub_cancel]

end A210752

/-! ## A210752.P15209202749955911003

`A210751(1+n)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A210752.P15209202749955911003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A210751 (1 + n) + SequenceMachineLib.triUpLeft a n

end

end A210752.P15209202749955911003

namespace A210752

/-- `A210751(1+n)+T(n-1,k-1)` -/
def P15209202749955911003.Spec : Prop :=
  ∀ n, P15209202749955911003.a n = A210752 (n + 1)

end A210752

/-! ## A210752.P5399911890482172405

`A210741(n+1)+A210742(n+1)-A210751(n+1)`
-/

namespace A210752.P5399911890482172405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210741 (n + 1) + (A210742 (n + 1) - A210751 (n + 1))

end

end A210752.P5399911890482172405

namespace A210752

/-- `A210741(n+1)+A210742(n+1)-A210751(n+1)` -/
def P5399911890482172405.Spec : Prop :=
  ∀ n, P5399911890482172405.a n = A210752 (n + 1)

end A210752

/-! ## A210752.P851556958230564488

`A206800(A061579(n))+T(n-1,k)` with `a(0)=1`
-/

namespace A210752.P851556958230564488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A206800 (A061579 n).toNat + SequenceMachineLib.triUp a n

end

end A210752.P851556958230564488

namespace A210752

/-- `A206800(A061579(n))+T(n-1,k)` -/
def P851556958230564488.Spec : Prop :=
  ∀ n, P851556958230564488.a n = A210752 (n + 1)

end A210752

/-! ## A210752.P15682411587980167160

`A206800(A114327(n)+n)+T(n-1,k)` with `a(0)=1`
-/

namespace A210752.P15682411587980167160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A206800 (A114327 n + (n : ℤ)).toNat + SequenceMachineLib.triUp a n

end

end A210752.P15682411587980167160

namespace A210752

/-- `A206800(A114327(n)+n)+T(n-1,k)` -/
def P15682411587980167160.Spec : Prop :=
  ∀ n, P15682411587980167160.a n = A210752 (n + 1)

end A210752

/-! ## A210752.P4193321398261626906

`A210742(n+1)+A206800(A061579(n))-A210751(n+1)`
-/

namespace A210752.P4193321398261626906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210742 (n + 1) + A206800 (A061579 n).toNat - A210751 (n + 1)

end

end A210752.P4193321398261626906

namespace A210752

/-- `A210742(n+1)+A206800(A061579(n))-A210751(n+1)` -/
def P4193321398261626906.Spec : Prop :=
  ∀ n, P4193321398261626906.a n = A210752 (n + 1)

end A210752

/-! ## A210752.P5252840734761693271

`A210742(n+1)+A206800(A114327(n)+n)-A210751(n+1)`
-/

namespace A210752.P5252840734761693271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210742 (n + 1) + A206800 (A114327 n + (n : ℤ)).toNat - A210751 (n + 1)

end

end A210752.P5252840734761693271

namespace A210752

/-- `A210742(n+1)+A206800(A114327(n)+n)-A210751(n+1)` -/
def P5252840734761693271.Spec : Prop :=
  ∀ n, P5252840734761693271.a n = A210752 (n + 1)

end A210752

/-! ## A210752.P179063367347759521

`A210742(A014132(n+1))-A210751(A014132(n+1))`
-/

namespace A210752.P179063367347759521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210742 (A014132 (n + 1)).toNat - A210751 (A014132 (n + 1)).toNat

end

end A210752.P179063367347759521

namespace A210752

/-- `A210742(A014132(n+1))-A210751(A014132(n+1))` -/
def P179063367347759521.Spec : Prop :=
  ∀ n, P179063367347759521.a n = A210752 (n + 1)

end A210752

/-!
# A210753: Triangle of coefficients of polynomials u(n,x) jointly generated with A210754; see the Formula section.

The programs for A210753, the canonical program `A210753.P8515338946021209440` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A210753 has offset 1).

The definition of A210753 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A210753.P8515338946021209440

`2*(T(n-1,k-1)+T(n-1,k))-(T(n-2,k-1)+T(n-2,k))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A210753

/-- `2*(T(n-1,k-1)+T(n-1,k))-(T(n-2,k-1)+T(n-2,k))` -/
def P8515338946021209440.Spec : Prop :=
  ∀ n, P8515338946021209440.a n = A210753 (n + 1)

theorem P8515338946021209440.correct : P8515338946021209440.Spec := by
  intro n
  simp only [A210753, Nat.add_sub_cancel]

end A210753

/-! ## A210753.P11756714415059882858

`T(n-1,k-1)+T(n-1,k)-T(n-2,k-1)-T(n-2,k)+T(n-1,k-1)+T(n-1,k)` with `a(0)=1`
-/

namespace A210753.P11756714415059882858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n - SequenceMachineLib.triUp2Left a n - SequenceMachineLib.triUp2 a n + (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n)

end

end A210753.P11756714415059882858

namespace A210753

/-- `T(n-1,k-1)+T(n-1,k)-T(n-2,k-1)-T(n-2,k)+T(n-1,k-1)+T(n-1,k)` -/
def P11756714415059882858.Spec : Prop :=
  ∀ n, P11756714415059882858.a n = A210753 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P11756714415059882858.correct : P11756714415059882858.Spec := by
  intro n
  simp only [A210753, Nat.add_sub_cancel, A210753.P11756714415059882858.a, A210753.P8515338946021209440.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A210753

/-! ## A210753.P16420553969161091892

`A056242(1+n)+T(n-1,k)` with `a(0)=1`
-/

namespace A210753.P16420553969161091892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A056242 (1 + n) + SequenceMachineLib.triUp a n

end

end A210753.P16420553969161091892

namespace A210753

/-- `A056242(1+n)+T(n-1,k)` -/
def P16420553969161091892.Spec : Prop :=
  ∀ n, P16420553969161091892.a n = A210753 (n + 1)

end A210753

/-! ## A210753.P8179615147108464094

`A181289(1+n)+A181289(n)`
-/

namespace A210753.P8179615147108464094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181289 (1 + n) + A181289 n

end

end A210753.P8179615147108464094

namespace A210753

/-- `A181289(1+n)+A181289(n)` -/
def P8179615147108464094.Spec : Prop :=
  ∀ n, P8179615147108464094.a n = A210753 (n + 1)

end A210753

/-! ## A210753.P8569668375286767878

`abs(Δ[A033999(n)*A181289(n)])`
-/

namespace A210753.P8569668375286767878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A181289 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A210753.P8569668375286767878

namespace A210753

/-- `abs(Δ[A033999(n)*A181289(n)])` -/
def P8569668375286767878.Spec : Prop :=
  ∀ n, P8569668375286767878.a n = A210753 (n + 1)

end A210753

/-! ## A210753.P12307506674053728826

`lcm(Δ[A033999(n)*A181289(n)], A057077(n))`
-/

namespace A210753.P12307506674053728826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A181289 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (f1 (n + 1) - f1 n) (A057077 n)

end

end A210753.P12307506674053728826

namespace A210753

/-- `lcm(Δ[A033999(n)*A181289(n)], A057077(n))` -/
def P12307506674053728826.Spec : Prop :=
  ∀ n, (P12307506674053728826.a n : ℤ) = A210753 (n + 1)

end A210753

/-! ## A210753.P12797227697180591220

`A117317(row(n)*(row(n)+3)/2-col(n))+T(n-1,k)` with `a(0)=1`
-/

namespace A210753.P12797227697180591220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A117317 (SequenceMachineLib.roundAway ((SequenceMachineLib.triRow n * (SequenceMachineLib.triRow n + 3) : ℚ) / 2 - (SequenceMachineLib.triCol n : ℚ))).toNat + SequenceMachineLib.triUp a n

end

end A210753.P12797227697180591220

namespace A210753

/-- `A117317(row(n)*(row(n)+3)/2-col(n))+T(n-1,k)` -/
def P12797227697180591220.Spec : Prop :=
  ∀ n, P12797227697180591220.a n = A210753 (n + 1)

end A210753

/-!
# A210754: Triangle of coefficients of polynomials v(n,x) jointly generated with A210753; see the Formula section.

The programs for A210754, the canonical program `A210754.P15983915965167146252` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A210754 has offset 1).

The definition of A210754 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A210754.P3722226055623298674

`round(sqrt(2*n+1))-round(sqrt(2*n))+2*T(n-1,k)+2*T(n-1,k-1)-T(n-2,k)-T(n-2,k-1)` with `a(0)=1`
-/

namespace A210754.P3722226055623298674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.roundAway (Real.sqrt (2 * n + 1 : ℝ)) - SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ)) + (2 * SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2 a n - SequenceMachineLib.triUp2Left a n)

end

end A210754.P3722226055623298674

namespace A210754

/-- `round(sqrt(2*n+1))-round(sqrt(2*n))+2*T(n-1,k)+2*T(n-1,k-1)-T(n-2,k)-T(n-2,k-1)` -/
def P3722226055623298674.Spec : Prop :=
  ∀ n, P3722226055623298674.a n = A210754 (n + 1)

end A210754

/-! ## A210754.P15983915965167146252

`A210753(1+n)+T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A210754

/-- `A210753(1+n)+T(n-1,k)` -/
def P15983915965167146252.Spec : Prop :=
  ∀ n, P15983915965167146252.a n = A210754 (n + 1)

theorem P15983915965167146252.correct : P15983915965167146252.Spec := by
  intro n
  simp only [A210754, Nat.add_sub_cancel]

end A210754

/-! ## A210754.P14525896869206407013

`A010054(n)+2*(T(n-1,k-1)+T(n-1,k))-(T(n-2,k-1)+T(n-2,k))` with `a(0)=1`
-/

namespace A210754.P14525896869206407013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A010054 n + (2 * (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n) - (SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triUp2 a n))

end

end A210754.P14525896869206407013

namespace A210754

/-- `A010054(n)+2*(T(n-1,k-1)+T(n-1,k))-(T(n-2,k-1)+T(n-2,k))` -/
def P14525896869206407013.Spec : Prop :=
  ∀ n, P14525896869206407013.a n = A210754 (n + 1)

end A210754

/-! ## A210754.P10642571688688200066

`A165241(A099375(n)+n)`
-/

namespace A210754.P10642571688688200066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165241 (A099375 n + (n : ℤ)).toNat

end

end A210754.P10642571688688200066

namespace A210754

/-- `A165241(A099375(n)+n)` -/
def P10642571688688200066.Spec : Prop :=
  ∀ n, P10642571688688200066.a n = A210754 (n + 1)

end A210754

/-! ## A210754.P6460590815248417044

`A165241(A380649(n+1))`
-/

namespace A210754.P6460590815248417044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165241 (A380649 (n + 1)).toNat

end

end A210754.P6460590815248417044

namespace A210754

/-- `A165241(A380649(n+1))` -/
def P6460590815248417044.Spec : Prop :=
  ∀ n, P6460590815248417044.a n = A210754 (n + 1)

end A210754

/-!
# A210756: Triangle of coefficients of polynomials v(n,x) jointly generated with A210755; see the Formula section.

The programs for A210756, there is no canonical definition to state claims against.
-/

/-! ## A210756.P11107511055049652321

`or(A031351(A003469(n+1)), A208709(n+1))`
-/

namespace A210756.P11107511055049652321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A031351 (A003469 (n + 1)).toNat) (A208709 (n + 1))

end

end A210756.P11107511055049652321

/-!
# A210757: Primes less than 100 sorted lexicographically in decimal representation.

The programs for A210757, there is no canonical definition to state claims against.
-/

/-! ## A210757.P1713119695677879382

`p?[((n+1)/10^val(n+1, 10))%round((n+3)²/12)]`
-/

namespace A210757.P1713119695677879382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (10 ^ SequenceMachineLib.valuation (n + 1) 10 : ℚ))) (SequenceMachineLib.roundAway (((n + 3) ^ 2 : ℚ) / 12))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A210757.P1713119695677879382

/-! ## A210757.P13015184570728393043

`p?[A119589(n+1)]`
-/

namespace A210757.P13015184570728393043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119589 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A210757.P13015184570728393043

/-! ## A210757.P1239169605483695258

`p?[A004151(n+8)]`
-/

namespace A210757.P1239169605483695258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004151 (n + 8)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A210757.P1239169605483695258

/-! ## A210757.P1973495984373595716

`p?[A004719(n+8)]`
-/

namespace A210757.P1973495984373595716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004719 (n + 8)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A210757.P1973495984373595716

/-!
# A210758: Primes less than 1000 sorted lexicographically in decimal representation.

The programs for A210758, the canonical program `A210758.P479195184108449843` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A210758 has offset 1).

The definition of A210758 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A210758.P479195184108449843

`p?[A004151(n+99)]`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A210758

/-- `p?[A004151(n+99)]` -/
def P479195184108449843.Spec : Prop :=
  ∀ n, P479195184108449843.a n = A210758 (n + 1)

theorem P479195184108449843.correct : P479195184108449843.Spec := by
  intro n
  simp only [A210758, Nat.add_sub_cancel]

end A210758

/-! ## A210758.P9882984624370106683

`p?[A004086(A004086(n+99))]`
-/

namespace A210758.P9882984624370106683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 (A004086 (n + 99)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A210758.P9882984624370106683

namespace A210758

/-- `p?[A004086(A004086(n+99))]` -/
def P9882984624370106683.Spec : Prop :=
  ∀ n, P9882984624370106683.a n = A210758 (n + 1)

end A210758

/-! ## A210758.P16129932476261984755

`p?[A190016(n+2)%A190016(n+1)]`
-/

namespace A210758.P16129932476261984755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A190016 (n + 2)) (A190016 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A210758.P16129932476261984755

namespace A210758

/-- `p?[A190016(n+2)%A190016(n+1)]` -/
def P16129932476261984755.Spec : Prop :=
  ∀ n, P16129932476261984755.a n = A210758 (n + 1)

end A210758

/-!
# A210759: Primes less than 10000 sorted lexicographically in decimal representation.

The programs for A210759, there is no canonical definition to state claims against.
-/

/-! ## A210759.P5403129350102042706

`p?[A190016(n+1)]`
-/

namespace A210759.P5403129350102042706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190016 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A210759.P5403129350102042706

/-! ## A210759.P17244107638849228660

`filter[A190016(1+n), A001222(#)]`
-/

namespace A210759.P17244107638849228660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190016 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001222 (f1 j).toNat = 1) n)

end

end A210759.P17244107638849228660

/-! ## A210759.P15401572842929211488

`filter[A190016(1+n), A003415(#)]`
-/

namespace A210759.P15401572842929211488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190016 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A003415 (f1 j).toNat = 1) n)

end

end A210759.P15401572842929211488

/-! ## A210759.P5460255151021417738

`filter[A190016(n+1), A010051(#)]`
-/

namespace A210759.P5460255151021417738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190016 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A210759.P5460255151021417738

/-! ## A210759.P9063495437947422595

`filter[A190016(n+2), A080339(#)]`
-/

namespace A210759.P9063495437947422595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190016 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A210759.P9063495437947422595

/-!
# A210760: Primes less than 100000 sorted lexicographically in decimal representation.

The programs for A210760, there is no canonical definition to state claims against.
-/

/-! ## A210760.P4637968036690167370

`p?[A283891(n+1)]^A287022(n)`
-/

namespace A210760.P4637968036690167370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283891 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ) ^ (A287022 n : ℤ)

end

end A210760.P4637968036690167370

/-! ## A210760.P3226878927311122493

`p?[A283892(n+1)]^A287022(n)`
-/

namespace A210760.P3226878927311122493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283892 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ) ^ (A287022 n : ℤ)

end

end A210760.P3226878927311122493

/-!
# A210763: Tetrahedron T(j,n,k) in which the slice j is a finite triangle read by rows T(n,k) which lists the sums of the columns of the modular table of partitions with n sections.

The programs for A210763, there is no canonical definition to state claims against.
-/

/-! ## A210763.P5132868310236179265

`A134024(Δ[A024662(n)]*A024662(n+1))`
-/

namespace A210763.P5132868310236179265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024662 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134024 ((f1 (n + 1) - f1 n) * A024662 (n + 1)).toNat

end

end A210763.P5132868310236179265

/-! ## A210763.P11841462424267430608

`gcd(A085424(A006171(n)), A277099(2*(n+1)))`
-/

namespace A210763.P11841462424267430608
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A085424 (A006171 n).toNat) (A277099 (2 * (n + 1)))

end

end A210763.P11841462424267430608

/-! ## A210763.P10392095681247923335

`A330665(or(A190564(n+1), A353859(n+3)))`
-/

namespace A210763.P10392095681247923335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330665 (Int.lor (A190564 (n + 1)) (A353859 (n + 3))).toNat

end

end A210763.P10392095681247923335

/-! ## A210763.P4584964259392736447

`A329312(A002264(2*(n+2))%A107592(n+3))`
-/

namespace A210763.P4584964259392736447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329312 (Int.tmod (A002264 (2 * (n + 2))) (A107592 (n + 3))).toNat

end

end A210763.P4584964259392736447

/-! ## A210763.P7849338450225002317

`A124768(4*A072894(2*(n+1)))`
-/

namespace A210763.P7849338450225002317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124768 (4 * A072894 (2 * (n + 1))).toNat

end

end A210763.P7849338450225002317

/-!
# A210764: Square array T(n,k), n>=0, k>=0, read by antidiagonals in which column k gives the partial sums of column k of A144064.

The programs for A210764, there is no canonical definition to state claims against.
-/

/-! ## A210764.P612722473677977852

`A091186(n)-A107846(A058343(n)*A107846(n))`
-/

namespace A210764.P612722473677977852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091186 n - A107846 (A058343 n * A107846 n).toNat

end

end A210764.P612722473677977852

/-! ## A210764.P1574357684380819276

`A091186(n)-A103589(A207619(n+1))`
-/

namespace A210764.P1574357684380819276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091186 n - A103589 (A207619 (n + 1)).toNat

end

end A210764.P1574357684380819276

/-! ## A210764.P12782258772134282453

`A091186(n)-A326291(A160519(n+1))`
-/

namespace A210764.P12782258772134282453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091186 n - A326291 (A160519 (n + 1)).toNat

end

end A210764.P12782258772134282453

/-!
# A210765: Triangle read by rows in which row n lists the number of partitions of n together with n-1 ones.

The programs for A210765, there is no canonical definition to state claims against.
-/

/-! ## A210765.P6746733731944580016

`A046054(round(sqrt(2*n))*char[∑[n]]+1)`
-/

namespace A210765.P6746733731944580016
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046054 (SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ)) * ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + 1).toNat

end

end A210765.P6746733731944580016

/-! ## A210765.P15858771097840355203

`A194439(3-A167407(n))`
-/

namespace A210765.P15858771097840355203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194439 (3 - A167407 n).toNat

end

end A210765.P15858771097840355203

/-! ## A210765.P8983636848361412393

`A213086(A193592(n)+comp[∑[n]])`
-/

namespace A210765.P8983636848361412393
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213086 (A193592 n + (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ)).toNat

end

end A210765.P8983636848361412393

/-! ## A210765.P17597439784235832897

`A286622(char[∑[n+1]]*A023758(n+1))`
-/

namespace A210765.P17597439784235832897
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286622 (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) * A023758 (n + 1)).toNat

end

end A210765.P17597439784235832897

/-! ## A210765.P8656106402157279618

`A286617(A010054(n)*A023758(n+1))`
-/

namespace A210765.P8656106402157279618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286617 (A010054 n * A023758 (n + 1)).toNat

end

end A210765.P8656106402157279618

/-! ## A210765.P15584491463365281071

`A286535(A023758(n+1)%A130321(n))`
-/

namespace A210765.P15584491463365281071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286535 (Int.tmod (A023758 (n + 1)) (A130321 n)).toNat

end

end A210765.P15584491463365281071

/-! ## A210765.P9038057995440537214

`gcd(A056594(A286815(n)), A317533(n+1))`
-/

namespace A210765.P9038057995440537214
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A056594 (A286815 n).toNat) (A317533 (n + 1))

end

end A210765.P9038057995440537214

/-! ## A210765.P17753221752637122219

`A340785(A099627(n))`
-/

namespace A210765.P17753221752637122219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340785 (A099627 n).toNat

end

end A210765.P17753221752637122219

/-! ## A210765.P4413489521277969758

`gcd(A083856(n), A168534(n+1))`
-/

namespace A210765.P4413489521277969758
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A083856 n) (A168534 (n + 1))

end

end A210765.P4413489521277969758

/-!
# A210766: Number of 8-hoops with n symbols and no a-rooted trees.

The programs for A210766, the canonical program `A210766.P5334634781697306840` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A210766 has offset 1).

The definition of A210766 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A210766.P5334634781697306840

`ogf((1+4x+60x^2+319x^3+844x^4+903x^5+355x^6+34x^7)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A210766

/-- `ogf((1+4x+60x^2+319x^3+844x^4+903x^5+355x^6+34x^7)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P5334634781697306840.Spec : Prop :=
  ∀ n, P5334634781697306840.a n = A210766 (n + 1)

theorem P5334634781697306840.correct : P5334634781697306840.Spec := by
  intro n
  simp only [A210766, Nat.add_sub_cancel]

end A210766

/-! ## A210766.P1494280345633988978

`(n+1)*((n+1)*((n+1)*((n+1)*((n+1)*((n+1)*((n-7)*(n+1)+36)-92)+155)-148)+88)/16-1)`
-/

namespace A210766.P1494280345633988978
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * (((n + 1 : ℤ) * ((n + 1 : ℤ) * ((n + 1 : ℤ) * ((n + 1 : ℤ) * ((n + 1 : ℤ) * (((n : ℤ) - 7) * (n + 1 : ℤ) + 36) - 92) + 155) - 148) + 88) : ℚ) / 16 - 1)

end

end A210766.P1494280345633988978

namespace A210766

/-- `(n+1)*((n+1)*((n+1)*((n+1)*((n+1)*((n+1)*((n-7)*(n+1)+36)-92)+155)-148)+88)/16-1)` -/
def P1494280345633988978.Spec : Prop :=
  ∀ n, P1494280345633988978.a n = (A210766 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1494280345633988978.correct : P1494280345633988978.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A210766, Nat.add_sub_cancel, A210766.P1494280345633988978.a, A210766.P5334634781697306840.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A210766

/-!
# A210767: Numbers whose digit sum as well as sum of the 4th powers of the digits is a prime.

The programs for A210767, there is no canonical definition to state claims against.
-/

/-! ## A210767.P6131465141178869189

`A227823(comp[A179627(3*n+2)-2]+1)`
-/

namespace A210767.P6131465141178869189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179627 (3 * n + 2) - 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227823 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1)

end

end A210767.P6131465141178869189

/-!
# A210770: a(1) = 1, a(2) = 2; for n > 1, a(2*n+2) = smallest number not yet seen, a(2*n+1) = a(2*n) + a(2*n+2).

The programs for A210770, there is no canonical definition to state claims against.
-/

/-! ## A210770.P17599925465658687748

`fo[A210771(n+1)-1]+1`
-/

namespace A210770.P17599925465658687748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210771 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A210770.P17599925465658687748

/-! ## A210770.P9172761532685907280

`A002264(A095720(3*n+4)%A095751(2*(n+1)))`
-/

namespace A210770.P9172761532685907280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (Int.tmod (A095720 (3 * n + 4)) (A095751 (2 * (n + 1)))).toNat

end

end A210770.P9172761532685907280

/-!
# A210771: Inverse permutation to A210770.

The programs for A210771, there is no canonical definition to state claims against.
-/

/-! ## A210771.P6189998448810226541

`fo[A210770(n+1)-1]+1`
-/

namespace A210771.P6189998448810226541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210770 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A210771.P6189998448810226541

/-! ## A210771.P17178841214831737884

`A000034(A010753(n))*A004396(n+1)`
-/

namespace A210771.P17178841214831737884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A010753 n).toNat * A004396 (n + 1)

end

end A210771.P17178841214831737884

/-! ## A210771.P10267087242227162490

`A022303(A134126(n+1))*A157685(2*n+3)`
-/

namespace A210771.P10267087242227162490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022303 (A134126 (n + 1)).toNat * A157685 (2 * n + 3)

end

end A210771.P10267087242227162490

/-! ## A210771.P498649123901904546

`A064786(n+1)-A008683(A001793(n+1))`
-/

namespace A210771.P498649123901904546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064786 (n + 1) - A008683 (A001793 (n + 1)).toNat

end

end A210771.P498649123901904546

/-! ## A210771.P5202998843216888131

`A186421(A153351(n+1)%(A300397(n+1)+1))`
-/

namespace A210771.P5202998843216888131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186421 (Int.tmod (A153351 (n + 1)) (A300397 (n + 1) + 1)).toNat

end

end A210771.P5202998843216888131

/-!
# A210772: Number of partitions of 2^n into powers of 2 less than or equal to 8.

The programs for A210772, the canonical program `A210772.P8754564599079475200` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A210772 has offset 0).

The definition of A210772 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 113 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A210772.P8754564599079475200

`C(a(A008683(A005117(n))²)^(n-2)+3, 3)` with `a(0)=1, a(1)=2, a(2)=4`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A210772

/-- `C(a(A008683(A005117(n))²)^(n-2)+3, 3)` -/
def P8754564599079475200.Spec : Prop :=
  ∀ n, (P8754564599079475200.a n : ℤ) = A210772 n

theorem P8754564599079475200.correct : P8754564599079475200.Spec := by
  intro n
  simp only [A210772]

end A210772

/-! ## A210772.P8103296864184764086

`A152977(C(4+n, 2)+n)`
-/

namespace A210772.P8103296864184764086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152977 (Nat.choose (4 + n) 2 + n)

end

end A210772.P8103296864184764086

namespace A210772

/-- `A152977(C(4+n, 2)+n)` -/
def P8103296864184764086.Spec : Prop :=
  ∀ n, P8103296864184764086.a n = A210772 n

end A210772

/-! ## A210772.P2265288164911287522

`record[gcd(A152977(n), A262553(n+3))]`
-/

namespace A210772.P2265288164911287522
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A152977 n) (A262553 (n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A210772.P2265288164911287522

namespace A210772

/-- `record[gcd(A152977(n), A262553(n+3))]` -/
def P2265288164911287522.Spec : Prop :=
  ∀ n, (P2265288164911287522.a n : ℤ) = A210772 n

end A210772

/-! ## A210772.P18416218732736783913

`∪[A000292(A094373(n)), A272168(2*n)]`
-/

namespace A210772.P18416218732736783913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (A094373 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272168 (2 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A210772.P18416218732736783913

namespace A210772

/-- `∪[A000292(A094373(n)), A272168(2*n)]` -/
def P18416218732736783913.Spec : Prop :=
  ∀ n, (P18416218732736783913.a n : ℤ) = A210772 n

end A210772

/-! ## A210772.P2634674530238844267

`A008804(A131577(n))`
-/

namespace A210772.P2634674530238844267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008804 (A131577 n).toNat

end

end A210772.P2634674530238844267

namespace A210772

/-- `A008804(A131577(n))` -/
def P2634674530238844267.Spec : Prop :=
  ∀ n, P2634674530238844267.a n = A210772 n

end A210772

/-!
# A210773: Number of partitions of 2^n into powers of 2 less than or equal to 16.

The programs for A210773, there is no canonical definition to state claims against.
-/

/-! ## A210773.P14837256349310984836

`A152977(∑[n+5]+5)`
-/

namespace A210773.P14837256349310984836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152977 (∑ j ∈ Finset.range (n + 1), f1 j + 5)

end

end A210773.P14837256349310984836

/-! ## A210773.P2245085059207858896

`record[A152977(n)^A103452(n+4)]`
-/

namespace A210773.P2245085059207858896
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A152977 n : ℚ) ^ (A103452 (n + 4) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A210773.P2245085059207858896

/-! ## A210773.P9928374027851458413

`A088932(floor(2^(n-1)))`
-/

namespace A210773.P9928374027851458413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088932 ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋.toNat

end

end A210773.P9928374027851458413

/-! ## A210773.P5475278644921288473

`A008644(2^n)`
-/

namespace A210773.P5475278644921288473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008644 (2 ^ n)

end

end A210773.P5475278644921288473

/-!
# A210774: Number of partitions of 2^n into powers of 2 less than or equal to 32.

The programs for A210774, there is no canonical definition to state claims against.
-/

/-! ## A210774.P11959131296453895881

`A152977(C(6+n, 2)+n)`
-/

namespace A210774.P11959131296453895881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152977 (Nat.choose (6 + n) 2 + n)

end

end A210774.P11959131296453895881

/-! ## A210774.P11782746123374977170

`record[A152977(A055999(n))]`
-/

namespace A210774.P11782746123374977170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152977 (A055999 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A210774.P11782746123374977170

/-! ## A210774.P13593611702889366884

`A088954(A131577(n))`
-/

namespace A210774.P13593611702889366884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088954 (A131577 n).toNat

end

end A210774.P13593611702889366884

/-! ## A210774.P15930336275814992685

`A008645(2^n)`
-/

namespace A210774.P15930336275814992685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008645 (2 ^ n)

end

end A210774.P15930336275814992685

/-!
# A210775: Number of partitions of 2^n into powers of 2 less than or equal to 64.

The programs for A210775, there is no canonical definition to state claims against.
-/

/-! ## A210775.P10227916879241746124

`A152977(eq[6, A025581(n)])`
-/

namespace A210775.P10227916879241746124
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152977 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A210775.P10227916879241746124

/-!
# A210776: Number of partitions of 2^n into powers of 2 less than or equal to 128.

The programs for A210776, there is no canonical definition to state claims against.
-/

/-! ## A210776.P10752392098249864394

`A152977(eq[7, A025581(n)])`
-/

namespace A210776.P10752392098249864394
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152977 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A210776.P10752392098249864394

/-!
# A210777: Number of partitions of 2^n into powers of 2 less than or equal to 256.

The programs for A210777, there is no canonical definition to state claims against.
-/

/-! ## A210777.P4384722572069189405

`A152977(eq[8, A025581(n)])`
-/

namespace A210777.P4384722572069189405
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152977 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A210777.P4384722572069189405

/-!
# A210778: Number of partitions of 2^n into powers of 2 less than or equal to 512.

The programs for A210778, there is no canonical definition to state claims against.
-/

/-! ## A210778.P12782269762812685607

`A152977(A056000(n+6))`
-/

namespace A210778.P12782269762812685607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152977 (A056000 (n + 6)).toNat

end

end A210778.P12782269762812685607

/-!
# A210779: Number of partitions of 2^n into powers of 2 less than or equal to 1024.

The programs for A210779, there is no canonical definition to state claims against.
-/

/-! ## A210779.P3793796341995273345

`A152977(eq[10, A025581(n)])`
-/

namespace A210779.P3793796341995273345
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152977 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A210779.P3793796341995273345

/-! ## A210779.P13263160836650804824

`record[A125790(A345703(n+3)+n)]`
-/

namespace A210779.P13263160836650804824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125790 (A345703 (n + 3) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A210779.P13263160836650804824

/-! ## A210779.P18335641982695090412

`A178798(A005252(n))+A002577(n)`
-/

namespace A210779.P18335641982695090412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178798 (A005252 n).toNat + A002577 n

end

end A210779.P18335641982695090412

/-! ## A210779.P2252663476714844781

`A002577(n)-A046660(A022185(n))`
-/

namespace A210779.P2252663476714844781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002577 n - A046660 (A022185 n).toNat

end

end A210779.P2252663476714844781

/-! ## A210779.P4934064419753996597

`A002577(n)-A127708(A000041(n))`
-/

namespace A210779.P4934064419753996597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002577 n - A127708 (A000041 n).toNat

end

end A210779.P4934064419753996597

/-!
# A210780: Number of n X n 1..4 arrays with no element with value z exactly a city block distance of z from another element with value z.

The programs for A210780, there is no canonical definition to state claims against.
-/

/-! ## A210780.P7029073262397560113

`A210788(∑[4*n]+1)`
-/

namespace A210780.P7029073262397560113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210788 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A210780.P7029073262397560113

/-!
# A210781: Number of n X 1 1..4 arrays with no element with value z exactly a city block distance of z from another element with value z.

The programs for A210781, there is no canonical definition to state claims against.
-/

/-! ## A210781.P18327098621735465697

`A210788(∑[n]+1)`
-/

namespace A210781.P18327098621735465697
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210788 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A210781.P18327098621735465697

/-! ## A210781.P17025399321102888555

`record[A010054(n)*A210788(n+1)]`
-/

namespace A210781.P17025399321102888555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A210788 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A210781.P17025399321102888555

/-! ## A210781.P9515808855396146361

`record[A103451(n)*A210788(n+1)]`
-/

namespace A210781.P9515808855396146361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103451 n * A210788 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A210781.P9515808855396146361

/-! ## A210781.P12147379824387950687

`record[A176224(n)*A210788(n+1)]`
-/

namespace A210781.P12147379824387950687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176224 n * A210788 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A210781.P12147379824387950687

/-! ## A210781.P14588196072026993619

`record[A210788(n+1)/A193632(n)]`
-/

namespace A210781.P14588196072026993619
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A210788 (n + 1) : ℚ) / (A193632 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A210781.P14588196072026993619

/-!
# A210782: Number of nX2 1..4 arrays with no element with value z exactly a city block distance of z from another element with value z.

The programs for A210782, there is no canonical definition to state claims against.
-/

/-! ## A210782.P12546110760407213993

`A210788(∑[1+n]+2)`
-/

namespace A210782.P12546110760407213993
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210788 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A210782.P12546110760407213993

/-! ## A210782.P10899794187840355884

`record[A010054(n)*A210788(n+2)]`
-/

namespace A210782.P10899794187840355884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A210788 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A210782.P10899794187840355884

/-! ## A210782.P18063127473587967775

`record[root(A210788(n+2), A059268(n))]`
-/

namespace A210782.P18063127473587967775
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A210788 (n + 2) : ℝ) ^ (1 / (A059268 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A210782.P18063127473587967775

/-! ## A210782.P11056153573642084040

`record[gcd(A210788(n+2), A244131(n))]`
-/

namespace A210782.P11056153573642084040
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A210788 (n + 2)) (A244131 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A210782.P11056153573642084040

/-! ## A210782.P15617954402285017066

`record[root(A210788(n+2), A002260(n+1))]`
-/

namespace A210782.P15617954402285017066
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A210788 (n + 2) : ℝ) ^ (1 / (A002260 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A210782.P15617954402285017066

/-!
# A210783: Number of nX3 1..4 arrays with no element with value z exactly a city block distance of z from another element with value z.

The programs for A210783, there is no canonical definition to state claims against.
-/

/-! ## A210783.P11426724006038234026

`A210788(∑[n+2]+4)`
-/

namespace A210783.P11426724006038234026
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210788 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A210783.P11426724006038234026

/-!
# A210784: Number of nX4 1..4 arrays with no element with value z exactly a city block distance of z from another element with value z.

The programs for A210784, there is no canonical definition to state claims against.
-/

/-! ## A210784.P5594749532397265411

`A210788(A374004(n+1))`
-/

namespace A210784.P5594749532397265411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210788 (A374004 (n + 1)).toNat

end

end A210784.P5594749532397265411

/-! ## A210784.P6534975282068108047

`A210788(A141214(n+1))`
-/

namespace A210784.P6534975282068108047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210788 (A141214 (n + 1)).toNat

end

end A210784.P6534975282068108047

/-!
# A210785: Number of nX5 1..4 arrays with no element with value z exactly a city block distance of z from another element with value z.

The programs for A210785, there is no canonical definition to state claims against.
-/

/-! ## A210785.P17916553382724154709

`A210788(A374005(n+1))`
-/

namespace A210785.P17916553382724154709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210788 (A374005 (n + 1)).toNat

end

end A210785.P17916553382724154709

/-!
# A210786: Number of nX6 1..4 arrays with no element with value z exactly a city block distance of z from another element with value z.

The programs for A210786, there is no canonical definition to state claims against.
-/

/-! ## A210786.P12639646830778619067

`A210788(A374007(n+1))`
-/

namespace A210786.P12639646830778619067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210788 (A374007 (n + 1)).toNat

end

end A210786.P12639646830778619067

/-!
# A210787: Number of nX7 1..4 arrays with no element with value z exactly a city block distance of z from another element with value z.

The programs for A210787, there is no canonical definition to state claims against.
-/

/-! ## A210787.P16070954893290469174

`A210788(A374008(n+1))`
-/

namespace A210787.P16070954893290469174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210788 (A374008 (n + 1)).toNat

end

end A210787.P16070954893290469174

/-!
# A210788: T(n,k)=Number of nXk 1..4 arrays with no element with value z exactly a city block distance of z from another element with value z.

The programs for A210788, there is no canonical definition to state claims against.
-/

/-! ## A210788.P16889435214337898874

`A055086(A077333(n+1))-n`
-/

namespace A210788.P16889435214337898874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 (A077333 (n + 1)).toNat - (n : ℤ)

end

end A210788.P16889435214337898874

/-!
# A210789: Triangle of coefficients of polynomials u(n,x) jointly generated with A210790; see the Formula section.

The programs for A210789, the canonical program `A210789.P14858827717026280168` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A210789 has offset 1).

The definition of A210789 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A210789.P14858827717026280168

`T(n-1,k-1)+T(n-2,k)+T(n-2,k-1)+T(row(n)-2, col(n)-2)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A210789

/-- `T(n-1,k-1)+T(n-2,k)+T(n-2,k-1)+T(row(n)-2, col(n)-2)` -/
def P14858827717026280168.Spec : Prop :=
  ∀ n, (P14858827717026280168.a n : ℤ) = A210789 (n + 1)

theorem P14858827717026280168.correct : P14858827717026280168.Spec := by
  intro n
  simp only [A210789, Nat.add_sub_cancel]

end A210789

/-! ## A210789.P16388966723858392646

`T(row(n)-2, col(n)-2)+T(n-2,k-1)+T(n-2,k)+T(n-1,k-1)` with `a(0)=1, a(1)=1`
-/

namespace A210789.P16388966723858392646
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2) + SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triUp2 a n + SequenceMachineLib.triUpLeft a n

end

end A210789.P16388966723858392646

namespace A210789

/-- `T(row(n)-2, col(n)-2)+T(n-2,k-1)+T(n-2,k)+T(n-1,k-1)` -/
def P16388966723858392646.Spec : Prop :=
  ∀ n, (P16388966723858392646.a n : ℤ) = A210789 (n + 1)

end A210789

/-! ## A210789.P14510118389242217969

`(A210805(n+1)+A210797(n+1))/2`
-/

namespace A210789.P14510118389242217969
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A210805 (n + 1) + A210797 (n + 1) : ℚ) / 2

end

end A210789.P14510118389242217969

namespace A210789

/-- `(A210805(n+1)+A210797(n+1))/2` -/
def P14510118389242217969.Spec : Prop :=
  ∀ n, P14510118389242217969.a n = (A210789 (n + 1) : ℚ)

end A210789

/-! ## A210789.P12456072181579990218

`A210805(n+1)+A014682(A210797(n+1)-A210805(n+1))`
-/

namespace A210789.P12456072181579990218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210805 (n + 1) + A014682 (A210797 (n + 1) - A210805 (n + 1)).toNat

end

end A210789.P12456072181579990218

namespace A210789

/-- `A210805(n+1)+A014682(A210797(n+1)-A210805(n+1))` -/
def P12456072181579990218.Spec : Prop :=
  ∀ n, P12456072181579990218.a n = A210789 (n + 1)

end A210789

/-! ## A210789.P9179198953495009784

`A014682(A210805(n+1)+A210797(n+1))`
-/

namespace A210789.P9179198953495009784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A210805 (n + 1) + A210797 (n + 1)).toNat

end

end A210789.P9179198953495009784

namespace A210789

/-- `A014682(A210805(n+1)+A210797(n+1))` -/
def P9179198953495009784.Spec : Prop :=
  ∀ n, P9179198953495009784.a n = A210789 (n + 1)

end A210789

/-! ## A210789.P8533103224726448668

`A210805(n+1)+A004525(A210797(n+1)-A210805(n+1))`
-/

namespace A210789.P8533103224726448668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210805 (n + 1) + A004525 (A210797 (n + 1) - A210805 (n + 1)).toNat

end

end A210789.P8533103224726448668

namespace A210789

/-- `A210805(n+1)+A004525(A210797(n+1)-A210805(n+1))` -/
def P8533103224726448668.Spec : Prop :=
  ∀ n, P8533103224726448668.a n = A210789 (n + 1)

end A210789

/-! ## A210789.P12211860099990225962

`A210805(n+1)+A025480(A210797(n+1)-A210805(n+1))`
-/

namespace A210789.P12211860099990225962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210805 (n + 1) + A025480 (A210797 (n + 1) - A210805 (n + 1)).toNat

end

end A210789.P12211860099990225962

namespace A210789

/-- `A210805(n+1)+A025480(A210797(n+1)-A210805(n+1))` -/
def P12211860099990225962.Spec : Prop :=
  ∀ n, P12211860099990225962.a n = A210789 (n + 1)

end A210789

/-! ## A210789.P6030869788547446110

`A210805(n+1)+A029578(A210797(n+1)-A210805(n+1))`
-/

namespace A210789.P6030869788547446110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210805 (n + 1) + A029578 (A210797 (n + 1) - A210805 (n + 1)).toNat

end

end A210789.P6030869788547446110

namespace A210789

/-- `A210805(n+1)+A029578(A210797(n+1)-A210805(n+1))` -/
def P6030869788547446110.Spec : Prop :=
  ∀ n, P6030869788547446110.a n = A210789 (n + 1)

end A210789

/-! ## A210789.P10068601789807455065

`A210805(n+1)+A078898(A210797(n+1)-A210805(n+1))`
-/

namespace A210789.P10068601789807455065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210805 (n + 1) + A078898 (A210797 (n + 1) - A210805 (n + 1)).toNat

end

end A210789.P10068601789807455065

namespace A210789

/-- `A210805(n+1)+A078898(A210797(n+1)-A210805(n+1))` -/
def P10068601789807455065.Spec : Prop :=
  ∀ n, P10068601789807455065.a n = A210789 (n + 1)

end A210789

/-! ## A210789.P12024996296828400797

`∑{d}[A210805(n+1)+A210797(n+1)+1, A349136(#)]-1`
-/

namespace A210789.P12024996296828400797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210805 (n + 1) + A210797 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A349136 d - 1

end

end A210789.P12024996296828400797

namespace A210789

/-- `∑{d}[A210805(n+1)+A210797(n+1)+1, A349136(#)]-1` -/
def P12024996296828400797.Spec : Prop :=
  ∀ n, P12024996296828400797.a n = A210789 (n + 1)

end A210789

/-!
# A210790: Triangle of coefficients of polynomials v(n,x) jointly generated with A210789; see the Formula section.

The programs for A210790, the canonical program `A210790.P186242972899433425` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A210790 has offset 1).

The definition of A210790 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A210790.P186242972899433425

`T(n-1,k-1)+T(n-2,k)+T(n-2,k-1)+T(row(n)-2, col(n)-2)` with `a(0)=1, a(1)=1, a(2)=2`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A210790

/-- `T(n-1,k-1)+T(n-2,k)+T(n-2,k-1)+T(row(n)-2, col(n)-2)` -/
def P186242972899433425.Spec : Prop :=
  ∀ n, (P186242972899433425.a n : ℤ) = A210790 (n + 1)

theorem P186242972899433425.correct : P186242972899433425.Spec := by
  intro n
  simp only [A210790, Nat.add_sub_cancel]

end A210790

/-! ## A210790.P3358854833249707067

`T(row(n)-2, col(n)-2)+T(n-2,k-1)+T(n-2,k)+T(n-1,k-1)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A210790.P3358854833249707067
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2) + SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triUp2 a n + SequenceMachineLib.triUpLeft a n

end

end A210790.P3358854833249707067

namespace A210790

/-- `T(row(n)-2, col(n)-2)+T(n-2,k-1)+T(n-2,k)+T(n-1,k-1)` -/
def P3358854833249707067.Spec : Prop :=
  ∀ n, (P3358854833249707067.a n : ℤ) = A210790 (n + 1)

end A210790

/-! ## A210790.P17934442359128849267

`(A210806(n+1)+A210798(n+1))/2`
-/

namespace A210790.P17934442359128849267
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A210806 (n + 1) + A210798 (n + 1) : ℚ) / 2

end

end A210790.P17934442359128849267

namespace A210790

/-- `(A210806(n+1)+A210798(n+1))/2` -/
def P17934442359128849267.Spec : Prop :=
  ∀ n, P17934442359128849267.a n = (A210790 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17934442359128849267.correct : P17934442359128849267.Spec := by
  intro n
  simp only [A210790, Nat.add_sub_cancel, A210790.P17934442359128849267.a, A210790.P186242972899433425.a, A210798, A210798.P17110340087417227329.a, A210806, A210806.P10792615386777460782.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A210790

/-! ## A210790.P762270690354057891

`A210806(n+1)+A014682(A210798(n+1)-A210806(n+1))`
-/

namespace A210790.P762270690354057891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210806 (n + 1) + A014682 (A210798 (n + 1) - A210806 (n + 1)).toNat

end

end A210790.P762270690354057891

namespace A210790

/-- `A210806(n+1)+A014682(A210798(n+1)-A210806(n+1))` -/
def P762270690354057891.Spec : Prop :=
  ∀ n, P762270690354057891.a n = A210790 (n + 1)

end A210790

/-! ## A210790.P2433380894257022638

`A014682(A210806(n+1)+A210798(n+1))`
-/

namespace A210790.P2433380894257022638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A210806 (n + 1) + A210798 (n + 1)).toNat

end

end A210790.P2433380894257022638

namespace A210790

/-- `A014682(A210806(n+1)+A210798(n+1))` -/
def P2433380894257022638.Spec : Prop :=
  ∀ n, P2433380894257022638.a n = A210790 (n + 1)

end A210790

/-! ## A210790.P13952685374589715765

`A210806(n+1)+A004525(A210798(n+1)-A210806(n+1))`
-/

namespace A210790.P13952685374589715765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210806 (n + 1) + A004525 (A210798 (n + 1) - A210806 (n + 1)).toNat

end

end A210790.P13952685374589715765

namespace A210790

/-- `A210806(n+1)+A004525(A210798(n+1)-A210806(n+1))` -/
def P13952685374589715765.Spec : Prop :=
  ∀ n, P13952685374589715765.a n = A210790 (n + 1)

end A210790

/-! ## A210790.P9552477697419713166

`A210806(n+1)+A025480(A210798(n+1)-A210806(n+1))`
-/

namespace A210790.P9552477697419713166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210806 (n + 1) + A025480 (A210798 (n + 1) - A210806 (n + 1)).toNat

end

end A210790.P9552477697419713166

namespace A210790

/-- `A210806(n+1)+A025480(A210798(n+1)-A210806(n+1))` -/
def P9552477697419713166.Spec : Prop :=
  ∀ n, P9552477697419713166.a n = A210790 (n + 1)

end A210790

/-! ## A210790.P2857112354881745875

`A210806(n+1)+A029578(A210798(n+1)-A210806(n+1))`
-/

namespace A210790.P2857112354881745875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210806 (n + 1) + A029578 (A210798 (n + 1) - A210806 (n + 1)).toNat

end

end A210790.P2857112354881745875

namespace A210790

/-- `A210806(n+1)+A029578(A210798(n+1)-A210806(n+1))` -/
def P2857112354881745875.Spec : Prop :=
  ∀ n, P2857112354881745875.a n = A210790 (n + 1)

end A210790

/-! ## A210790.P7620668757349429618

`A210806(n+1)+A078898(A210798(n+1)-A210806(n+1))`
-/

namespace A210790.P7620668757349429618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210806 (n + 1) + A078898 (A210798 (n + 1) - A210806 (n + 1)).toNat

end

end A210790.P7620668757349429618

namespace A210790

/-- `A210806(n+1)+A078898(A210798(n+1)-A210806(n+1))` -/
def P7620668757349429618.Spec : Prop :=
  ∀ n, P7620668757349429618.a n = A210790 (n + 1)

end A210790

/-! ## A210790.P12899027935016947651

`A325642(A210806(n+1)+A210798(n+1))`
-/

namespace A210790.P12899027935016947651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325642 (A210806 (n + 1) + A210798 (n + 1)).toNat

end

end A210790.P12899027935016947651

namespace A210790

/-- `A325642(A210806(n+1)+A210798(n+1))` -/
def P12899027935016947651.Spec : Prop :=
  ∀ n, P12899027935016947651.a n = A210790 (n + 1)

end A210790

/-!
# A210791: Triangle of coefficients of polynomials u(n,x) jointly generated with A210792; see the Formula section.

The programs for A210791, the canonical program `A210791.P1628294578724670186` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A210791 has offset 1).

The definition of A210791 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A210791.P1628294578724670186

`3*T(n-1,k)+T(n-1,k-1)-2*T(n-2,k)-2*T(n-2,k-1)+T(row(n)-2, col(n)-2)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A210791

/-- `3*T(n-1,k)+T(n-1,k-1)-2*T(n-2,k)-2*T(n-2,k-1)+T(row(n)-2, col(n)-2)` -/
def P1628294578724670186.Spec : Prop :=
  ∀ n, P1628294578724670186.a n = A210791 (n + 1)

theorem P1628294578724670186.correct : P1628294578724670186.Spec := by
  intro n
  simp only [A210791, Nat.add_sub_cancel]

end A210791

/-!
# A210792: Triangle of coefficients of polynomials v(n,x) jointly generated with A210791; see the Formula section.

The programs for A210792, the canonical program `A210792.P15215673554274324399` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A210792 has offset 1).

The definition of A210792 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A210792.P15215673554274324399

`3*T(n-1,k)+T(n-1,k-1)-2*T(n-2,k)-2*T(n-2,k-1)+T(row(n)-2, col(n)-2)` with `a(0)=1, a(1)=1, a(2)=2`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A210792

/-- `3*T(n-1,k)+T(n-1,k-1)-2*T(n-2,k)-2*T(n-2,k-1)+T(row(n)-2, col(n)-2)` -/
def P15215673554274324399.Spec : Prop :=
  ∀ n, P15215673554274324399.a n = A210792 (n + 1)

theorem P15215673554274324399.correct : P15215673554274324399.Spec := by
  intro n
  simp only [A210792, Nat.add_sub_cancel]

end A210792

/-! ## A210792.P16165452944807159655

`A242453(A072248(n+2))`
-/

namespace A210792.P16165452944807159655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242453 (A072248 (n + 2)).toNat

end

end A210792.P16165452944807159655

namespace A210792

/-- `A242453(A072248(n+2))` -/
def P16165452944807159655.Spec : Prop :=
  ∀ n, P16165452944807159655.a n = A210792 (n + 1)

end A210792

/-! ## A210792.P7463495279121723999

`A329534(A208932(n+1)+1)`
-/

namespace A210792.P7463495279121723999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329534 (A208932 (n + 1) + 1).toNat

end

end A210792.P7463495279121723999

namespace A210792

/-- `A329534(A208932(n+1)+1)` -/
def P7463495279121723999.Spec : Prop :=
  ∀ n, P7463495279121723999.a n = A210792 (n + 1)

end A210792

/-! ## A210792.P14314184405706683863

`A346127(A141689(n+1)+A002262(n))`
-/

namespace A210792.P14314184405706683863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346127 (A141689 (n + 1) + A002262 n).toNat

end

end A210792.P14314184405706683863

namespace A210792

/-- `A346127(A141689(n+1)+A002262(n))` -/
def P14314184405706683863.Spec : Prop :=
  ∀ n, P14314184405706683863.a n = A210792 (n + 1)

end A210792

/-!
# A210793: Triangle of coefficients of polynomials u(n,x) jointly generated with A210794; see the Formula section.

The programs for A210793, the canonical program `A210793.P12205647456727351527` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A210793 has offset 1).

The definition of A210793 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A210793.P12205647456727351527

`T(n-1,k-1)+3*T(n-2,k)+2*T(n-2,k-1)+T(row(n)-2, col(n)-2)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A210793

/-- `T(n-1,k-1)+3*T(n-2,k)+2*T(n-2,k-1)+T(row(n)-2, col(n)-2)` -/
def P12205647456727351527.Spec : Prop :=
  ∀ n, (P12205647456727351527.a n : ℤ) = A210793 (n + 1)

theorem P12205647456727351527.correct : P12205647456727351527.Spec := by
  intro n
  simp only [A210793, Nat.add_sub_cancel]

end A210793

/-!
# A210794: Triangle of coefficients of polynomials v(n,x) jointly generated with A210793; see the Formula section.

The programs for A210794, the canonical program `A210794.P12401355337927749318` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A210794 has offset 1).

The definition of A210794 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A210794.P12401355337927749318

`T(n-1,k-1)+3*T(n-2,k)+2*T(n-2,k-1)+T(row(n)-2, col(n)-2)` with `a(0)=1, a(1)=1, a(2)=2`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A210794

/-- `T(n-1,k-1)+3*T(n-2,k)+2*T(n-2,k-1)+T(row(n)-2, col(n)-2)` -/
def P12401355337927749318.Spec : Prop :=
  ∀ n, (P12401355337927749318.a n : ℤ) = A210794 (n + 1)

theorem P12401355337927749318.correct : P12401355337927749318.Spec := by
  intro n
  simp only [A210794, Nat.add_sub_cancel]

end A210794

/-!
# A210795: Triangle of coefficients of polynomials u(n,x) jointly generated with A210796; see the Formula section.

The programs for A210795, there is no canonical definition to state claims against.
-/

/-! ## A210795.P14019015395303329096

`A072660(floor(π*(3/2)^n))-A002260(n+1)`
-/

namespace A210795.P14019015395303329096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072660 ⌊Real.pi * (((3 : ℚ) / 2) ^ n : ℝ)⌋.toNat - A002260 (n + 1)

end

end A210795.P14019015395303329096

/-! ## A210795.P3219835184992341609

`A088519(A063007(n)+Δ[A137594(n)])`
-/

namespace A210795.P3219835184992341609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137594 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088519 (A063007 n + (f1 (n + 1) - f1 n)).toNat

end

end A210795.P3219835184992341609

/-! ## A210795.P4230116866929037153

`A054521(A018280(n+1))+A051601(n)`
-/

namespace A210795.P4230116866929037153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054521 (A018280 (n + 1)).toNat + A051601 n

end

end A210795.P4230116866929037153

/-! ## A210795.P4996384905404740066

`A122285(n)+A069288(A057151(n+1))`
-/

namespace A210795.P4996384905404740066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122285 n + A069288 (A057151 (n + 1)).toNat

end

end A210795.P4996384905404740066

/-! ## A210795.P11270815864676394735

`A181940(A060540(n+1))+A181940(n)`
-/

namespace A210795.P11270815864676394735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181940 (A060540 (n + 1)).toNat + A181940 n

end

end A210795.P11270815864676394735

/-!
# A210796: Triangle of coefficients of polynomials v(n,x) jointly generated with A210795; see the Formula section.

The programs for A210796, the canonical program `A210796.P1139151506156987174` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A210796 has offset 1).

The definition of A210796 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9859 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A210796.P1139151506156987174

`A210790(comp[∑[n]]+1)-A210789(n+1)`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A210796

/-- `A210790(comp[∑[n]]+1)-A210789(n+1)` -/
def P1139151506156987174.Spec : Prop :=
  ∀ n, P1139151506156987174.a n = A210796 (n + 1)

theorem P1139151506156987174.correct : P1139151506156987174.Spec := by
  intro n
  simp only [A210796, Nat.add_sub_cancel]

end A210796

/-!
# A210797: Triangle of coefficients of polynomials u(n,x) jointly generated with A210798; see the Formula section.

The programs for A210797, there is no canonical definition to state claims against.
-/

/-! ## A210797.P3540978250584681786

`2*A210789(n+1)-A210805(n+1)`
-/

namespace A210797.P3540978250584681786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A210789 (n + 1) - A210805 (n + 1)

end

end A210797.P3540978250584681786

/-! ## A210797.P1931490828504276495

`A210805(n+1)+A005843(A210789(n+1)-A210805(n+1))`
-/

namespace A210797.P1931490828504276495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210805 (n + 1) + A005843 (A210789 (n + 1) - A210805 (n + 1)).toNat

end

end A210797.P1931490828504276495

/-! ## A210797.P16853230974444386906

`A004277(A210789(n+1))-A210805(n+1)`
-/

namespace A210797.P16853230974444386906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A210789 (n + 1)).toNat - A210805 (n + 1)

end

end A210797.P16853230974444386906

/-! ## A210797.P10790116495582795538

`2*A210789(n+1)-∑{e}[A172516(A210790(n+1)), #]`
-/

namespace A210797.P10790116495582795538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172516 (A210790 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A210789 (n + 1) - ((∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p : ℕ) : ℤ)

end

end A210797.P10790116495582795538

/-! ## A210797.P8142358189532332032

`floor(A198454(A208761(n+1))/2)`
-/

namespace A210797.P8142358189532332032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A198454 (A208761 (n + 1)).toNat : ℚ) / 2⌋

end

end A210797.P8142358189532332032

/-!
# A210798: Triangle of coefficients of polynomials v(n,x) jointly generated with A210797; see the Formula section.

The programs for A210798, the canonical program `A210798.P17110340087417227329` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A210798 has offset 1).

The definition of A210798 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A210798.P17110340087417227329

`T(row(n)-2, col(n)-2)+T(n-2,k-1)+T(n-2,k)+T(n-1,k-1)` with `a(0)=1, a(1)=2, a(2)=2`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A210798

/-- `T(row(n)-2, col(n)-2)+T(n-2,k-1)+T(n-2,k)+T(n-1,k-1)` -/
def P17110340087417227329.Spec : Prop :=
  ∀ n, (P17110340087417227329.a n : ℤ) = A210798 (n + 1)

theorem P17110340087417227329.correct : P17110340087417227329.Spec := by
  intro n
  simp only [A210798, Nat.add_sub_cancel]

end A210798

/-! ## A210798.P2570772214100590727

`2*A210790(n+1)-A210806(n+1)`
-/

namespace A210798.P2570772214100590727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A210790 (n + 1) - A210806 (n + 1)

end

end A210798.P2570772214100590727

namespace A210798

/-- `2*A210790(n+1)-A210806(n+1)` -/
def P2570772214100590727.Spec : Prop :=
  ∀ n, P2570772214100590727.a n = A210798 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2570772214100590727.correct : P2570772214100590727.Spec := by
  intro n
  simp only [A210798, Nat.add_sub_cancel, A210798.P2570772214100590727.a, A210798.P17110340087417227329.a, A210790, A210790.P186242972899433425.a, A210806, A210806.P10792615386777460782.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A210798

/-! ## A210798.P11544395369057243561

`A210790(n+1)+A210790(n+2)-A210789(n+2)`
-/

namespace A210798.P11544395369057243561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210790 (n + 1) + (A210790 (n + 2) - A210789 (n + 2))

end

end A210798.P11544395369057243561

namespace A210798

/-- `A210790(n+1)+A210790(n+2)-A210789(n+2)` -/
def P11544395369057243561.Spec : Prop :=
  ∀ n, P11544395369057243561.a n = A210798 (n + 1)

end A210798

/-! ## A210798.P2451292339393734679

`A004277(A210790(n+1))-A210806(n+1)`
-/

namespace A210798.P2451292339393734679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A210790 (n + 1)).toNat - A210806 (n + 1)

end

end A210798.P2451292339393734679

namespace A210798

/-- `A004277(A210790(n+1))-A210806(n+1)` -/
def P2451292339393734679.Spec : Prop :=
  ∀ n, P2451292339393734679.a n = A210798 (n + 1)

end A210798

