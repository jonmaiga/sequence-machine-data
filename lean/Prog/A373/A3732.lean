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
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C012
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C003
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A373200: Numbers k such that the k-th maximal antirun of squarefree numbers has length different from all prior maximal antiruns. Sorted positions of first appearances in A373127.

The programs for A373200, there is no canonical definition to state claims against.
-/

/-! ## A373200.P3142293611354743085

`A274651(A331328(n)-A052767(n))`
-/

namespace A373200.P3142293611354743085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274651 (A331328 n - A052767 n).toNat

end

end A373200.P3142293611354743085

/-! ## A373200.P4319321050747095981

`A363130(A363130(n+4)+A018097(n))`
-/

namespace A373200.P4319321050747095981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363130 (A363130 (n + 4) + A018097 n).toNat

end

end A373200.P4319321050747095981

/-!
# A373201: a(n) = smallest number m > 0 such that n followed by m 9's yields a prime, or -1 if no such m exists.

The programs for A373201, there is no canonical definition to state claims against.
-/

/-! ## A373201.P9577016760859505087

`or(A010206(A244164(n+1)), A054354(n+1))`
-/

namespace A373201.P9577016760859505087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A010206 (A244164 (n + 1)).toNat) (A054354 (n + 1))

end

end A373201.P9577016760859505087

/-! ## A373201.P8068224720392153288

`or(A054354(n+1), A275832(A280398(3*n+4)))`
-/

namespace A373201.P8068224720392153288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A054354 (n + 1)) (A275832 (A280398 (3 * n + 4)).toNat)

end

end A373201.P8068224720392153288

/-!
# A373203: a(n) = minimum k>1 such that n^k contains all distinct decimal digits of n.

The programs for A373203, there is no canonical definition to state claims against.
-/

/-! ## A373203.P15452624204305953402

`A391816(n)-A241768(A181937(n))`
-/

namespace A373203.P15452624204305953402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391816 n - A241768 (A181937 n).toNat

end

end A373203.P15452624204305953402

/-!
# A373205: Numbers m such that m^m == m (mod 10^(len(m) + 1)), where len(m) is the number of digits of m (A055642).

The programs for A373205, there is no canonical definition to state claims against.
-/

/-! ## A373205.P7814349067881665326

`∩[A087684(n+1), A376506(n+1)]`
-/

namespace A373205.P7814349067881665326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087684 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376506 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373205.P7814349067881665326

/-!
# A373209: Numbers k such that k^2 - 1 and k^2 + 1 have 8 divisors each.

The programs for A373209, there is no canonical definition to state claims against.
-/

/-! ## A373209.P15214424804126786676

`∩[A069062(n+1), A176686(n+1)]`
-/

namespace A373209.P15214424804126786676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069062 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373209.P15214424804126786676

/-! ## A373209.P15929324330710782217

`∩[A069062(n+1), A143718(n+1)]`
-/

namespace A373209.P15929324330710782217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069062 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143718 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373209.P15929324330710782217

/-!
# A373211: Signature sequence of Pi^2.

The programs for A373211, there is no canonical definition to state claims against.
-/

/-! ## A373211.P15632035058148198530

`A381963(n+1)%A063048(A373706(n))`
-/

namespace A373211.P15632035058148198530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A381963 (n + 1)) (A063048 (A373706 n).toNat)

end

end A373211.P15632035058148198530

/-! ## A373211.P1094848740319576039

`A381963(n+1)+A377131(A161700(n+1))`
-/

namespace A373211.P1094848740319576039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381963 (n + 1) + A377131 (A161700 (n + 1)).toNat

end

end A373211.P1094848740319576039

/-! ## A373211.P7677534033116908375

`A130544(A116945(3*n+4))*A381963(n+1)`
-/

namespace A373211.P7677534033116908375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130544 (A116945 (3 * n + 4)).toNat * A381963 (n + 1)

end

end A373211.P7677534033116908375

/-! ## A373211.P10486373675882773826

`A381963(n+1)%or(A195191(n+2), n)`
-/

namespace A373211.P10486373675882773826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A381963 (n + 1)) (Int.lor (A195191 (n + 2)) (n : ℤ))

end

end A373211.P10486373675882773826

/-! ## A373211.P13156668087915068857

`A381963(n+1)%A101247(2*n+3)`
-/

namespace A373211.P13156668087915068857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A381963 (n + 1)) (A101247 (2 * n + 3))

end

end A373211.P13156668087915068857

/-!
# A373212: Signature sequence of log(2).

The programs for A373212, there is no canonical definition to state claims against.
-/

/-! ## A373212.P6627272488298364916

`1+A025687(n+1)`
-/

namespace A373212.P6627272488298364916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A025687 (n + 1)

end

end A373212.P6627272488298364916

/-! ## A373212.P5092557352694898025

`val(A025625(1+n), 2)+1`
-/

namespace A373212.P5092557352694898025
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A025625 (1 + n)).toNat 2 + 1

end

end A373212.P5092557352694898025

/-! ## A373212.P15608157866533939835

`val(A107710(n+1), 13)+1`
-/

namespace A373212.P15608157866533939835
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A107710 (n + 1)).toNat 13 + 1

end

end A373212.P15608157866533939835

/-! ## A373212.P16821267094446289023

`A005496(A025687(n+1))`
-/

namespace A373212.P16821267094446289023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005496 (A025687 (n + 1)).toNat

end

end A373212.P16821267094446289023

/-! ## A373212.P4512702098042223709

`log2(gcd(A016116(n), A025625(n+1)))+1`
-/

namespace A373212.P4512702098042223709
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Int.gcd (A016116 n) (A025625 (n + 1)) : ℝ) + 1

end

end A373212.P4512702098042223709

/-! ## A373212.P6411843861212505033

`A000005(and(-A025625(n+1), A025625(n+1)))`
-/

namespace A373212.P6411843861212505033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (Int.land (-A025625 (n + 1)) (A025625 (n + 1))).toNat

end

end A373212.P6411843861212505033

/-!
# A373216: Expansion of Sum_{k>=0} x^(6^k) / (1 - x^(6^k)).

The programs for A373216, the canonical program `A373216.P7487443510787612831` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373216 has offset 1).

The definition of A373216 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373216.P8440893419661051970

`val(n+1, 6)+1`
-/

namespace A373216.P8440893419661051970
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 6 + 1

end

end A373216.P8440893419661051970

namespace A373216

/-- `val(n+1, 6)+1` -/
def P8440893419661051970.Spec : Prop :=
  ∀ n, (P8440893419661051970.a n : ℤ) = A373216 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8440893419661051970.correct : P8440893419661051970.Spec := by
  intro n
  simp only [A373216, Nat.add_sub_cancel, A373216.P8440893419661051970.a, A373216.P7487443510787612831.a, A122841, A122841.P30360687531022372.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A373216

/-! ## A373216.P7487443510787612831

`A122841(n+1)+1`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A373216

/-- `A122841(n+1)+1` -/
def P7487443510787612831.Spec : Prop :=
  ∀ n, P7487443510787612831.a n = A373216 (n + 1)

theorem P7487443510787612831.correct : P7487443510787612831.Spec := by
  intro n
  simp only [A373216, Nat.add_sub_cancel]

end A373216

/-! ## A373216.P17262761357236201245

`val(Δ[Δ[n*n²]], 6)`
-/

namespace A373216.P17262761357236201245
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (n + 1) - f1 n).toNat 6

end

end A373216.P17262761357236201245

namespace A373216

/-- `val(Δ[Δ[n*n²]], 6)` -/
def P17262761357236201245.Spec : Prop :=
  ∀ n, (P17262761357236201245.a n : ℤ) = A373216 (n + 1)

end A373216

/-! ## A373216.P12939325108166800836

`Δ[a(floor(n/6))+n]` with `a(0)=0`
-/

namespace A373216.P12939325108166800836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 ⌊(n : ℚ) / 6⌋.toNat + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373216.P12939325108166800836

namespace A373216

/-- `Δ[a(floor(n/6))+n]` -/
def P12939325108166800836.Spec : Prop :=
  ∀ n, P12939325108166800836.a n = A373216 (n + 1)

end A373216

/-! ## A373216.P4965957134030253460

`ceil(ratio[A303824(n)])`
-/

namespace A373216.P4965957134030253460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303824 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(f1 (n + 1) : ℚ) / (f1 n : ℚ)⌉

end

end A373216.P4965957134030253460

namespace A373216

/-- `ceil(ratio[A303824(n)])` -/
def P4965957134030253460.Spec : Prop :=
  ∀ n, P4965957134030253460.a n = A373216 (n + 1)

end A373216

/-! ## A373216.P13004158778334460471

`Δ[A054895(n)]+1`
-/

namespace A373216.P13004158778334460471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054895 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A373216.P13004158778334460471

namespace A373216

/-- `Δ[A054895(n)]+1` -/
def P13004158778334460471.Spec : Prop :=
  ∀ n, P13004158778334460471.a n = A373216 (n + 1)

end A373216

/-! ## A373216.P8306512402080786259

`A050320(A065331(n+1))`
-/

namespace A373216.P8306512402080786259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050320 (A065331 (n + 1)).toNat

end

end A373216.P8306512402080786259

namespace A373216

/-- `A050320(A065331(n+1))` -/
def P8306512402080786259.Spec : Prop :=
  ∀ n, P8306512402080786259.a n = A373216 (n + 1)

end A373216

/-! ## A373216.P7297444186997559575

`A001511(A214681(n+1))`
-/

namespace A373216.P7297444186997559575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A214681 (n + 1)).toNat

end

end A373216.P7297444186997559575

namespace A373216

/-- `A001511(A214681(n+1))` -/
def P7297444186997559575.Spec : Prop :=
  ∀ n, P7297444186997559575.a n = A373216 (n + 1)

end A373216

/-! ## A373216.P1058485302369117249

`A007814(A234959(n+1))+1`
-/

namespace A373216.P1058485302369117249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A234959 (n + 1)).toNat + 1

end

end A373216.P1058485302369117249

namespace A373216

/-- `A007814(A234959(n+1))+1` -/
def P1058485302369117249.Spec : Prop :=
  ∀ n, P1058485302369117249.a n = A373216 (n + 1)

end A373216

/-! ## A373216.P13561339223562854146

`A007949(A322361(n+1))+1`
-/

namespace A373216.P13561339223562854146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007949 (A322361 (n + 1)).toNat + 1

end

end A373216.P13561339223562854146

namespace A373216

/-- `A007949(A322361(n+1))+1` -/
def P13561339223562854146.Spec : Prop :=
  ∀ n, P13561339223562854146.a n = A373216 (n + 1)

end A373216

/-! ## A373216.P16362999223832764380

`A007814(A330749(n+1))+1`
-/

namespace A373216.P16362999223832764380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A330749 (n + 1)).toNat + 1

end

end A373216.P16362999223832764380

namespace A373216

/-- `A007814(A330749(n+1))+1` -/
def P16362999223832764380.Spec : Prop :=
  ∀ n, P16362999223832764380.a n = A373216 (n + 1)

end A373216

/-! ## A373216.P9584012809410405401

`A025656(A322316(n+1))+1`
-/

namespace A373216.P9584012809410405401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025656 (A322316 (n + 1)).toNat + 1

end

end A373216.P9584012809410405401

namespace A373216

/-- `A025656(A322316(n+1))+1` -/
def P9584012809410405401.Spec : Prop :=
  ∀ n, P9584012809410405401.a n = A373216 (n + 1)

end A373216

/-! ## A373216.P18065988995851804354

`A244417(2*A234959(n+1))`
-/

namespace A373216.P18065988995851804354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244417 (2 * A234959 (n + 1)).toNat

end

end A373216.P18065988995851804354

namespace A373216

/-- `A244417(2*A234959(n+1))` -/
def P18065988995851804354.Spec : Prop :=
  ∀ n, P18065988995851804354.a n = A373216 (n + 1)

end A373216

/-! ## A373216.P537914221256363995

`min(A001511(n+1), A051064(n+1))`
-/

namespace A373216.P537914221256363995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A001511 (n + 1)) (A051064 (n + 1))

end

end A373216.P537914221256363995

namespace A373216

/-- `min(A001511(n+1), A051064(n+1))` -/
def P537914221256363995.Spec : Prop :=
  ∀ n, P537914221256363995.a n = A373216 (n + 1)

end A373216

/-! ## A373216.P14515283598929097588

`A169611(n+1)+1-A244417(n+1)`
-/

namespace A373216.P14515283598929097588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169611 (n + 1) + (1 - A244417 (n + 1))

end

end A373216.P14515283598929097588

namespace A373216

/-- `A169611(n+1)+1-A244417(n+1)` -/
def P14515283598929097588.Spec : Prop :=
  ∀ n, P14515283598929097588.a n = A373216 (n + 1)

end A373216

/-! ## A373216.P9978289605899970701

`∑{d}[n+1, A023900(#)*A373397((n+1)/#)]`
-/

namespace A373216.P9978289605899970701
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A023900 d * A373397 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A373216.P9978289605899970701

namespace A373216

/-- `∑{d}[n+1, A023900(#)*A373397((n+1)/#)]` -/
def P9978289605899970701.Spec : Prop :=
  ∀ n, P9978289605899970701.a n = A373216 (n + 1)

end A373216

/-! ## A373216.P12164258283389500455

`∑{d}[n+1, A065333(#)*A373156((n+1)/#)]`
-/

namespace A373216.P12164258283389500455
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A065333 d * A373156 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A373216.P12164258283389500455

namespace A373216

/-- `∑{d}[n+1, A065333(#)*A373156((n+1)/#)]` -/
def P12164258283389500455.Spec : Prop :=
  ∀ n, P12164258283389500455.a n = A373216 (n + 1)

end A373216

/-! ## A373216.P4018406485243602717

`A122841(A008458(n+1))`
-/

namespace A373216.P4018406485243602717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122841 (A008458 (n + 1)).toNat

end

end A373216.P4018406485243602717

namespace A373216

/-- `A122841(A008458(n+1))` -/
def P4018406485243602717.Spec : Prop :=
  ∀ n, P4018406485243602717.a n = A373216 (n + 1)

end A373216

/-! ## A373216.P3198876110607616746

`runs[fp[A054895(n)]]`
-/

namespace A373216.P3198876110607616746
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054895 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373216.P3198876110607616746

namespace A373216

/-- `runs[fp[A054895(n)]]` -/
def P3198876110607616746.Spec : Prop :=
  ∀ n, (P3198876110607616746.a n : ℤ) = A373216 (n + 1)

end A373216

/-! ## A373216.P11096104143213479816

`A160094(A007092(n+1))`
-/

namespace A373216.P11096104143213479816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160094 (A007092 (n + 1)).toNat

end

end A373216.P11096104143213479816

namespace A373216

/-- `A160094(A007092(n+1))` -/
def P11096104143213479816.Spec : Prop :=
  ∀ n, P11096104143213479816.a n = A373216 (n + 1)

end A373216

/-!
# A373217: Expansion of Sum_{k>=0} x^(7^k) / (1 - x^(7^k)).

The programs for A373217, the canonical program `A373217.P505810784867854165` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373217 has offset 1).

The definition of A373217 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373217.P505810784867854165

`val(n+1, 7)+1`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373217

/-- `val(n+1, 7)+1` -/
def P505810784867854165.Spec : Prop :=
  ∀ n, (P505810784867854165.a n : ℤ) = A373217 (n + 1)

theorem P505810784867854165.correct : P505810784867854165.Spec := by
  intro n
  simp only [A373217, Nat.add_sub_cancel]

end A373217

/-! ## A373217.P7760522525502481097

`A214411(n+1)+1`
-/

namespace A373217.P7760522525502481097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214411 (n + 1) + 1

end

end A373217.P7760522525502481097

namespace A373217

/-- `A214411(n+1)+1` -/
def P7760522525502481097.Spec : Prop :=
  ∀ n, P7760522525502481097.a n = A373217 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7760522525502481097.correct : P7760522525502481097.Spec := by
  intro n
  simp only [A373217, Nat.add_sub_cancel, A373217.P7760522525502481097.a, A373217.P505810784867854165.a, A214411, A214411.P333833577955200913.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A373217

/-! ## A373217.P10132579536936936038

`-∑{d}[n+1, A008683(7*#)*A000005((n+1)/#)]`
-/

namespace A373217.P10132579536936936038
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ d ∈ Nat.divisors (f1 n), A008683 (7 * d) * A000005 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat)

end

end A373217.P10132579536936936038

namespace A373217

/-- `-∑{d}[n+1, A008683(7*#)*A000005((n+1)/#)]` -/
def P10132579536936936038.Spec : Prop :=
  ∀ n, P10132579536936936038.a n = A373217 (n + 1)

end A373217

/-! ## A373217.P5531448521398248657

`val(7*∑[(n-1)²], 7)`
-/

namespace A373217.P5531448521398248657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (7 * (∑ j ∈ Finset.range (n + 1), f1 j)).toNat 7

end

end A373217.P5531448521398248657

namespace A373217

/-- `val(7*∑[(n-1)²], 7)` -/
def P5531448521398248657.Spec : Prop :=
  ∀ n, (P5531448521398248657.a n : ℤ) = A373217 (n + 1)

end A373217

/-! ## A373217.P477121204296338089

`ceil(ratio[A303825(n)])`
-/

namespace A373217.P477121204296338089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303825 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(f1 (n + 1) : ℚ) / (f1 n : ℚ)⌉

end

end A373217.P477121204296338089

namespace A373217

/-- `ceil(ratio[A303825(n)])` -/
def P477121204296338089.Spec : Prop :=
  ∀ n, P477121204296338089.a n = A373217 (n + 1)

end A373217

/-! ## A373217.P9613515479795948894

`Δ[A054896(n)]+1`
-/

namespace A373217.P9613515479795948894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054896 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A373217.P9613515479795948894

namespace A373217

/-- `Δ[A054896(n)]+1` -/
def P9613515479795948894.Spec : Prop :=
  ∀ n, P9613515479795948894.a n = A373217 (n + 1)

end A373217

/-! ## A373217.P10353513221101995600

`A088842(n+1)%6`
-/

namespace A373217.P10353513221101995600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A088842 (n + 1)) 6

end

end A373217.P10353513221101995600

namespace A373217

/-- `A088842(n+1)%6` -/
def P10353513221101995600.Spec : Prop :=
  ∀ n, P10353513221101995600.a n = A373217 (n + 1)

end A373217

/-! ## A373217.P13898677349950269405

`A364224(n+1)/(n+1)`
-/

namespace A373217.P13898677349950269405
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A364224 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A373217.P13898677349950269405

namespace A373217

/-- `A364224(n+1)/(n+1)` -/
def P13898677349950269405.Spec : Prop :=
  ∀ n, P13898677349950269405.a n = (A373217 (n + 1) : ℚ)

end A373217

/-! ## A373217.P5958187220292101030

`A055457(A064989(n+1))`
-/

namespace A373217.P5958187220292101030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055457 (A064989 (n + 1)).toNat

end

end A373217.P5958187220292101030

namespace A373217

/-- `A055457(A064989(n+1))` -/
def P5958187220292101030.Spec : Prop :=
  ∀ n, P5958187220292101030.a n = A373217 (n + 1)

end A373217

/-! ## A373217.P12405925262124285283

`A000005(A268354(n+1))`
-/

namespace A373217.P12405925262124285283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A268354 (n + 1)).toNat

end

end A373217.P12405925262124285283

namespace A373217

/-- `A000005(A268354(n+1))` -/
def P12405925262124285283.Spec : Prop :=
  ∀ n, P12405925262124285283.a n = A373217 (n + 1)

end A373217

/-! ## A373217.P13339649629852919292

`A000377(A370182(n+1))`
-/

namespace A373217.P13339649629852919292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000377 (A370182 (n + 1)).toNat

end

end A373217.P13339649629852919292

namespace A373217

/-- `A000377(A370182(n+1))` -/
def P13339649629852919292.Spec : Prop :=
  ∀ n, P13339649629852919292.a n = A373217 (n + 1)

end A373217

/-! ## A373217.P3395596175925903971

`A051064(A319522(n+1))`
-/

namespace A373217.P3395596175925903971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051064 (A319522 (n + 1)).toNat

end

end A373217.P3395596175925903971

namespace A373217

/-- `A051064(A319522(n+1))` -/
def P3395596175925903971.Spec : Prop :=
  ∀ n, P3395596175925903971.a n = A373217 (n + 1)

end A373217

/-! ## A373217.P1887518302677520541

`∑{d}[n+1, A086299(#)*A162289((n+1)/#)]`
-/

namespace A373217.P1887518302677520541
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A086299 d * A162289 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A373217.P1887518302677520541

namespace A373217

/-- `∑{d}[n+1, A086299(#)*A162289((n+1)/#)]` -/
def P1887518302677520541.Spec : Prop :=
  ∀ n, P1887518302677520541.a n = A373217 (n + 1)

end A373217

/-! ## A373217.P1963597015819968912

`∑{d}[n+1, A023900(#)*A359099((n+1)/#)]`
-/

namespace A373217.P1963597015819968912
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A023900 d * A359099 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A373217.P1963597015819968912

namespace A373217

/-- `∑{d}[n+1, A023900(#)*A359099((n+1)/#)]` -/
def P1963597015819968912.Spec : Prop :=
  ∀ n, P1963597015819968912.a n = A373217 (n + 1)

end A373217

/-! ## A373217.P16646882684827076420

`∑{d}[n+1, A130054(#)*A359102((n+1)/#)]`
-/

namespace A373217.P16646882684827076420
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A130054 d * A359102 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A373217.P16646882684827076420

namespace A373217

/-- `∑{d}[n+1, A130054(#)*A359102((n+1)/#)]` -/
def P16646882684827076420.Spec : Prop :=
  ∀ n, P16646882684827076420.a n = A373217 (n + 1)

end A373217

/-! ## A373217.P17057602903761695449

`runs[A228298(n+1)]`
-/

namespace A373217.P17057602903761695449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228298 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373217.P17057602903761695449

namespace A373217

/-- `runs[A228298(n+1)]` -/
def P17057602903761695449.Spec : Prop :=
  ∀ n, (P17057602903761695449.a n : ℤ) = A373217 (n + 1)

end A373217

/-! ## A373217.P11087053665359452467

`runs[A020646(n+1)]`
-/

namespace A373217.P11087053665359452467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020646 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373217.P11087053665359452467

namespace A373217

/-- `runs[A020646(n+1)]` -/
def P11087053665359452467.Spec : Prop :=
  ∀ n, (P11087053665359452467.a n : ℤ) = A373217 (n + 1)

end A373217

/-! ## A373217.P5616565566042521146

`A160094(A007093(n+1))`
-/

namespace A373217.P5616565566042521146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160094 (A007093 (n + 1)).toNat

end

end A373217.P5616565566042521146

namespace A373217

/-- `A160094(A007093(n+1))` -/
def P5616565566042521146.Spec : Prop :=
  ∀ n, P5616565566042521146.a n = A373217 (n + 1)

end A373217

/-! ## A373217.P10846331862294982120

`runs[fp[A054896(n)]]`
-/

namespace A373217.P10846331862294982120
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054896 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373217.P10846331862294982120

namespace A373217

/-- `runs[fp[A054896(n)]]` -/
def P10846331862294982120.Spec : Prop :=
  ∀ n, (P10846331862294982120.a n : ℤ) = A373217 (n + 1)

end A373217

/-! ## A373217.P12023978782072437600

`A214411(A008596(n+1))`
-/

namespace A373217.P12023978782072437600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214411 (A008596 (n + 1)).toNat

end

end A373217.P12023978782072437600

namespace A373217

/-- `A214411(A008596(n+1))` -/
def P12023978782072437600.Spec : Prop :=
  ∀ n, P12023978782072437600.a n = A373217 (n + 1)

end A373217

/-!
# A373219: Expansion of Product_{i>=1, j>=0} (1 + x^(i * 5^j)).

The programs for A373219, there is no canonical definition to state claims against.
-/

/-! ## A373219.P7588353288282902708

`A128762(2*n)*A211970(A322865(2*n+1))`
-/

namespace A373219.P7588353288282902708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128762 (2 * n) * A211970 (A322865 (2 * n + 1)).toNat

end

end A373219.P7588353288282902708

/-! ## A373219.P6243288897023737223

`A128762(A004277(n))%A069802(A393565(n))`
-/

namespace A373219.P6243288897023737223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A128762 (A004277 n).toNat) (A069802 (A393565 n).toNat)

end

end A373219.P6243288897023737223

/-! ## A373219.P8010422538507803475

`A128762(A004277(n))%A069802(A373220(n))`
-/

namespace A373219.P8010422538507803475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A128762 (A004277 n).toNat) (A069802 (A373220 n).toNat)

end

end A373219.P8010422538507803475

/-! ## A373219.P11202198216987360677

`A128762(2*n)+A000122(A264244(n+1))`
-/

namespace A373219.P11202198216987360677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128762 (2 * n) + A000122 (A264244 (n + 1)).toNat

end

end A373219.P11202198216987360677

/-! ## A373219.P11645510070276973201

`A128762(2*n)+A010054(A128301(2*n+3))`
-/

namespace A373219.P11645510070276973201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128762 (2 * n) + A010054 (A128301 (2 * n + 3)).toNat

end

end A373219.P11645510070276973201

/-!
# A373220: Expansion of Product_{i>=1, j>=0} (1 + x^(i * 6^j)).

The programs for A373220, there is no canonical definition to state claims against.
-/

/-! ## A373220.P12361189797750474959

`ceil(root(A363162(2^(n+1)), 3))-1`
-/

namespace A373220.P12361189797750474959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A363162 (2 ^ (n + 1)) : ℝ) ^ (1 / (3 : ℝ))⌉ - 1

end

end A373220.P12361189797750474959

/-! ## A373220.P10795154035462629821

`A048766(A379152(n+1))`
-/

namespace A373220.P10795154035462629821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A379152 (n + 1)).toNat

end

end A373220.P10795154035462629821

/-! ## A373220.P14272011186265072814

`row(row(A000010(A390567(2*n))))`
-/

namespace A373220.P14272011186265072814
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (SequenceMachineLib.triRow (A000010 (A390567 (2 * n)).toNat).toNat)

end

end A373220.P14272011186265072814

/-!
# A373221: Expansion of Product_{i>=1, j>=0} (1 + x^(i * 7^j)).

The programs for A373221, there is no canonical definition to state claims against.
-/

/-! ## A373221.P15133712637834996950

`A356944(A266747(n))`
-/

namespace A373221.P15133712637834996950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356944 (A266747 n).toNat

end

end A373221.P15133712637834996950

/-! ## A373221.P14226916150031339988

`A048766(A001255(n))`
-/

namespace A373221.P14226916150031339988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A001255 n).toNat

end

end A373221.P14226916150031339988

/-! ## A373221.P11763059941034718798

`A290726(A077868(n))`
-/

namespace A373221.P11763059941034718798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290726 (A077868 n).toNat

end

end A373221.P11763059941034718798

/-!
# A373223: Gauss's triangle read by rows: T(n, k) = KP(n, k) * KP(k, n) where KP(n, k) = KroneckerSymbol(prime(n), prime(k)). (Law of Quadratic Reciprocity.)

The programs for A373223, there is no canonical definition to state claims against.
-/

/-! ## A373223.P9407007091354440644

`A056594(or(n, A122542(n))*A122542(n))`
-/

namespace A373223.P9407007091354440644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (Int.lor (n : ℤ) (A122542 n) * A122542 n).toNat

end

end A373223.P9407007091354440644

/-! ## A373223.P11764012592714954077

`A011586(A256068(n+2))`
-/

namespace A373223.P11764012592714954077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011586 (A256068 (n + 2)).toNat

end

end A373223.P11764012592714954077

/-! ## A373223.P17360657910343682324

`A305633(A309876(n)+A173920(n+1))`
-/

namespace A373223.P17360657910343682324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305633 (A309876 n + A173920 (n + 1)).toNat

end

end A373223.P17360657910343682324

/-! ## A373223.P12395570163954387955

`A011583(A291684(n+1)^A317952(3*n+1))`
-/

namespace A373223.P12395570163954387955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011583 (SequenceMachineLib.roundAway ((A291684 (n + 1) : ℚ) ^ (A317952 (3 * n + 1) : ℤ))).toNat

end

end A373223.P12395570163954387955

/-! ## A373223.P18432546556790197924

`A131795(A002260(n+2))^A114948(n)`
-/

namespace A373223.P18432546556790197924
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A131795 (A002260 (n + 2)).toNat : ℚ) ^ (A114948 n : ℤ)

end

end A373223.P18432546556790197924

/-!
# A373224: Row sums of A373223.

The programs for A373224, there is no canonical definition to state claims against.
-/

/-! ## A373224.P11680362403648409140

`n%A096367(A096393(n+3))`
-/

namespace A373224.P11680362403648409140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A096367 (A096393 (n + 3)).toNat)

end

end A373224.P11680362403648409140

/-! ## A373224.P9937291427119049808

`n%A269983(A163366(n+1))`
-/

namespace A373224.P9937291427119049808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A269983 (A163366 (n + 1)).toNat)

end

end A373224.P9937291427119049808

/-! ## A373224.P2838915818727685661

`and(n, A033999(A082749(n+1)))`
-/

namespace A373224.P2838915818727685661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (A033999 (A082749 (n + 1)).toNat)

end

end A373224.P2838915818727685661

/-! ## A373224.P6205143347445883238

`and(n, A125262(A282986(n)))`
-/

namespace A373224.P6205143347445883238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (A125262 (A282986 n).toNat)

end

end A373224.P6205143347445883238

/-! ## A373224.P9336710924430891002

`and(n, A062157(A174422(n+1)))`
-/

namespace A373224.P9336710924430891002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (A062157 (A174422 (n + 1)).toNat)

end

end A373224.P9336710924430891002

/-!
# A373225: Primes p = prime(k) such that 0 = Sum_{j=1..k} T(k, j) where T(n, k) = K(prime(n), prime(k)) * K(prime(k), prime(n)) and K is the Kronecker symbol.

The programs for A373225, there is no canonical definition to state claims against.
-/

/-! ## A373225.P10487245140490419995

`A000040(A373181(n+1))`
-/

namespace A373225.P10487245140490419995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A373181 (n + 1)).toNat

end

end A373225.P10487245140490419995

/-! ## A373225.P3697292133978521827

`A008578(A373181(n+1)+1)`
-/

namespace A373225.P3697292133978521827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A373181 (n + 1) + 1).toNat

end

end A373225.P3697292133978521827

/-! ## A373225.P2100621549184582181

`record[gcd(A000040(n+1), A373224(n+1))]`
-/

namespace A373225.P2100621549184582181
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000040 (n + 1)) (A373224 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373225.P2100621549184582181

/-! ## A373225.P4652134654110956961

`A373157(2*n+1)+A006093(A373181(n+1))`
-/

namespace A373225.P4652134654110956961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373157 (2 * n + 1) + A006093 (A373181 (n + 1)).toNat

end

end A373225.P4652134654110956961

/-!
# A373226: Number of points in a diagonal Vicsek fractal subset of an n X n square.

The programs for A373226, there is no canonical definition to state claims against.
-/

/-! ## A373226.P5867382706944099895

`∑[A185091(n+2)%A115084(n)]`
-/

namespace A373226.P5867382706944099895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A185091 (n + 2)) (A115084 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A373226.P5867382706944099895

/-! ## A373226.P34542648131938496

`∑[A185091(n+2)]-A300251(A014234(n+1))`
-/

namespace A373226.P34542648131938496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185091 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A300251 (A014234 (n + 1)).toNat

end

end A373226.P34542648131938496

/-! ## A373226.P551711590354586490

`∑[A185091(n+2)]-A300251(A002496(3*(n+1)))`
-/

namespace A373226.P551711590354586490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185091 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A300251 (A002496 (3 * (n + 1))).toNat

end

end A373226.P551711590354586490

/-! ## A373226.P17669095071467186272

`∑[A185091(n+2)-A292262(A026646(n))]`
-/

namespace A373226.P17669095071467186272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185091 (n + 2) - A292262 (A026646 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A373226.P17669095071467186272

/-! ## A373226.P604516149350284097

`eq[A156257(3*n+5), A165326(A000330(n))]`
-/

namespace A373226.P604516149350284097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156257 (3 * n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165326 (A000330 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373226.P604516149350284097

/-!
# A373227: Relative of Hofstadter Q-sequence: a(n) = n for 1 <= n <= 7; a(n) = a(n-a(n-1)) + a(n-a(n-2)) + a(n-a(n-3)) for n > 7.

The programs for A373227, the canonical program `A373227.P13229327708994041275` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373227 has offset 1).

The definition of A373227 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-a(n-1))+a(n-a(n-2))+a(n-a(n-3))` (program `A373227.P13229327708994041275`, by `A373227.P13229327708994041275.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A373227.P13229327708994041275

`a(n-a(n-1))+a(n-a(n-2))+a(n-a(n-3))` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=5, a(5)=6, a(6)=7`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373227

/-- `a(n-a(n-1))+a(n-a(n-2))+a(n-a(n-3))` -/
def P13229327708994041275.Spec : Prop :=
  ∀ n, (P13229327708994041275.a n : ℤ) = A373227 (n + 1)

theorem P13229327708994041275.correct : P13229327708994041275.Spec := by
  intro n
  simp only [A373227, Nat.add_sub_cancel]

end A373227

/-!
# A373228: Relative of Hofstadter Q-sequence: a(n) = n for 1 <= n <= 8; a(n) = a(n-a(n-1)) + a(n-a(n-2)) + a(n-a(n-3)) for n > 8.

The programs for A373228, the canonical program `A373228.P9022209766695877458` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373228 has offset 1).

The definition of A373228 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-a(n-1))+a(n-a(n-2))+a(n-a(n-3))` (program `A373228.P9022209766695877458`, by `A373228.P9022209766695877458.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A373228.P9022209766695877458

`a(n-a(n-1))+a(n-a(n-2))+a(n-a(n-3))` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=5, a(5)=6, a(6)=7, a(7)=8`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373228

/-- `a(n-a(n-1))+a(n-a(n-2))+a(n-a(n-3))` -/
def P9022209766695877458.Spec : Prop :=
  ∀ n, (P9022209766695877458.a n : ℤ) = A373228 (n + 1)

theorem P9022209766695877458.correct : P9022209766695877458.Spec := by
  intro n
  simp only [A373228, Nat.add_sub_cancel]

end A373228

/-!
# A373229: Relative of Hofstadter Q-sequence: a(n) = n for 1 <= n <= 9; a(n) = a(n-a(n-1)) + a(n-a(n-2)) + a(n-a(n-3)) for n > 9.

The programs for A373229, the canonical program `A373229.P10034199371690190762` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373229 has offset 1).

The definition of A373229 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-a(n-1))+a(n-a(n-2))+a(n-a(n-3))` (program `A373229.P10034199371690190762`, by `A373229.P10034199371690190762.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A373229.P10034199371690190762

`a(n-a(n-1))+a(n-a(n-2))+a(n-a(n-3))` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=5, a(5)=6, a(6)=7, a(7)=8, a(8)=9`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373229

/-- `a(n-a(n-1))+a(n-a(n-2))+a(n-a(n-3))` -/
def P10034199371690190762.Spec : Prop :=
  ∀ n, (P10034199371690190762.a n : ℤ) = A373229 (n + 1)

theorem P10034199371690190762.correct : P10034199371690190762.Spec := by
  intro n
  simp only [A373229, Nat.add_sub_cancel]

end A373229

/-!
# A373235: Relative of Hofstadter Q-sequence: a(n) = max(0, n+2087) for n <= 0; a(n) = a(n-a(n-1)) + a(n-a(n-2)) + a(n-a(n-3)) for n > 0.

The programs for A373235, there is no canonical definition to state claims against.
-/

/-! ## A373235.P4322934973414636539

`A005843(A373236(n+1))-A373237(n+1)`
-/

namespace A373235.P4322934973414636539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A373236 (n + 1)).toNat - A373237 (n + 1)

end

end A373235.P4322934973414636539

/-!
# A373236: Relative of Hofstadter Q-sequence: a(n) = max(0, n+3201) for n <= 0; a(n) = a(n-a(n-1)) + a(n-a(n-2)) + a(n-a(n-3)) for n > 0.

The programs for A373236, there is no canonical definition to state claims against.
-/

/-! ## A373236.P10518994813270963405

`A038572(A373235(n+1)+A373237(n+1))`
-/

namespace A373236.P10518994813270963405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038572 (A373235 (n + 1) + A373237 (n + 1)).toNat

end

end A373236.P10518994813270963405

/-! ## A373236.P3404198039749559284

`A004526(A373237(n+1)+A373235(n+1))`
-/

namespace A373236.P3404198039749559284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A373237 (n + 1) + A373235 (n + 1)).toNat

end

end A373236.P3404198039749559284

/-! ## A373236.P12070699183961976496

`A110654(A373237(n+1)+A373235(n+1))`
-/

namespace A373236.P12070699183961976496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A373237 (n + 1) + A373235 (n + 1)).toNat

end

end A373236.P12070699183961976496

/-! ## A373236.P11538411962901158282

`A289439(A373237(n+1)+A373235(n+1))`
-/

namespace A373236.P11538411962901158282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289439 (A373237 (n + 1) + A373235 (n + 1)).toNat

end

end A373236.P11538411962901158282

/-! ## A373236.P2479238336149319743

`A278539(A373237(n+1)+A373235(n+1))-1`
-/

namespace A373236.P2479238336149319743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278539 (A373237 (n + 1) + A373235 (n + 1)).toNat - 1

end

end A373236.P2479238336149319743

/-!
# A373237: Relative of Hofstadter Q-sequence: a(n) = max(0, n+4315) for n <= 0; a(n) = a(n-a(n-1)) + a(n-a(n-2)) + a(n-a(n-3)) for n > 0.

The programs for A373237, there is no canonical definition to state claims against.
-/

/-! ## A373237.P4478229572147675100

`A005843(A373236(n+1))-A373235(n+1)`
-/

namespace A373237.P4478229572147675100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A373236 (n + 1)).toNat - A373235 (n + 1)

end

end A373237.P4478229572147675100

/-!
# A373241: T(n,k) is the difference between the number of different parts and the number of different multiplicities in the k-th partition of n in graded reverse lexicographic ordering (A080577).

The programs for A373241, there is no canonical definition to state claims against.
-/

/-! ## A373241.P10240715553966362031

`A115623(n+1)-A373269(n+1)`
-/

namespace A373241.P10240715553966362031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115623 (n + 1) - A373269 (n + 1)

end

end A373241.P10240715553966362031

/-! ## A373241.P18278498477996013483

`A086011(A002144(n+1)*A208510(n+1))`
-/

namespace A373241.P18278498477996013483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086011 (A002144 (n + 1) * A208510 (n + 1)).toNat

end

end A373241.P18278498477996013483

/-! ## A373241.P11516525821241001897

`A262900(A322762(n+1))`
-/

namespace A373241.P11516525821241001897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262900 (A322762 (n + 1)).toNat

end

end A373241.P11516525821241001897

/-!
# A373242: T(n,k) is the sum for all integer partitions of n of length k of the difference between the number of different parts and the number of different multiplicities.

The programs for A373242, there is no canonical definition to state claims against.
-/

/-! ## A373242.P1224541540179035413

`A092905(n)-A373270(n+1)`
-/

namespace A373242.P1224541540179035413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092905 n - A373270 (n + 1)

end

end A373242.P1224541540179035413

/-! ## A373242.P8360347619061266594

`A296167(n+1)%A168242(n)`
-/

namespace A373242.P8360347619061266594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A296167 (n + 1)) (A168242 n)

end

end A373242.P8360347619061266594

/-! ## A373242.P4740329760702727061

`A296167(n+1)%A155971(n)`
-/

namespace A373242.P4740329760702727061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A296167 (n + 1)) (A155971 n)

end

end A373242.P4740329760702727061

/-! ## A373242.P1950264633846828451

`and(A001221(A022170(n)), A072264(n))`
-/

namespace A373242.P1950264633846828451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001221 (A022170 n).toNat) (A072264 n)

end

end A373242.P1950264633846828451

/-! ## A373242.P11622220410963356133

`and(A386923(A096665(3*n+5)), A398270(n+1))`
-/

namespace A373242.P11622220410963356133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A386923 (A096665 (3 * n + 5)).toNat) (A398270 (n + 1))

end

end A373242.P11622220410963356133

/-!
# A373243: a(n) = sum for all integer partitions of n of the difference between number of different parts and number of different multiplicities.

The programs for A373243, there is no canonical definition to state claims against.
-/

/-! ## A373243.P14402363422597303520

`A000070(n)-A373271(n+1)`
-/

namespace A373243.P14402363422597303520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000070 n - A373271 (n + 1)

end

end A373243.P14402363422597303520

/-! ## A373243.P18220843354580445998

`∑[A000041(n)]-A373271(n+1)`
-/

namespace A373243.P18220843354580445998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A373271 (n + 1)

end

end A373243.P18220843354580445998

/-! ## A373243.P8978202007227556882

`∑[∑[A002865(n)]]-A373271(n+1)`
-/

namespace A373243.P8978202007227556882
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A373271 (n + 1)

end

end A373243.P8978202007227556882

/-! ## A373243.P15889059464468041344

`A373242(∑[A017185(n)])`
-/

namespace A373243.P15889059464468041344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017185 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373242 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A373243.P15889059464468041344

/-!
# A373244: T(n,k) = number of integer partitions of n into k parts for which the number of distinct parts is equal to the number of distinct multiplicities.

The programs for A373244, there is no canonical definition to state claims against.
-/

/-! ## A373244.P17805886929622086414

`and(A002654(A001248(n+1)), A022818(n+1))`
-/

namespace A373244.P17805886929622086414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A002654 (A001248 (n + 1)).toNat) (A022818 (n + 1))

end

end A373244.P17805886929622086414

/-! ## A373244.P17320157717914762561

`gcd(A003285(A288972(n)), A333467(n))`
-/

namespace A373244.P17320157717914762561
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003285 (A288972 n).toNat) (A333467 n)

end

end A373244.P17320157717914762561

/-!
# A373245: Binomial transform of A135318.

The programs for A373245, the canonical program `A373245.P12999637739843625158` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373245 has offset 0).

The definition of A373245 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373245.P12999637739843625158

`ogf((1-2x+x^2+x^3)/(1-4x+5x^2-2x^3-2x^4))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373245

/-- `ogf((1-2x+x^2+x^3)/(1-4x+5x^2-2x^3-2x^4))` -/
def P12999637739843625158.Spec : Prop :=
  ∀ n, P12999637739843625158.a n = A373245 n

theorem P12999637739843625158.correct : P12999637739843625158.Spec := by
  intro n
  simp only [A373245]

end A373245

/-! ## A373245.P9496879938608800847

`A114203(n+1)/2`
-/

namespace A373245.P9496879938608800847
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A114203 (n + 1) : ℚ) / 2

end

end A373245.P9496879938608800847

namespace A373245

/-- `A114203(n+1)/2` -/
def P9496879938608800847.Spec : Prop :=
  ∀ n, P9496879938608800847.a n = (A373245 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P9496879938608800847.correct : P9496879938608800847.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A373245, Nat.add_sub_cancel, A373245.P9496879938608800847.a, A373245.P12999637739843625158.a, A114203, A114203.P17904306399853117387.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -2, 1, 1] [1, -4, 5, -2, -2] [1] [1, -4, 5, -2, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A373245

/-! ## A373245.P14939902445533042353

`∑{#}[n, C(n, #)*A135318(#)]`
-/

namespace A373245.P14939902445533042353
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A135318 k

end

end A373245.P14939902445533042353

namespace A373245

/-- `∑{#}[n, C(n, #)*A135318(#)]` -/
def P14939902445533042353.Spec : Prop :=
  ∀ n, P14939902445533042353.a n = A373245 n

end A373245

/-! ## A373245.P9942881527042378515

`∑[A001333(n)]-A101892(n)`
-/

namespace A373245.P9942881527042378515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A101892 n

end

end A373245.P9942881527042378515

namespace A373245

/-- `∑[A001333(n)]-A101892(n)` -/
def P9942881527042378515.Spec : Prop :=
  ∀ n, P9942881527042378515.a n = A373245 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P9942881527042378515.correct : P9942881527042378515.Spec := by
  sequence_tactic Tactics.window7_closers_references [A373245] [A373245.P9942881527042378515.f1, A373245.P9942881527042378515.a, A373245.P12999637739843625158.a] [A001333, A001333.P7655660048620087713.a, A101892, A101892.P15812653183657537113.a]

end A373245

/-! ## A373245.P17616155790176933520

`A373358(n+1)+A146559(n)`
-/

namespace A373245.P17616155790176933520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373358 (n + 1) + A146559 n

end

end A373245.P17616155790176933520

namespace A373245

/-- `A373358(n+1)+A146559(n)` -/
def P17616155790176933520.Spec : Prop :=
  ∀ n, P17616155790176933520.a n = A373245 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17616155790176933520.correct : P17616155790176933520.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A373245, Nat.add_sub_cancel, A373245.P17616155790176933520.a, A373245.P12999637739843625158.a, A146559, A146559.P10823798363315330489.a, A373358, A373358.P11543098806142221436.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -2, 1, 1] [1, -4, 5, -2, -2] [1] [1, -4, 5, -2, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1] [1, -2, 2] [1, -2, -1] [1, -4, 5, -2, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A373245

/-! ## A373245.P436694020298934686

`A373358(n+1)+A217988(n)-A218009(n)`
-/

namespace A373245.P436694020298934686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373358 (n + 1) + (A217988 n - A218009 n)

end

end A373245.P436694020298934686

namespace A373245

/-- `A373358(n+1)+A217988(n)-A218009(n)` -/
def P436694020298934686.Spec : Prop :=
  ∀ n, P436694020298934686.a n = A373245 n

/-- Found by the tactic `common_recurrence`. -/
theorem P436694020298934686.correct : P436694020298934686.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A373245, Nat.add_sub_cancel, A373245.P436694020298934686.a, A373245.P12999637739843625158.a, A217988, A217988.P7324729420100477941.a, A218009, A218009.P8430775011455681326.a, A373358, A373358.P11543098806142221436.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 10 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1, -2, 1, 1] [1, -4, 5, -2, -2] [1, -6, 14, -16, 8] [1, -10, 43, -104, 152, -128, 44, 16, -16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 11 - 1 = m + 10 by omega, show m + 10 < m + 11 by omega, show m + 11 - 2 = m + 9 by omega, show m + 9 < m + 11 by omega, show m + 11 - 3 = m + 8 by omega, show m + 8 < m + 11 by omega, show m + 11 - 4 = m + 7 by omega, show m + 7 < m + 11 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A373245

/-! ## A373245.P11064955766714621769

`A009545(n+1)+A373358(n+1)-A009545(n)`
-/

namespace A373245.P11064955766714621769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009545 (n + 1) + (A373358 (n + 1) - A009545 n)

end

end A373245.P11064955766714621769

namespace A373245

/-- `A009545(n+1)+A373358(n+1)-A009545(n)` -/
def P11064955766714621769.Spec : Prop :=
  ∀ n, P11064955766714621769.a n = A373245 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11064955766714621769.correct : P11064955766714621769.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A373245, Nat.add_sub_cancel, A373245.P11064955766714621769.a, A373245.P12999637739843625158.a, A009545, A009545.P3649878572304201088.a, A373358, A373358.P11543098806142221436.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -2, 1, 1] [1, -4, 5, -2, -2] [1] [1, -4, 5, -2, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A373245

/-!
# A373246: Greatest common divisor of n and its prime shadow: a(n) = gcd(n, A181819(n)).

The programs for A373246, the canonical program `A373246.P16217908372987962355` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373246 has offset 1).

The definition of A373246 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373246.P16217908372987962355

`gcd(n+1, A181819(n+1))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A373246

/-- `gcd(n+1, A181819(n+1))` -/
def P16217908372987962355.Spec : Prop :=
  ∀ n, (P16217908372987962355.a n : ℤ) = A373246 (n + 1)

theorem P16217908372987962355.correct : P16217908372987962355.Spec := by
  intro n
  simp only [A373246, Nat.add_sub_cancel]

end A373246

/-! ## A373246.P9489655022344269957

`A181819(n+1)/A373249(n+1)`
-/

namespace A373246.P9489655022344269957
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A181819 (n + 1) : ℚ) / (A373249 (n + 1) : ℚ)

end

end A373246.P9489655022344269957

namespace A373246

/-- `A181819(n+1)/A373249(n+1)` -/
def P9489655022344269957.Spec : Prop :=
  ∀ n, P9489655022344269957.a n = (A373246 (n + 1) : ℚ)

end A373246

/-! ## A373246.P4514488680662342474

`gcd(1+n, ∏{e}[n+1, A000040(#)])`
-/

namespace A373246.P4514488680662342474
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 + n : ℤ) (∏ p ∈ Nat.primeFactors (f1 n), A000040 (Nat.factorization (f1 n) p))

end

end A373246.P4514488680662342474

namespace A373246

/-- `gcd(1+n, ∏{e}[n+1, A000040(#)])` -/
def P4514488680662342474.Spec : Prop :=
  ∀ n, (P4514488680662342474.a n : ℤ) = A373246 (n + 1)

end A373246

/-! ## A373246.P14284310601395904199

`gcd(A181819(1+n), A131738(n))`
-/

namespace A373246.P14284310601395904199
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A181819 (1 + n)) (A131738 n)

end

end A373246.P14284310601395904199

namespace A373246

/-- `gcd(A181819(1+n), A131738(n))` -/
def P14284310601395904199.Spec : Prop :=
  ∀ n, (P14284310601395904199.a n : ℤ) = A373246 (n + 1)

end A373246

/-! ## A373246.P12444404486828133281

`∏{e}[n+1, A054403(#)]/A373249(n+1)`
-/

namespace A373246.P12444404486828133281
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), A054403 (Nat.factorization (f1 n) p) : ℤ) : ℚ) / (A373249 (n + 1) : ℚ)

end

end A373246.P12444404486828133281

namespace A373246

/-- `∏{e}[n+1, A054403(#)]/A373249(n+1)` -/
def P12444404486828133281.Spec : Prop :=
  ∀ n, P12444404486828133281.a n = (A373246 (n + 1) : ℚ)

end A373246

/-! ## A373246.P1656851611829902468

`∏{e}[n+1, A216886(#)]/A373249(n+1)`
-/

namespace A373246.P1656851611829902468
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), A216886 (Nat.factorization (f1 n) p) : ℤ) : ℚ) / (A373249 (n + 1) : ℚ)

end

end A373246.P1656851611829902468

namespace A373246

/-- `∏{e}[n+1, A216886(#)]/A373249(n+1)` -/
def P1656851611829902468.Spec : Prop :=
  ∀ n, P1656851611829902468.a n = (A373246 (n + 1) : ℚ)

end A373246

/-! ## A373246.P10533383601528834443

`gcd(∏{e}[n+1, A049561(#)], A256017(n+1))`
-/

namespace A373246.P10533383601528834443
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (∏ p ∈ Nat.primeFactors (f1 n), A049561 (Nat.factorization (f1 n) p)) (A256017 (n + 1))

end

end A373246.P10533383601528834443

namespace A373246

/-- `gcd(∏{e}[n+1, A049561(#)], A256017(n+1))` -/
def P10533383601528834443.Spec : Prop :=
  ∀ n, (P10533383601528834443.a n : ℤ) = A373246 (n + 1)

end A373246

/-! ## A373246.P2772170419289839874

`∏{e}[n+1, A006530(A040976(#)+2)]/A373249(n+1)`
-/

namespace A373246.P2772170419289839874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), A006530 (A040976 (Nat.factorization (f1 n) p) + 2).toNat : ℤ) : ℚ) / (A373249 (n + 1) : ℚ)

end

end A373246.P2772170419289839874

namespace A373246

/-- `∏{e}[n+1, A006530(A040976(#)+2)]/A373249(n+1)` -/
def P2772170419289839874.Spec : Prop :=
  ∀ n, P2772170419289839874.a n = (A373246 (n + 1) : ℚ)

end A373246

/-!
# A373247: a(n) = n mod A181819(n), where A181819(n) is the prime shadow of n.

The programs for A373247, the canonical program `A373247.P347523656248866741` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373247 has offset 1).

The definition of A373247 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373247.P347523656248866741

`(n+1)%A181819(n+1)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A373247

/-- `(n+1)%A181819(n+1)` -/
def P347523656248866741.Spec : Prop :=
  ∀ n, P347523656248866741.a n = A373247 (n + 1)

theorem P347523656248866741.correct : P347523656248866741.Spec := by
  intro n
  simp only [A373247, Nat.add_sub_cancel]

end A373247

/-! ## A373247.P4453294242731696763

`(1+n)%∏{e}[1+n, A000040(#)]`
-/

namespace A373247.P4453294242731696763
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (1 + n : ℤ) (∏ p ∈ Nat.primeFactors (f1 n), A000040 (Nat.factorization (f1 n) p))

end

end A373247.P4453294242731696763

namespace A373247

/-- `(1+n)%∏{e}[1+n, A000040(#)]` -/
def P4453294242731696763.Spec : Prop :=
  ∀ n, P4453294242731696763.a n = A373247 (n + 1)

end A373247

/-! ## A373247.P5909480252522433905

`C(n+1, n)%∏{e}[n+1, A109611(#)]`
-/

namespace A373247.P5909480252522433905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Nat.choose (n + 1) n : ℤ) (∏ p ∈ Nat.primeFactors (f1 n), A109611 (Nat.factorization (f1 n) p))

end

end A373247.P5909480252522433905

namespace A373247

/-- `C(n+1, n)%∏{e}[n+1, A109611(#)]` -/
def P5909480252522433905.Spec : Prop :=
  ∀ n, P5909480252522433905.a n = A373247 (n + 1)

end A373247

/-! ## A373247.P455484846487142547

`A000027(n+1)%∏{e}[n+1, A095320(#)]`
-/

namespace A373247.P455484846487142547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000027 (n + 1)) (∏ p ∈ Nat.primeFactors (f1 n), A095320 (Nat.factorization (f1 n) p))

end

end A373247.P455484846487142547

namespace A373247

/-- `A000027(n+1)%∏{e}[n+1, A095320(#)]` -/
def P455484846487142547.Spec : Prop :=
  ∀ n, P455484846487142547.a n = A373247 (n + 1)

end A373247

/-! ## A373247.P7764111400382384579

`sqrt(A000290(n+1))%∏{e}[n+1, A030291(#)]`
-/

namespace A373247.P7764111400382384579
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (Real.sqrt (A000290 (n + 1) : ℝ))) (∏ p ∈ Nat.primeFactors (f1 n), A030291 (Nat.factorization (f1 n) p))

end

end A373247.P7764111400382384579

namespace A373247

/-- `sqrt(A000290(n+1))%∏{e}[n+1, A030291(#)]` -/
def P7764111400382384579.Spec : Prop :=
  ∀ n, P7764111400382384579.a n = A373247 (n + 1)

end A373247

/-! ## A373247.P5346938941295593165

`A004526(2*n+3)%∏{e}[n+1, A030291(#)]`
-/

namespace A373247.P5346938941295593165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004526 (2 * n + 3)) (∏ p ∈ Nat.primeFactors (f1 n), A030291 (Nat.factorization (f1 n) p))

end

end A373247.P5346938941295593165

namespace A373247

/-- `A004526(2*n+3)%∏{e}[n+1, A030291(#)]` -/
def P5346938941295593165.Spec : Prop :=
  ∀ n, P5346938941295593165.a n = A373247 (n + 1)

end A373247

/-! ## A373247.P13899355687960989851

`A065033(2*(n+1))%A353394(A000040(n+1))`
-/

namespace A373247.P13899355687960989851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065033 (2 * (n + 1))) (A353394 (A000040 (n + 1)).toNat)

end

end A373247.P13899355687960989851

namespace A373247

/-- `A065033(2*(n+1))%A353394(A000040(n+1))` -/
def P13899355687960989851.Spec : Prop :=
  ∀ n, P13899355687960989851.a n = A373247 (n + 1)

end A373247

/-!
# A373248: Lexicographically earliest infinite sequence such that a(i) = a(j) => gcd(i,A181819(i)) = gcd(j,A181819(j)) and gcd(i,A276086(i)) = gcd(j,A276086(j)), for all i, j >= 1, where A181819 is the prime shadow of n, and A276086 is the primorial base exp-function.

The programs for A373248, there is no canonical definition to state claims against.
-/

/-! ## A373248.P8393095512533385265

`A135010(A055010(n)+A038566(n+1))`
-/

namespace A373248.P8393095512533385265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135010 (A055010 n + A038566 (n + 1)).toNat

end

end A373248.P8393095512533385265

/-! ## A373248.P2461517286074392939

`A051903(A377857(n)+A028982(n+2))`
-/

namespace A373248.P2461517286074392939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (A377857 n + A028982 (n + 2)).toNat

end

end A373248.P2461517286074392939

/-! ## A373248.P12583403472517400633

`gcd(A065855(n+1), A113881(A240893(3*n+1)))`
-/

namespace A373248.P12583403472517400633
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A065855 (n + 1)) (A113881 (A240893 (3 * n + 1)).toNat)

end

end A373248.P12583403472517400633

/-!
# A373249: a(n) = A181819(n) / gcd(n, A181819(n)), where A181819(n) is the prime shadow of n.

The programs for A373249, the canonical program `A373249.P6478375395125739437` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373249 has offset 1).

The definition of A373249 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373249.P6478375395125739437

`A181819(n+1)/A373246(n+1)`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A373249

/-- `A181819(n+1)/A373246(n+1)` -/
def P6478375395125739437.Spec : Prop :=
  ∀ n, P6478375395125739437.a n = (A373249 (n + 1) : ℚ)

end A373249

/-! ## A373249.P220874624752340458

`A181819(n+1)/gcd(n+1, A181819(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A373249.P220874624752340458
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A181819 (n + 1) : ℚ) / (Int.gcd (n + 1 : ℤ) (A181819 (n + 1)) : ℚ)

end

end A373249.P220874624752340458

namespace A373249

/-- `A181819(n+1)/gcd(n+1, A181819(n+1))` -/
def P220874624752340458.Spec : Prop :=
  ∀ n, P220874624752340458.a n = (A373249 (n + 1) : ℚ)

end A373249

/-! ## A373249.P12534603782469148734

`lcm(n+1, A181819(n+1))/(n+1)`
-/

namespace A373249.P12534603782469148734
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (n + 1 : ℤ) (A181819 (n + 1)) : ℚ) / (n + 1 : ℚ)

end

end A373249.P12534603782469148734

namespace A373249

/-- `lcm(n+1, A181819(n+1))/(n+1)` -/
def P12534603782469148734.Spec : Prop :=
  ∀ n, P12534603782469148734.a n = (A373249 (n + 1) : ℚ)

end A373249

/-! ## A373249.P6825112893393084919

`∏{e}[n+1, A054403(#)]/A373246(n+1)`
-/

namespace A373249.P6825112893393084919
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), A054403 (Nat.factorization (f1 n) p) : ℤ) : ℚ) / (A373246 (n + 1) : ℚ)

end

end A373249.P6825112893393084919

namespace A373249

/-- `∏{e}[n+1, A054403(#)]/A373246(n+1)` -/
def P6825112893393084919.Spec : Prop :=
  ∀ n, P6825112893393084919.a n = (A373249 (n + 1) : ℚ)

end A373249

/-! ## A373249.P579952479399880397

`∏{e}[n+1, A061022(#)]/A373246(n+1)`
-/

namespace A373249.P579952479399880397
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), A061022 (Nat.factorization (f1 n) p) : ℤ) : ℚ) / (A373246 (n + 1) : ℚ)

end

end A373249.P579952479399880397

namespace A373249

/-- `∏{e}[n+1, A061022(#)]/A373246(n+1)` -/
def P579952479399880397.Spec : Prop :=
  ∀ n, P579952479399880397.a n = (A373249 (n + 1) : ℚ)

end A373249

/-! ## A373249.P11645979571331724186

`∏{e}[n+1, A216886(#)]/A373246(n+1)`
-/

namespace A373249.P11645979571331724186
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), A216886 (Nat.factorization (f1 n) p) : ℤ) : ℚ) / (A373246 (n + 1) : ℚ)

end

end A373249.P11645979571331724186

namespace A373249

/-- `∏{e}[n+1, A216886(#)]/A373246(n+1)` -/
def P11645979571331724186.Spec : Prop :=
  ∀ n, P11645979571331724186.a n = (A373249 (n + 1) : ℚ)

end A373249

/-! ## A373249.P12829123839404852575

`∏{e}[n+1, A219697(#)]/A373246(n+1)`
-/

namespace A373249.P12829123839404852575
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), A219697 (Nat.factorization (f1 n) p) : ℤ) : ℚ) / (A373246 (n + 1) : ℚ)

end

end A373249.P12829123839404852575

namespace A373249

/-- `∏{e}[n+1, A219697(#)]/A373246(n+1)` -/
def P12829123839404852575.Spec : Prop :=
  ∀ n, P12829123839404852575.a n = (A373249 (n + 1) : ℚ)

end A373249

/-! ## A373249.P15914678322928658959

`A181820(A101296(n+1))/A373246(n+1)`
-/

namespace A373249.P15914678322928658959
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A181820 (A101296 (n + 1)).toNat : ℚ) / (A373246 (n + 1) : ℚ)

end

end A373249.P15914678322928658959

namespace A373249

/-- `A181820(A101296(n+1))/A373246(n+1)` -/
def P15914678322928658959.Spec : Prop :=
  ∀ n, P15914678322928658959.a n = (A373249 (n + 1) : ℚ)

end A373249

/-! ## A373249.P902917441992760453

`∏{e}[n+1, A006530(A040976(#)+2)]/A373246(n+1)`
-/

namespace A373249.P902917441992760453
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), A006530 (A040976 (Nat.factorization (f1 n) p) + 2).toNat : ℤ) : ℚ) / (A373246 (n + 1) : ℚ)

end

end A373249.P902917441992760453

namespace A373249

/-- `∏{e}[n+1, A006530(A040976(#)+2)]/A373246(n+1)` -/
def P902917441992760453.Spec : Prop :=
  ∀ n, P902917441992760453.a n = (A373249 (n + 1) : ℚ)

end A373249

/-!
# A373250: Lexicographically earliest infinite sequence such that a(i) = a(j) => A181819(i) = A181819(j) and i mod A181819(i) = j mod A181819(j), for all i, j >= 1, where A181819 is the prime shadow of n.

The programs for A373250, there is no canonical definition to state claims against.
-/

/-! ## A373250.P17328034784884815808

`A319337(n+1)%A212074(n+1)`
-/

namespace A373250.P17328034784884815808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A319337 (n + 1)) (A212074 (n + 1))

end

end A373250.P17328034784884815808

/-! ## A373250.P17657515457150869587

`A319337(n+1)+A000038(A000032(n))`
-/

namespace A373250.P17657515457150869587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319337 (n + 1) + A000038 (A000032 n).toNat

end

end A373250.P17657515457150869587

/-! ## A373250.P14246592781933263882

`A319337(n+1)%A000203(A022390(n))`
-/

namespace A373250.P14246592781933263882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A319337 (n + 1)) (A000203 (A022390 n).toNat)

end

end A373250.P14246592781933263882

/-! ## A373250.P17933084386891435175

`A319337(n+1)+A010051(A038482(n+1))`
-/

namespace A373250.P17933084386891435175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319337 (n + 1) + A010051 (A038482 (n + 1)).toNat

end

end A373250.P17933084386891435175

/-! ## A373250.P3251872910024241142

`A319337(n+1)+A000038(A086380(n+1))`
-/

namespace A373250.P3251872910024241142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319337 (n + 1) + A000038 (A086380 (n + 1)).toNat

end

end A373250.P3251872910024241142

/-!
# A373252: a(n) = 1 if the exponent of 2 in their canonical prime factorization is equal to the maximal exponent, otherwise 0.

The programs for A373252, the canonical program `A373252.P9470127234478522396` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373252 has offset 1).

The definition of A373252 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373252.P9470127234478522396

`n%(1+a(floor(n/∏{p}[1+n, #])))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373252

/-- `n%(1+a(floor(n/∏{p}[1+n, #])))` -/
def P9470127234478522396.Spec : Prop :=
  ∀ n, (P9470127234478522396.a n : ℤ) = A373252 (n + 1)

theorem P9470127234478522396.correct : P9470127234478522396.Spec := by
  intro n
  simp only [A373252, Nat.add_sub_cancel]

end A373252

/-! ## A373252.P3666037215370815093

`and(a((n+1)/∏{p}[n+1, #]-1), n)` with `a(0)=1`
-/

namespace A373252.P3666037215370815093
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.land (a (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) - 1)).toNat) n

end

end A373252.P3666037215370815093

namespace A373252

/-- `and(a((n+1)/∏{p}[n+1, #]-1), n)` -/
def P3666037215370815093.Spec : Prop :=
  ∀ n, (P3666037215370815093.a n : ℤ) = A373252 (n + 1)

end A373252

/-! ## A373252.P2561701415368407641

`n²%(a((n+1)/∏{p}[n+1, #]-1)+1)` with `a(0)=1`
-/

namespace A373252.P2561701415368407641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  n ^ 2 % (a (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) - 1)).toNat + 1)

end

end A373252.P2561701415368407641

namespace A373252

/-- `n²%(a((n+1)/∏{p}[n+1, #]-1)+1)` -/
def P2561701415368407641.Spec : Prop :=
  ∀ n, (P2561701415368407641.a n : ℤ) = A373252 (n + 1)

end A373252

/-! ## A373252.P17052584292431625747

`Δ[fp[A360015(n+1)]]`
-/

namespace A373252.P17052584292431625747
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360015 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373252.P17052584292431625747

namespace A373252

/-- `Δ[fp[A360015(n+1)]]` -/
def P17052584292431625747.Spec : Prop :=
  ∀ n, P17052584292431625747.a n = A373252 (n + 1)

end A373252

/-! ## A373252.P17235817756203035294

`char[A360015(1+n)-1]`
-/

namespace A373252.P17235817756203035294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360015 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A373252.P17235817756203035294

namespace A373252

/-- `char[A360015(1+n)-1]` -/
def P17235817756203035294.Spec : Prop :=
  ∀ n, (P17235817756203035294.a n : ℤ) = A373252 (n + 1)

end A373252

/-! ## A373252.P12806151101828093728

`C(val(n+1, 2), A051903(n+1))`
-/

namespace A373252.P12806151101828093728
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.valuation (n + 1) 2) (A051903 (n + 1)).toNat

end

end A373252.P12806151101828093728

namespace A373252

/-- `C(val(n+1, 2), A051903(n+1))` -/
def P12806151101828093728.Spec : Prop :=
  ∀ n, (P12806151101828093728.a n : ℤ) = A373252 (n + 1)

end A373252

/-! ## A373252.P12990971006259351680

`and(n, a(A003557(n+1)-1))` with `a(0)=1`
-/

namespace A373252.P12990971006259351680
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.land n (a (A003557 (n + 1) - 1).toNat)

end

end A373252.P12990971006259351680

namespace A373252

/-- `and(n, a(A003557(n+1)-1))` -/
def P12990971006259351680.Spec : Prop :=
  ∀ n, (P12990971006259351680.a n : ℤ) = A373252 (n + 1)

end A373252

/-! ## A373252.P5544420038402784181

`A135528(A261969(n+1))`
-/

namespace A373252.P5544420038402784181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135528 (A261969 (n + 1)).toNat

end

end A373252.P5544420038402784181

namespace A373252

/-- `A135528(A261969(n+1))` -/
def P5544420038402784181.Spec : Prop :=
  ∀ n, P5544420038402784181.a n = A373252 (n + 1)

end A373252

/-! ## A373252.P8645734104575097028

`A322585(A097272(n+1))`
-/

namespace A373252.P8645734104575097028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322585 (A097272 (n + 1)).toNat

end

end A373252.P8645734104575097028

namespace A373252

/-- `A322585(A097272(n+1))` -/
def P8645734104575097028.Spec : Prop :=
  ∀ n, P8645734104575097028.a n = A373252 (n + 1)

end A373252

/-! ## A373252.P1951384477124607391

`A375040(n+1)-A051903(n+1)`
-/

namespace A373252.P1951384477124607391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375040 (n + 1) - A051903 (n + 1)

end

end A373252.P1951384477124607391

namespace A373252

/-- `A375040(n+1)-A051903(n+1)` -/
def P1951384477124607391.Spec : Prop :=
  ∀ n, P1951384477124607391.a n = A373252 (n + 1)

end A373252

/-! ## A373252.P11202382071685181868

`A051903(2*(n+1))-A051903(n+1)`
-/

namespace A373252.P11202382071685181868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (2 * (n + 1)) - A051903 (n + 1)

end

end A373252.P11202382071685181868

namespace A373252

/-- `A051903(2*(n+1))-A051903(n+1)` -/
def P11202382071685181868.Spec : Prop :=
  ∀ n, P11202382071685181868.a n = A373252 (n + 1)

end A373252

/-! ## A373252.P339026595408844264

`A384655(2*(n+1))%2`
-/

namespace A373252.P339026595408844264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A384655 (2 * (n + 1))) 2

end

end A373252.P339026595408844264

namespace A373252

/-- `A384655(2*(n+1))%2` -/
def P339026595408844264.Spec : Prop :=
  ∀ n, P339026595408844264.a n = A373252 (n + 1)

end A373252

/-! ## A373252.P1824467020174559745

`A385133(2*(n+1))%2`
-/

namespace A373252.P1824467020174559745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A385133 (2 * (n + 1))) 2

end

end A373252.P1824467020174559745

namespace A373252

/-- `A385133(2*(n+1))%2` -/
def P1824467020174559745.Spec : Prop :=
  ∀ n, P1824467020174559745.a n = A373252 (n + 1)

end A373252

/-! ## A373252.P612363721893008117

`and(1, A384655(2*n+2))`
-/

namespace A373252.P612363721893008117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A384655 (2 * n + 2))

end

end A373252.P612363721893008117

namespace A373252

/-- `and(1, A384655(2*n+2))` -/
def P612363721893008117.Spec : Prop :=
  ∀ n, P612363721893008117.a n = A373252 (n + 1)

end A373252

/-! ## A373252.P11412543928907354954

`A000007(A261969(2*(n+1))-2)`
-/

namespace A373252.P11412543928907354954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A261969 (2 * (n + 1)) - 2).toNat

end

end A373252.P11412543928907354954

namespace A373252

/-- `A000007(A261969(2*(n+1))-2)` -/
def P11412543928907354954.Spec : Prop :=
  ∀ n, P11412543928907354954.a n = A373252 (n + 1)

end A373252

/-! ## A373252.P15685468569042540092

`A067132(2*(n+1))-A067132(n+1)`
-/

namespace A373252.P15685468569042540092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067132 (2 * (n + 1)) - A067132 (n + 1)

end

end A373252.P15685468569042540092

namespace A373252

/-- `A067132(2*(n+1))-A067132(n+1)` -/
def P15685468569042540092.Spec : Prop :=
  ∀ n, P15685468569042540092.a n = A373252 (n + 1)

end A373252

/-! ## A373252.P7310931696707297916

`C(2, A356840(2*(n+1)))`
-/

namespace A373252.P7310931696707297916
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A356840 (2 * (n + 1))).toNat

end

end A373252.P7310931696707297916

namespace A373252

/-- `C(2, A356840(2*(n+1)))` -/
def P7310931696707297916.Spec : Prop :=
  ∀ n, (P7310931696707297916.a n : ℤ) = A373252 (n + 1)

end A373252

/-! ## A373252.P17518721804190285612

`A347283(A286161(n+1))`
-/

namespace A373252.P17518721804190285612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347283 (A286161 (n + 1)).toNat

end

end A373252.P17518721804190285612

namespace A373252

/-- `A347283(A286161(n+1))` -/
def P17518721804190285612.Spec : Prop :=
  ∀ n, P17518721804190285612.a n = A373252 (n + 1)

end A373252

/-! ## A373252.P5002052896992684096

`and(A172196(n), A383769(n+1))`
-/

namespace A373252.P5002052896992684096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A172196 n) (A383769 (n + 1))

end

end A373252.P5002052896992684096

namespace A373252

/-- `and(A172196(n), A383769(n+1))` -/
def P5002052896992684096.Spec : Prop :=
  ∀ n, P5002052896992684096.a n = A373252 (n + 1)

end A373252

/-! ## A373252.P17947389743983406722

`A008683(A383792((n+1)²))²`
-/

namespace A373252.P17947389743983406722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A383792 ((n + 1) ^ 2)).toNat ^ 2

end

end A373252.P17947389743983406722

namespace A373252

/-- `A008683(A383792((n+1)²))²` -/
def P17947389743983406722.Spec : Prop :=
  ∀ n, P17947389743983406722.a n = A373252 (n + 1)

end A373252

/-!
# A373253: a(n) is -1, 0, or 1 such that a(n) == A003415(n) (mod 3), where A003415 is the arithmetic derivative.

The programs for A373253, the canonical program `A373253.P13431068862952068197` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373253 has offset 0).

The definition of A373253 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373253.P13431068862952068197

`(1+A003415(n))%3-1`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373253

/-- `(1+A003415(n))%3-1` -/
def P13431068862952068197.Spec : Prop :=
  ∀ n, P13431068862952068197.a n = A373253 n

theorem P13431068862952068197.correct : P13431068862952068197.Spec := by
  intro n
  simp only [A373253]

end A373253

/-! ## A373253.P7531199677227818121

`(A129283(n)-n+1)%3-1`
-/

namespace A373253.P7531199677227818121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A129283 n - (n : ℤ) + 1) 3 - 1

end

end A373253.P7531199677227818121

namespace A373253

/-- `(A129283(n)-n+1)%3-1` -/
def P7531199677227818121.Spec : Prop :=
  ∀ n, P7531199677227818121.a n = A373253 n

/-- Found by the tactic `unfold_references`. -/
theorem P7531199677227818121.correct : P7531199677227818121.Spec := by
  intro n
  simp only [A373253, Nat.add_sub_cancel, A373253.P7531199677227818121.a, A373253.P13431068862952068197.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A129283, A129283.P3962818557550655141.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A373253

/-! ## A373253.P11613508639887696445

`A373254(n)-A373256(n)`
-/

namespace A373253.P11613508639887696445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373254 n - A373256 n

end

end A373253.P11613508639887696445

namespace A373253

/-- `A373254(n)-A373256(n)` -/
def P11613508639887696445.Spec : Prop :=
  ∀ n, P11613508639887696445.a n = A373253 n

end A373253

/-! ## A373253.P13897748530088216605

`A102283(A003415(n))`
-/

namespace A373253.P13897748530088216605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102283 (A003415 n).toNat

end

end A373253.P13897748530088216605

namespace A373253

/-- `A102283(A003415(n))` -/
def P13897748530088216605.Spec : Prop :=
  ∀ n, P13897748530088216605.a n = A373253 n

end A373253

/-! ## A373253.P7146908274799073991

`A049347(A003415(n)+2)`
-/

namespace A373253.P7146908274799073991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049347 (A003415 n + 2).toNat

end

end A373253.P7146908274799073991

namespace A373253

/-- `A049347(A003415(n)+2)` -/
def P7146908274799073991.Spec : Prop :=
  ∀ n, P7146908274799073991.a n = A373253 n

end A373253

/-! ## A373253.P4011156333473311439

`A106510(A003415(n)+3)`
-/

namespace A373253.P4011156333473311439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106510 (A003415 n + 3).toNat

end

end A373253.P4011156333473311439

namespace A373253

/-- `A106510(A003415(n)+3)` -/
def P4011156333473311439.Spec : Prop :=
  ∀ n, P4011156333473311439.a n = A373253 n

end A373253

/-! ## A373253.P15619188253888649822

`A128834(2*A003415(n))`
-/

namespace A373253.P15619188253888649822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128834 (2 * A003415 n).toNat

end

end A373253.P15619188253888649822

namespace A373253

/-- `A128834(2*A003415(n))` -/
def P15619188253888649822.Spec : Prop :=
  ∀ n, P15619188253888649822.a n = A373253 n

end A373253

/-!
# A373254: a(n) = 1 if A003415(n) == +1 (mod 3), otherwise 0, where A003415 is the arithmetic derivative.

The programs for A373254, the canonical program `A373254.P8394585419154962729` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373254 has offset 0).

The definition of A373254 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373254.P4740565067819610441

`A373256(8*n)`
-/

namespace A373254.P4740565067819610441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373256 (8 * n)

end

end A373254.P4740565067819610441

namespace A373254

/-- `A373256(8*n)` -/
def P4740565067819610441.Spec : Prop :=
  ∀ n, P4740565067819610441.a n = A373254 n

end A373254

/-! ## A373254.P8394585419154962729

`ceil(A373253(n)/2)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A373254

/-- `ceil(A373253(n)/2)` -/
def P8394585419154962729.Spec : Prop :=
  ∀ n, P8394585419154962729.a n = A373254 n

theorem P8394585419154962729.correct : P8394585419154962729.Spec := by
  intro n
  simp only [A373254]

end A373254

/-! ## A373254.P3381567202313672412

`char[A373255(1+n)]`
-/

namespace A373254.P3381567202313672412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373255 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A373254.P3381567202313672412

namespace A373254

/-- `char[A373255(1+n)]` -/
def P3381567202313672412.Spec : Prop :=
  ∀ n, (P3381567202313672412.a n : ℤ) = A373254 n

end A373254

/-! ## A373254.P560628499285883318

`(A003415(n)%3)%2`
-/

namespace A373254.P560628499285883318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (A003415 n) 3) 2

end

end A373254.P560628499285883318

namespace A373254

/-- `(A003415(n)%3)%2` -/
def P560628499285883318.Spec : Prop :=
  ∀ n, P560628499285883318.a n = A373254 n

end A373254

/-! ## A373254.P14162916273358704403

`(∑{d}[n, A300251(#)]%3)%2`
-/

namespace A373254.P14162916273358704403
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (∑ d ∈ Nat.divisors (f1 n), A300251 d) 3) 2

end

end A373254.P14162916273358704403

namespace A373254

/-- `(∑{d}[n, A300251(#)]%3)%2` -/
def P14162916273358704403.Spec : Prop :=
  ∀ n, P14162916273358704403.a n = A373254 n

end A373254

/-! ## A373254.P14514292440774499186

`(((A129283(n)-n-1)²²%3)^n-1)²`
-/

namespace A373254.P14514292440774499186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.tmod (((A129283 n - (n : ℤ) - 1) ^ 2) ^ 2) 3 ^ n - 1) ^ 2

end

end A373254.P14514292440774499186

namespace A373254

/-- `(((A129283(n)-n-1)²²%3)^n-1)²` -/
def P14514292440774499186.Spec : Prop :=
  ∀ n, P14514292440774499186.a n = A373254 n

end A373254

/-! ## A373254.P8617944079067206029

`A373256(n)+A373253(n)`
-/

namespace A373254.P8617944079067206029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373256 n + A373253 n

end

end A373254.P8617944079067206029

namespace A373254

/-- `A373256(n)+A373253(n)` -/
def P8617944079067206029.Spec : Prop :=
  ∀ n, P8617944079067206029.a n = A373254 n

end A373254

/-! ## A373254.P2690002737479125942

`1-(A373256(n)+A359430(n))`
-/

namespace A373254.P2690002737479125942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (A373256 n + A359430 n)

end

end A373254.P2690002737479125942

namespace A373254

/-- `1-(A373256(n)+A359430(n))` -/
def P2690002737479125942.Spec : Prop :=
  ∀ n, P2690002737479125942.a n = A373254 n

/-- Found by the tactic `unfold_references`. -/
theorem P2690002737479125942.correct : P2690002737479125942.Spec := by
  intro n
  simp only [A373254, Nat.add_sub_cancel, A373254.P2690002737479125942.a, A373254.P8394585419154962729.a, A359430, A359430.P332625973379969903.a, A373253, A373253.P13431068862952068197.a, A373256, A373256.P2342284569645799798.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A267142, A267142.P11373621394525276514.a, A369658, A369658.P409423305445294084.a, A011655, A011655.P15232422005463079339.a, A079978, A079978.P10382542118278163374.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A373254

/-! ## A373254.P14764066987706747162

`round(1/(A373253(8*n)-2))+1`
-/

namespace A373254.P14764066987706747162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (1 / (A373253 (8 * n) - 2 : ℚ)) + 1

end

end A373254.P14764066987706747162

namespace A373254

/-- `round(1/(A373253(8*n)-2))+1` -/
def P14764066987706747162.Spec : Prop :=
  ∀ n, P14764066987706747162.a n = A373254 n

end A373254

/-! ## A373254.P6776721118320780191

`col(A010882(A003415(n)))`
-/

namespace A373254.P6776721118320780191
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (A010882 (A003415 n).toNat).toNat

end

end A373254.P6776721118320780191

namespace A373254

/-- `col(A010882(A003415(n)))` -/
def P6776721118320780191.Spec : Prop :=
  ∀ n, (P6776721118320780191.a n : ℤ) = A373254 n

end A373254

/-! ## A373254.P13426905036132109776

`A079978(A003415(n)+2)`
-/

namespace A373254.P13426905036132109776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 (A003415 n + 2).toNat

end

end A373254.P13426905036132109776

namespace A373254

/-- `A079978(A003415(n)+2)` -/
def P13426905036132109776.Spec : Prop :=
  ∀ n, P13426905036132109776.a n = A373254 n

end A373254

/-!
# A373255: Numbers k for which A003415(k) == +1 (mod 3), where A003415 is the arithmetic derivative.

The programs for A373255, the canonical program `A373255.P708469919064261608` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373255 has offset 1).

The definition of A373255 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373255.P708469919064261608

`lt[0, A373253(n)]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A373255

/-- `lt[0, A373253(n)]` -/
def P708469919064261608.Spec : Prop :=
  ∀ n, (P708469919064261608.a n : ℤ) = A373255 (n + 1)

theorem P708469919064261608.correct : P708469919064261608.Spec := by
  intro n
  simp only [A373255, Nat.add_sub_cancel]

end A373255

/-! ## A373255.P15594829056498246121

`lt[0, A373254(n)]`
-/

namespace A373255.P15594829056498246121
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373254 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A373255.P15594829056498246121

namespace A373255

/-- `lt[0, A373254(n)]` -/
def P15594829056498246121.Spec : Prop :=
  ∀ n, (P15594829056498246121.a n : ℤ) = A373255 (n + 1)

end A373255

/-! ## A373255.P5984740189259401190

`eq[A359430(n), A373256(n)]`
-/

namespace A373255.P5984740189259401190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359430 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373256 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373255.P5984740189259401190

namespace A373255

/-- `eq[A359430(n), A373256(n)]` -/
def P5984740189259401190.Spec : Prop :=
  ∀ n, (P5984740189259401190.a n : ℤ) = A373255 (n + 1)

end A373255

/-! ## A373255.P10289502908480355603

`eq[1, A373256(8*n)]`
-/

namespace A373255.P10289502908480355603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373256 (8 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A373255.P10289502908480355603

namespace A373255

/-- `eq[1, A373256(8*n)]` -/
def P10289502908480355603.Spec : Prop :=
  ∀ n, (P10289502908480355603.a n : ℤ) = A373255 (n + 1)

end A373255

/-! ## A373255.P14972712767488603689

`filter[A168183(n+1), A373254(#)]`
-/

namespace A373255.P14972712767488603689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168183 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373254 (f1 j).toNat = 1) n)

end

end A373255.P14972712767488603689

namespace A373255

/-- `filter[A168183(n+1), A373254(#)]` -/
def P14972712767488603689.Spec : Prop :=
  ∀ n, P14972712767488603689.a n = A373255 (n + 1)

end A373255

/-! ## A373255.P2332007824341143294

`filter[A007412(n+1), A373254(#)]`
-/

namespace A373255.P2332007824341143294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007412 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373254 (f1 j).toNat = 1) n)

end

end A373255.P2332007824341143294

namespace A373255

/-- `filter[A007412(n+1), A373254(#)]` -/
def P2332007824341143294.Spec : Prop :=
  ∀ n, P2332007824341143294.a n = A373255 (n + 1)

end A373255

/-! ## A373255.P3589748998222922964

`filter[A367615(n+1), A373254(#)]`
-/

namespace A373255.P3589748998222922964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367615 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373254 (f1 j).toNat = 1) n)

end

end A373255.P3589748998222922964

namespace A373255

/-- `filter[A367615(n+1), A373254(#)]` -/
def P3589748998222922964.Spec : Prop :=
  ∀ n, P3589748998222922964.a n = A373255 (n + 1)

end A373255

/-! ## A373255.P2842250175116498308

`eq[1, A003415(n)%3]`
-/

namespace A373255.P2842250175116498308
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003415 n) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A373255.P2842250175116498308

namespace A373255

/-- `eq[1, A003415(n)%3]` -/
def P2842250175116498308.Spec : Prop :=
  ∀ n, (P2842250175116498308.a n : ℤ) = A373255 (n + 1)

end A373255

/-! ## A373255.P6503011468953069963

`eq[A054977(n), A373253(n)]`
-/

namespace A373255.P6503011468953069963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373253 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373255.P6503011468953069963

namespace A373255

/-- `eq[A054977(n), A373253(n)]` -/
def P6503011468953069963.Spec : Prop :=
  ∀ n, (P6503011468953069963.a n : ℤ) = A373255 (n + 1)

end A373255

/-! ## A373255.P7752589603764273847

`eq[A054977(n), A373254(n)]`
-/

namespace A373255.P7752589603764273847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373254 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373255.P7752589603764273847

namespace A373255

/-- `eq[A054977(n), A373254(n)]` -/
def P7752589603764273847.Spec : Prop :=
  ∀ n, (P7752589603764273847.a n : ℤ) = A373255 (n + 1)

end A373255

/-! ## A373255.P6387411928264394568

`eq[A141044(n), A373253(n)]`
-/

namespace A373255.P6387411928264394568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141044 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373253 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373255.P6387411928264394568

namespace A373255

/-- `eq[A141044(n), A373253(n)]` -/
def P6387411928264394568.Spec : Prop :=
  ∀ n, (P6387411928264394568.a n : ℤ) = A373255 (n + 1)

end A373255

/-! ## A373255.P15890427191157463881

`eq[A141044(n), A373254(n)]`
-/

namespace A373255.P15890427191157463881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141044 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373254 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373255.P15890427191157463881

namespace A373255

/-- `eq[A141044(n), A373254(n)]` -/
def P15890427191157463881.Spec : Prop :=
  ∀ n, (P15890427191157463881.a n : ℤ) = A373255 (n + 1)

end A373255

/-! ## A373255.P11730617966541466204

`eq[A158388(n), A373253(n)]`
-/

namespace A373255.P11730617966541466204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158388 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373253 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373255.P11730617966541466204

namespace A373255

/-- `eq[A158388(n), A373253(n)]` -/
def P11730617966541466204.Spec : Prop :=
  ∀ n, (P11730617966541466204.a n : ℤ) = A373255 (n + 1)

end A373255

/-! ## A373255.P9018361915955680451

`eq[A158388(n), A373254(n)]`
-/

namespace A373255.P9018361915955680451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158388 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373254 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373255.P9018361915955680451

namespace A373255

/-- `eq[A158388(n), A373254(n)]` -/
def P9018361915955680451.Spec : Prop :=
  ∀ n, (P9018361915955680451.a n : ℤ) = A373255 (n + 1)

end A373255

/-! ## A373255.P16354265764094425087

`eq[A373253(n), A373565(n)]`
-/

namespace A373255.P16354265764094425087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373253 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373565 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373255.P16354265764094425087

namespace A373255

/-- `eq[A373253(n), A373565(n)]` -/
def P16354265764094425087.Spec : Prop :=
  ∀ n, (P16354265764094425087.a n : ℤ) = A373255 (n + 1)

end A373255

/-! ## A373255.P1736265039875394679

`eq[A373254(n), A373565(n)]`
-/

namespace A373255.P1736265039875394679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373254 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373565 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373255.P1736265039875394679

namespace A373255

/-- `eq[A373254(n), A373565(n)]` -/
def P1736265039875394679.Spec : Prop :=
  ∀ n, (P1736265039875394679.a n : ℤ) = A373255 (n + 1)

end A373255

/-! ## A373255.P9143799205982382655

`filter[A173517(n), A373254(#)]`
-/

namespace A373255.P9143799205982382655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173517 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373254 (f1 j).toNat = 1) n)

end

end A373255.P9143799205982382655

namespace A373255

/-- `filter[A173517(n), A373254(#)]` -/
def P9143799205982382655.Spec : Prop :=
  ∀ n, P9143799205982382655.a n = A373255 (n + 1)

end A373255

/-! ## A373255.P5436986749362313210

`filter[A081600(n), A373254(#)]`
-/

namespace A373255.P5436986749362313210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081600 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373254 (f1 j).toNat = 1) n)

end

end A373255.P5436986749362313210

namespace A373255

/-- `filter[A081600(n), A373254(#)]` -/
def P5436986749362313210.Spec : Prop :=
  ∀ n, P5436986749362313210.a n = A373255 (n + 1)

end A373255

/-! ## A373255.P2110744562597545145

`filter[A117909(n), A373254(#)]`
-/

namespace A373255.P2110744562597545145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117909 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373254 (f1 j).toNat = 1) n)

end

end A373255.P2110744562597545145

namespace A373255

/-- `filter[A117909(n), A373254(#)]` -/
def P2110744562597545145.Spec : Prop :=
  ∀ n, P2110744562597545145.a n = A373255 (n + 1)

end A373255

/-! ## A373255.P17077095599037209455

`filter[A092942(n), A373254(#)]`
-/

namespace A373255.P17077095599037209455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373254 (f1 j).toNat = 1) n)

end

end A373255.P17077095599037209455

namespace A373255

/-- `filter[A092942(n), A373254(#)]` -/
def P17077095599037209455.Spec : Prop :=
  ∀ n, P17077095599037209455.a n = A373255 (n + 1)

end A373255

/-!
# A373256: a(n) = 1 if A003415(n) == -1 (mod 3), otherwise 0, where A003415 is the arithmetic derivative.

The programs for A373256, the canonical program `A373256.P2342284569645799798` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373256 has offset 0).

The definition of A373256 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A373254, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373256.P2342284569645799798

`1-(A359430(n)+A373254(n))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A373256

/-- `1-(A359430(n)+A373254(n))` -/
def P2342284569645799798.Spec : Prop :=
  ∀ n, P2342284569645799798.a n = A373256 n

theorem P2342284569645799798.correct : P2342284569645799798.Spec := by
  intro n
  simp only [A373256]

end A373256

/-! ## A373256.P132316512833197085

`A373254(8*n)`
-/

namespace A373256.P132316512833197085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373254 (8 * n)

end

end A373256.P132316512833197085

namespace A373256

/-- `A373254(8*n)` -/
def P132316512833197085.Spec : Prop :=
  ∀ n, P132316512833197085.a n = A373256 n

end A373256

/-! ## A373256.P10493844383935908359

`char[A373257(n+1)]`
-/

namespace A373256.P10493844383935908359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373257 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A373256.P10493844383935908359

namespace A373256

/-- `char[A373257(n+1)]` -/
def P10493844383935908359.Spec : Prop :=
  ∀ n, (P10493844383935908359.a n : ℤ) = A373256 n

end A373256

/-! ## A373256.P13982557364771158936

`col(A003415(n)%3)`
-/

namespace A373256.P13982557364771158936
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (Int.tmod (A003415 n) 3).toNat

end

end A373256.P13982557364771158936

namespace A373256

/-- `col(A003415(n)%3)` -/
def P13982557364771158936.Spec : Prop :=
  ∀ n, (P13982557364771158936.a n : ℤ) = A373256 n

end A373256

/-! ## A373256.P1237966804261682124

`row(and(2, A373253(n)))`
-/

namespace A373256.P1237966804261682124
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Int.land 2 (A373253 n)).toNat

end

end A373256.P1237966804261682124

namespace A373256

/-- `row(and(2, A373253(n)))` -/
def P1237966804261682124.Spec : Prop :=
  ∀ n, (P1237966804261682124.a n : ℤ) = A373256 n

end A373256

/-! ## A373256.P8187885737091984529

`A373254(n)-A373253(n)`
-/

namespace A373256.P8187885737091984529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373254 n - A373253 n

end

end A373256.P8187885737091984529

namespace A373256

/-- `A373254(n)-A373253(n)` -/
def P8187885737091984529.Spec : Prop :=
  ∀ n, P8187885737091984529.a n = A373256 n

end A373256

/-! ## A373256.P4633501023314891084

`A079978(A003415(n)+1)`
-/

namespace A373256.P4633501023314891084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 (A003415 n + 1).toNat

end

end A373256.P4633501023314891084

namespace A373256

/-- `A079978(A003415(n)+1)` -/
def P4633501023314891084.Spec : Prop :=
  ∀ n, P4633501023314891084.a n = A373256 n

end A373256

/-!
# A373257: Numbers k for which A003415(k) == -1 (mod 3), where A003415 is the arithmetic derivative.

The programs for A373257, the canonical program `A373257.P13720974056317118150` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373257 has offset 1).

The definition of A373257 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373257.P12937481023791227549

`lt[A373253(n), 0]`
-/

namespace A373257.P12937481023791227549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373253 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A373257.P12937481023791227549

namespace A373257

/-- `lt[A373253(n), 0]` -/
def P12937481023791227549.Spec : Prop :=
  ∀ n, (P12937481023791227549.a n : ℤ) = A373257 (n + 1)

end A373257

/-! ## A373257.P13720974056317118150

`lt[0, A373256(n)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A373257

/-- `lt[0, A373256(n)]` -/
def P13720974056317118150.Spec : Prop :=
  ∀ n, (P13720974056317118150.a n : ℤ) = A373257 (n + 1)

theorem P13720974056317118150.correct : P13720974056317118150.Spec := by
  intro n
  simp only [A373257, Nat.add_sub_cancel]

end A373257

/-! ## A373257.P201860262768908260

`eq[A359430(n), A373254(n)]`
-/

namespace A373257.P201860262768908260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359430 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373254 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373257.P201860262768908260

namespace A373257

/-- `eq[A359430(n), A373254(n)]` -/
def P201860262768908260.Spec : Prop :=
  ∀ n, (P201860262768908260.a n : ℤ) = A373257 (n + 1)

end A373257

/-! ## A373257.P12776694102690792906

`filter[A002808(n+1), A373256(#)]`
-/

namespace A373257.P12776694102690792906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373256 (f1 j).toNat = 1) n)

end

end A373257.P12776694102690792906

namespace A373257

/-- `filter[A002808(n+1), A373256(#)]` -/
def P12776694102690792906.Spec : Prop :=
  ∀ n, P12776694102690792906.a n = A373257 (n + 1)

end A373257

/-! ## A373257.P1882619419824392929

`filter[A018252(n+2), A373256(#)]`
-/

namespace A373257.P1882619419824392929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373256 (f1 j).toNat = 1) n)

end

end A373257.P1882619419824392929

namespace A373257

/-- `filter[A018252(n+2), A373256(#)]` -/
def P1882619419824392929.Spec : Prop :=
  ∀ n, P1882619419824392929.a n = A373257 (n + 1)

end A373257

/-! ## A373257.P14128234705229540870

`filter[A141468(n+3), A373256(#)]`
-/

namespace A373257.P14128234705229540870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373256 (f1 j).toNat = 1) n)

end

end A373257.P14128234705229540870

namespace A373257

/-- `filter[A141468(n+3), A373256(#)]` -/
def P14128234705229540870.Spec : Prop :=
  ∀ n, P14128234705229540870.a n = A373257 (n + 1)

end A373257

/-! ## A373257.P331254992709405082

`filter[A222307(2*n+1), A373256(#)]`
-/

namespace A373257.P331254992709405082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222307 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373256 (f1 j).toNat = 1) n)

end

end A373257.P331254992709405082

namespace A373257

/-- `filter[A222307(2*n+1), A373256(#)]` -/
def P331254992709405082.Spec : Prop :=
  ∀ n, P331254992709405082.a n = A373257 (n + 1)

end A373257

/-! ## A373257.P150361481928364161

`eq[1, A373254(8*n)]`
-/

namespace A373257.P150361481928364161
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373254 (8 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A373257.P150361481928364161

namespace A373257

/-- `eq[1, A373254(8*n)]` -/
def P150361481928364161.Spec : Prop :=
  ∀ n, (P150361481928364161.a n : ℤ) = A373257 (n + 1)

end A373257

/-! ## A373257.P14674411959861345186

`filter[A343311(n+1), A373256(#)]`
-/

namespace A373257.P14674411959861345186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343311 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373256 (f1 j).toNat = 1) n)

end

end A373257.P14674411959861345186

namespace A373257

/-- `filter[A343311(n+1), A373256(#)]` -/
def P14674411959861345186.Spec : Prop :=
  ∀ n, P14674411959861345186.a n = A373257 (n + 1)

end A373257

/-! ## A373257.P16304783744398100060

`filter[A387319(n+1), A373256(#)]`
-/

namespace A373257.P16304783744398100060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387319 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373256 (f1 j).toNat = 1) n)

end

end A373257.P16304783744398100060

namespace A373257

/-- `filter[A387319(n+1), A373256(#)]` -/
def P16304783744398100060.Spec : Prop :=
  ∀ n, P16304783744398100060.a n = A373257 (n + 1)

end A373257

/-! ## A373257.P6344061072075110281

`filter[A056653(n+1), A373256(#)]`
-/

namespace A373257.P6344061072075110281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056653 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373256 (f1 j).toNat = 1) n)

end

end A373257.P6344061072075110281

namespace A373257

/-- `filter[A056653(n+1), A373256(#)]` -/
def P6344061072075110281.Spec : Prop :=
  ∀ n, P6344061072075110281.a n = A373257 (n + 1)

end A373257

/-! ## A373257.P10451170421406575593

`filter[A176423(n+1), A373256(#)]`
-/

namespace A373257.P10451170421406575593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176423 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373256 (f1 j).toNat = 1) n)

end

end A373257.P10451170421406575593

namespace A373257

/-- `filter[A176423(n+1), A373256(#)]` -/
def P10451170421406575593.Spec : Prop :=
  ∀ n, P10451170421406575593.a n = A373257 (n + 1)

end A373257

/-! ## A373257.P9561382520640268692

`filter[A065090(n+1), A373256(#)]`
-/

namespace A373257.P9561382520640268692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373256 (f1 j).toNat = 1) n)

end

end A373257.P9561382520640268692

namespace A373257

/-- `filter[A065090(n+1), A373256(#)]` -/
def P9561382520640268692.Spec : Prop :=
  ∀ n, P9561382520640268692.a n = A373257 (n + 1)

end A373257

/-! ## A373257.P16010140491709093457

`filter[A171581(n+3), A373256(#)]`
-/

namespace A373257.P16010140491709093457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171581 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373256 (f1 j).toNat = 1) n)

end

end A373257.P16010140491709093457

namespace A373257

/-- `filter[A171581(n+3), A373256(#)]` -/
def P16010140491709093457.Spec : Prop :=
  ∀ n, P16010140491709093457.a n = A373257 (n + 1)

end A373257

/-! ## A373257.P2275441281009577532

`filter[A073900(n+1), A373256(#)]`
-/

namespace A373257.P2275441281009577532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373256 (f1 j).toNat = 1) n)

end

end A373257.P2275441281009577532

namespace A373257

/-- `filter[A073900(n+1), A373256(#)]` -/
def P2275441281009577532.Spec : Prop :=
  ∀ n, P2275441281009577532.a n = A373257 (n + 1)

end A373257

/-! ## A373257.P1904930993192740455

`filter[A073899(n+1), A373256(#)]`
-/

namespace A373257.P1904930993192740455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073899 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373256 (f1 j).toNat = 1) n)

end

end A373257.P1904930993192740455

namespace A373257

/-- `filter[A073899(n+1), A373256(#)]` -/
def P1904930993192740455.Spec : Prop :=
  ∀ n, P1904930993192740455.a n = A373257 (n + 1)

end A373257

/-! ## A373257.P848918353079330530

`filter[A073884(n+1), A373256(#)]`
-/

namespace A373257.P848918353079330530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073884 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373256 (f1 j).toNat = 1) n)

end

end A373257.P848918353079330530

namespace A373257

/-- `filter[A073884(n+1), A373256(#)]` -/
def P848918353079330530.Spec : Prop :=
  ∀ n, P848918353079330530.a n = A373257 (n + 1)

end A373257

/-! ## A373257.P16424121288943256499

`filter[A089088(n), A373256(#)]`
-/

namespace A373257.P16424121288943256499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373256 (f1 j).toNat = 1) n)

end

end A373257.P16424121288943256499

namespace A373257

/-- `filter[A089088(n), A373256(#)]` -/
def P16424121288943256499.Spec : Prop :=
  ∀ n, P16424121288943256499.a n = A373257 (n + 1)

end A373257

/-! ## A373257.P11352224697075325523

`filter[A007412(n+1), A373256(#)]`
-/

namespace A373257.P11352224697075325523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007412 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373256 (f1 j).toNat = 1) n)

end

end A373257.P11352224697075325523

namespace A373257

/-- `filter[A007412(n+1), A373256(#)]` -/
def P11352224697075325523.Spec : Prop :=
  ∀ n, P11352224697075325523.a n = A373257 (n + 1)

end A373257

/-! ## A373257.P12538476777304068022

`filter[A376919(n), A373256(#)]`
-/

namespace A373257.P12538476777304068022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376919 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373256 (f1 j).toNat = 1) n)

end

end A373257.P12538476777304068022

namespace A373257

/-- `filter[A376919(n), A373256(#)]` -/
def P12538476777304068022.Spec : Prop :=
  ∀ n, P12538476777304068022.a n = A373257 (n + 1)

end A373257

/-!
# A373258: a(n) = 1 if n' / gcd(n,n') is a multiple of 4 and A276085(n) is a multiple of 8, otherwise 0, where n' stands for the arithmetic derivative of n, A003415, and A276085 is the primorial base log-function.

The programs for A373258, the canonical program `A373258.P7426803091222607913` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373258 has offset 1).

The definition of A373258 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A373137, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373258.P7426803091222607913

`A369004(n+1)*A373137(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A373258

/-- `A369004(n+1)*A373137(n+1)` -/
def P7426803091222607913.Spec : Prop :=
  ∀ n, P7426803091222607913.a n = A373258 (n + 1)

theorem P7426803091222607913.correct : P7426803091222607913.Spec := by
  intro n
  simp only [A373258, Nat.add_sub_cancel]

end A373258

/-! ## A373258.P14734145505908273527

`Δ[fp[A373259(n+1)]]`
-/

namespace A373258.P14734145505908273527
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373259 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373258.P14734145505908273527

namespace A373258

/-- `Δ[fp[A373259(n+1)]]` -/
def P14734145505908273527.Spec : Prop :=
  ∀ n, P14734145505908273527.a n = A373258 (n + 1)

end A373258

/-! ## A373258.P7740955653288885098

`char[A373259(1+n)-1]`
-/

namespace A373258.P7740955653288885098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373259 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A373258.P7740955653288885098

namespace A373258

/-- `char[A373259(1+n)-1]` -/
def P7740955653288885098.Spec : Prop :=
  ∀ n, (P7740955653288885098.a n : ℤ) = A373258 (n + 1)

end A373258

/-! ## A373258.P1349726939959107233

`char[∩[A369005(n+1), A373138(n+1)]-1]`
-/

namespace A373258.P1349726939959107233
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369005 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373138 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∧ ∃ j, f3 j = (x : ℤ)) n : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A373258.P1349726939959107233

namespace A373258

/-- `char[∩[A369005(n+1), A373138(n+1)]-1]` -/
def P1349726939959107233.Spec : Prop :=
  ∀ n, (P1349726939959107233.a n : ℤ) = A373258 (n + 1)

end A373258

/-! ## A373258.P5807148927532886021

`A121262(A083345(n+1))*A373137(n+1)`
-/

namespace A373258.P5807148927532886021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121262 (A083345 (n + 1)).toNat * A373137 (n + 1)

end

end A373258.P5807148927532886021

namespace A373258

/-- `A121262(A083345(n+1))*A373137(n+1)` -/
def P5807148927532886021.Spec : Prop :=
  ∀ n, P5807148927532886021.a n = A373258 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P5807148927532886021.correct : P5807148927532886021.Spec := by
  sequence_tactic Tactics.offset_window_closers [A373258] [A373258.P5807148927532886021.a, A373258.P7426803091222607913.a] []

end A373258

/-! ## A373258.P7191820381568510714

`A121262(A373266(n+1)+A189036(n+1)/A083346(n+1))`
-/

namespace A373258.P7191820381568510714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121262 (SequenceMachineLib.roundAway ((A373266 (n + 1) : ℚ) + (A189036 (n + 1) : ℚ) / (A083346 (n + 1) : ℚ))).toNat

end

end A373258.P7191820381568510714

namespace A373258

/-- `A121262(A373266(n+1)+A189036(n+1)/A083346(n+1))` -/
def P7191820381568510714.Spec : Prop :=
  ∀ n, P7191820381568510714.a n = A373258 (n + 1)

end A373258

/-! ## A373258.P4379713395475576696

`and(A262519(A363952(n+1)), A369004(n+1))`
-/

namespace A373258.P4379713395475576696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A262519 (A363952 (n + 1)).toNat) (A369004 (n + 1))

end

end A373258.P4379713395475576696

namespace A373258

/-- `and(A262519(A363952(n+1)), A369004(n+1))` -/
def P4379713395475576696.Spec : Prop :=
  ∀ n, P4379713395475576696.a n = A373258 (n + 1)

end A373258

/-! ## A373258.P17491206549489173332

`and(A245553(A245558(n+1)), A369004(n+1))`
-/

namespace A373258.P17491206549489173332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A245553 (A245558 (n + 1)).toNat) (A369004 (n + 1))

end

end A373258.P17491206549489173332

namespace A373258

/-- `and(A245553(A245558(n+1)), A369004(n+1))` -/
def P17491206549489173332.Spec : Prop :=
  ∀ n, P17491206549489173332.a n = A373258 (n + 1)

end A373258

/-! ## A373258.P13651437068146109054

`and(A011535(A003238(n+1)), A369004(n+1))`
-/

namespace A373258.P13651437068146109054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A011535 (A003238 (n + 1)).toNat) (A369004 (n + 1))

end

end A373258.P13651437068146109054

namespace A373258

/-- `and(A011535(A003238(n+1)), A369004(n+1))` -/
def P13651437068146109054.Spec : Prop :=
  ∀ n, P13651437068146109054.a n = A373258 (n + 1)

end A373258

/-! ## A373258.P7125110883897641543

`A369004(n+1)*A369004(A283983(n))`
-/

namespace A373258.P7125110883897641543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369004 (n + 1) * A369004 (A283983 n).toNat

end

end A373258.P7125110883897641543

namespace A373258

/-- `A369004(n+1)*A369004(A283983(n))` -/
def P7125110883897641543.Spec : Prop :=
  ∀ n, P7125110883897641543.a n = A373258 (n + 1)

end A373258

/-!
# A373259: Numbers k such that k' / gcd(k,k') is a multiple of 4 and A276085(k) is a multiple of 8, where k' stands for the arithmetic derivative of k, A003415, and A276085 is the primorial base log-function.

The programs for A373259, the canonical program `A373259.P15978814945549394217` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373259 has offset 1).

The definition of A373259 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8325 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373259.P15978814945549394217

`filter[A373138(n+1), A373258(#)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A373259

/-- `filter[A373138(n+1), A373258(#)]` -/
def P15978814945549394217.Spec : Prop :=
  ∀ n, P15978814945549394217.a n = A373259 (n + 1)

theorem P15978814945549394217.correct : P15978814945549394217.Spec := by
  intro n
  simp only [A373259, Nat.add_sub_cancel]

end A373259

/-! ## A373259.P9164738726108478152

`filter[A376198(n+1), A373258(#)]`
-/

namespace A373259.P9164738726108478152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376198 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373258 (f1 j).toNat = 1) n)

end

end A373259.P9164738726108478152

namespace A373259

/-- `filter[A376198(n+1), A373258(#)]` -/
def P9164738726108478152.Spec : Prop :=
  ∀ n, P9164738726108478152.a n = A373259 (n + 1)

end A373259

/-! ## A373259.P12758821715810308947

`filter[A305904(n+1), A373258(#)]`
-/

namespace A373259.P12758821715810308947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305904 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373258 (f1 j).toNat = 1) n)

end

end A373259.P12758821715810308947

namespace A373259

/-- `filter[A305904(n+1), A373258(#)]` -/
def P12758821715810308947.Spec : Prop :=
  ∀ n, P12758821715810308947.a n = A373259 (n + 1)

end A373259

/-! ## A373259.P8854029120825691677

`filter[A305903(n+1), A373258(#)]`
-/

namespace A373259.P8854029120825691677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305903 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373258 (f1 j).toNat = 1) n)

end

end A373259.P8854029120825691677

namespace A373259

/-- `filter[A305903(n+1), A373258(#)]` -/
def P8854029120825691677.Spec : Prop :=
  ∀ n, P8854029120825691677.a n = A373259 (n + 1)

end A373259

/-! ## A373259.P12263847523084755186

`filter[A305800(n+1), A373258(#)]`
-/

namespace A373259.P12263847523084755186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305800 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373258 (f1 j).toNat = 1) n)

end

end A373259.P12263847523084755186

namespace A373259

/-- `filter[A305800(n+1), A373258(#)]` -/
def P12263847523084755186.Spec : Prop :=
  ∀ n, P12263847523084755186.a n = A373259 (n + 1)

end A373259

/-! ## A373259.P14726920444354682284

`filter[A305801(n+1), A373258(#)]`
-/

namespace A373259.P14726920444354682284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305801 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373258 (f1 j).toNat = 1) n)

end

end A373259.P14726920444354682284

namespace A373259

/-- `filter[A305801(n+1), A373258(#)]` -/
def P14726920444354682284.Spec : Prop :=
  ∀ n, P14726920444354682284.a n = A373259 (n + 1)

end A373259

/-! ## A373259.P1268153322565897471

`filter[A305900(n+1), A373258(#)]`
-/

namespace A373259.P1268153322565897471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373258 (f1 j).toNat = 1) n)

end

end A373259.P1268153322565897471

namespace A373259

/-- `filter[A305900(n+1), A373258(#)]` -/
def P1268153322565897471.Spec : Prop :=
  ∀ n, P1268153322565897471.a n = A373259 (n + 1)

end A373259

/-! ## A373259.P4023641590030077816

`filter[A319704(n+1), A373258(#)]`
-/

namespace A373259.P4023641590030077816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319704 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373258 (f1 j).toNat = 1) n)

end

end A373259.P4023641590030077816

namespace A373259

/-- `filter[A319704(n+1), A373258(#)]` -/
def P4023641590030077816.Spec : Prop :=
  ∀ n, P4023641590030077816.a n = A373259 (n + 1)

end A373259

/-! ## A373259.P8648483565806836900

`filter[A319707(n+1), A373258(#)]`
-/

namespace A373259.P8648483565806836900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319707 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373258 (f1 j).toNat = 1) n)

end

end A373259.P8648483565806836900

namespace A373259

/-- `filter[A319707(n+1), A373258(#)]` -/
def P8648483565806836900.Spec : Prop :=
  ∀ n, P8648483565806836900.a n = A373259 (n + 1)

end A373259

/-! ## A373259.P12316289487816591771

`filter[A331304(n+1), A373258(#)]`
-/

namespace A373259.P12316289487816591771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331304 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373258 (f1 j).toNat = 1) n)

end

end A373259.P12316289487816591771

namespace A373259

/-- `filter[A331304(n+1), A373258(#)]` -/
def P12316289487816591771.Spec : Prop :=
  ∀ n, P12316289487816591771.a n = A373259 (n + 1)

end A373259

/-! ## A373259.P16599338922469978563

`filter[A379000(n+1), A373258(#)]`
-/

namespace A373259.P16599338922469978563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379000 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373258 (f1 j).toNat = 1) n)

end

end A373259.P16599338922469978563

namespace A373259

/-- `filter[A379000(n+1), A373258(#)]` -/
def P16599338922469978563.Spec : Prop :=
  ∀ n, P16599338922469978563.a n = A373259 (n + 1)

end A373259

/-! ## A373259.P12475903675643241983

`filter[A305890(n+1), A373258(#)]`
-/

namespace A373259.P12475903675643241983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305890 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373258 (f1 j).toNat = 1) n)

end

end A373259.P12475903675643241983

namespace A373259

/-- `filter[A305890(n+1), A373258(#)]` -/
def P12475903675643241983.Spec : Prop :=
  ∀ n, P12475903675643241983.a n = A373259 (n + 1)

end A373259

/-! ## A373259.P11004518348348011076

`filter[A305979(n+1), A373258(#)]`
-/

namespace A373259.P11004518348348011076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305979 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373258 (f1 j).toNat = 1) n)

end

end A373259.P11004518348348011076

namespace A373259

/-- `filter[A305979(n+1), A373258(#)]` -/
def P11004518348348011076.Spec : Prop :=
  ∀ n, P11004518348348011076.a n = A373259 (n + 1)

end A373259

/-! ## A373259.P16881503030512942724

`filter[A305975(n+1), A373258(#)]`
-/

namespace A373259.P16881503030512942724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305975 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373258 (f1 j).toNat = 1) n)

end

end A373259.P16881503030512942724

namespace A373259

/-- `filter[A305975(n+1), A373258(#)]` -/
def P16881503030512942724.Spec : Prop :=
  ∀ n, P16881503030512942724.a n = A373259 (n + 1)

end A373259

/-! ## A373259.P10756136501574489322

`filter[A305976(n+1), A373258(#)]`
-/

namespace A373259.P10756136501574489322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305976 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373258 (f1 j).toNat = 1) n)

end

end A373259.P10756136501574489322

namespace A373259

/-- `filter[A305976(n+1), A373258(#)]` -/
def P10756136501574489322.Spec : Prop :=
  ∀ n, P10756136501574489322.a n = A373259 (n + 1)

end A373259

/-! ## A373259.P16006216183583874461

`filter[A305901(n+1), A373258(#)]`
-/

namespace A373259.P16006216183583874461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305901 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373258 (f1 j).toNat = 1) n)

end

end A373259.P16006216183583874461

namespace A373259

/-- `filter[A305901(n+1), A373258(#)]` -/
def P16006216183583874461.Spec : Prop :=
  ∀ n, P16006216183583874461.a n = A373259 (n + 1)

end A373259

/-! ## A373259.P1986953690870689578

`filter[A379053(n+1), A373258(#)]`
-/

namespace A373259.P1986953690870689578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379053 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373258 (f1 j).toNat = 1) n)

end

end A373259.P1986953690870689578

namespace A373259

/-- `filter[A379053(n+1), A373258(#)]` -/
def P1986953690870689578.Spec : Prop :=
  ∀ n, P1986953690870689578.a n = A373259 (n + 1)

end A373259

/-! ## A373259.P8882724747378185861

`filter[A373138(n+1), A369004(#)]`
-/

namespace A373259.P8882724747378185861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373138 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369004 (f1 j).toNat = 1) n)

end

end A373259.P8882724747378185861

namespace A373259

/-- `filter[A373138(n+1), A369004(#)]` -/
def P8882724747378185861.Spec : Prop :=
  ∀ n, P8882724747378185861.a n = A373259 (n + 1)

end A373259

/-! ## A373259.P2600930014520233909

`filter[A332900(n+1), A373258(#)]`
-/

namespace A373259.P2600930014520233909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373258 (f1 j).toNat = 1) n)

end

end A373259.P2600930014520233909

namespace A373259

/-- `filter[A332900(n+1), A373258(#)]` -/
def P2600930014520233909.Spec : Prop :=
  ∀ n, P2600930014520233909.a n = A373259 (n + 1)

end A373259

/-! ## A373259.P5822096213267975429

`filter[A369005(n+1), A373137(#)]`
-/

namespace A373259.P5822096213267975429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369005 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373137 (f1 j).toNat = 1) n)

end

end A373259.P5822096213267975429

namespace A373259

/-- `filter[A369005(n+1), A373137(#)]` -/
def P5822096213267975429.Spec : Prop :=
  ∀ n, P5822096213267975429.a n = A373259 (n + 1)

end A373259

/-!
# A373260: a(n) = 1 if A276085(n) == +1 (mod 3), otherwise 0, where A276085 is the primorial base log-function.

The programs for A373260, the canonical program `A373260.P8467178909391421303` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373260 has offset 1).

The definition of A373260 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373260.P3574634768250510090

`A373263(2*(1+n))`
-/

namespace A373260.P3574634768250510090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373263 (2 * (1 + n))

end

end A373260.P3574634768250510090

namespace A373260

/-- `A373263(2*(1+n))` -/
def P3574634768250510090.Spec : Prop :=
  ∀ n, P3574634768250510090.a n = A373260 (n + 1)

end A373260

/-! ## A373260.P8467178909391421303

`A372573(3*(1+n))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A373260

/-- `A372573(3*(1+n))` -/
def P8467178909391421303.Spec : Prop :=
  ∀ n, P8467178909391421303.a n = A373260 (n + 1)

theorem P8467178909391421303.correct : P8467178909391421303.Spec := by
  intro n
  simp only [A373260, Nat.add_sub_cancel]

end A373260

/-! ## A373260.P11226836532202929280

`Δ[fp[A373261(n+1)]]`
-/

namespace A373260.P11226836532202929280
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373261 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373260.P11226836532202929280

namespace A373260

/-- `Δ[fp[A373261(n+1)]]` -/
def P11226836532202929280.Spec : Prop :=
  ∀ n, P11226836532202929280.a n = A373260 (n + 1)

end A373260

/-! ## A373260.P6031082865302325502

`ceil(A373153(1+n)/2)`
-/

namespace A373260.P6031082865302325502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A373153 (1 + n) : ℚ) / 2⌉

end

end A373260.P6031082865302325502

namespace A373260

/-- `ceil(A373153(1+n)/2)` -/
def P6031082865302325502.Spec : Prop :=
  ∀ n, P6031082865302325502.a n = A373260 (n + 1)

end A373260

/-! ## A373260.P15051940466994729407

`col(A373153(n+1)+1)`
-/

namespace A373260.P15051940466994729407
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (A373153 (n + 1) + 1).toNat

end

end A373260.P15051940466994729407

namespace A373260

/-- `col(A373153(n+1)+1)` -/
def P15051940466994729407.Spec : Prop :=
  ∀ n, (P15051940466994729407.a n : ℤ) = A373260 (n + 1)

end A373260

/-! ## A373260.P7954030350022793961

`(A391946(n+1)%3)%2`
-/

namespace A373260.P7954030350022793961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (A391946 (n + 1)) 3) 2

end

end A373260.P7954030350022793961

namespace A373260

/-- `(A391946(n+1)%3)%2` -/
def P7954030350022793961.Spec : Prop :=
  ∀ n, P7954030350022793961.a n = A373260 (n + 1)

end A373260

/-! ## A373260.P9351099524308850549

`1-abs(A373153(3*(n+1)))`
-/

namespace A373260.P9351099524308850549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - |A373153 (3 * (n + 1))|

end

end A373260.P9351099524308850549

namespace A373260

/-- `1-abs(A373153(3*(n+1)))` -/
def P9351099524308850549.Spec : Prop :=
  ∀ n, P9351099524308850549.a n = A373260 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9351099524308850549.correct : P9351099524308850549.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373260] [A373260.P9351099524308850549.a, A373260.P8467178909391421303.a] [A372573, A372573.P2071645213526061592.a, A373153, A373153.P18185026118129223806.a, A065331, A065331.P8774004989157438008.a, A234045, A234045.P3986611443523231085.a, A006519, A006519.P10435570611646570274.a, A038500, A038500.P18314557775098268376.a, A171977, A171977.P14092944863121073856.a]

end A373260

/-! ## A373260.P9963897259073589110

`1-A373153(3*n+3)^2`
-/

namespace A373260.P9963897259073589110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A373153 (3 * n + 3) ^ 2

end

end A373260.P9963897259073589110

namespace A373260

/-- `1-A373153(3*n+3)^2` -/
def P9963897259073589110.Spec : Prop :=
  ∀ n, P9963897259073589110.a n = A373260 (n + 1)

end A373260

/-! ## A373260.P5483908148208564621

`1-round(sqrt(1+A373153(2*(n+1))))`
-/

namespace A373260.P5483908148208564621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - SequenceMachineLib.roundAway (Real.sqrt (1 + A373153 (2 * (n + 1)) : ℝ))

end

end A373260.P5483908148208564621

namespace A373260

/-- `1-round(sqrt(1+A373153(2*(n+1))))` -/
def P5483908148208564621.Spec : Prop :=
  ∀ n, P5483908148208564621.a n = A373260 (n + 1)

end A373260

/-! ## A373260.P10352314999305981096

`A079978(A372576(n+1)+2)`
-/

namespace A373260.P10352314999305981096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 (A372576 (n + 1) + 2).toNat

end

end A373260.P10352314999305981096

namespace A373260

/-- `A079978(A372576(n+1)+2)` -/
def P10352314999305981096.Spec : Prop :=
  ∀ n, P10352314999305981096.a n = A373260 (n + 1)

end A373260

/-! ## A373260.P4936662678274098202

`A373263(n+1)+A373153(n+1)`
-/

namespace A373260.P4936662678274098202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373263 (n + 1) + A373153 (n + 1)

end

end A373260.P4936662678274098202

namespace A373260

/-- `A373263(n+1)+A373153(n+1)` -/
def P4936662678274098202.Spec : Prop :=
  ∀ n, P4936662678274098202.a n = A373260 (n + 1)

end A373260

/-! ## A373260.P5418364411207091012

`A353350(3*(n+1)/A065330(n+1))`
-/

namespace A373260.P5418364411207091012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353350 (SequenceMachineLib.roundAway (3 * ((n + 1 : ℚ) / (A065330 (n + 1) : ℚ)))).toNat

end

end A373260.P5418364411207091012

namespace A373260

/-- `A353350(3*(n+1)/A065330(n+1))` -/
def P5418364411207091012.Spec : Prop :=
  ∀ n, P5418364411207091012.a n = A373260 (n + 1)

end A373260

/-! ## A373260.P14893527214167588211

`-(A373153(2*(n+1))*A373153(n+1))`
-/

namespace A373260.P14893527214167588211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A373153 (2 * (n + 1)) * A373153 (n + 1))

end

end A373260.P14893527214167588211

namespace A373260

/-- `-(A373153(2*(n+1))*A373153(n+1))` -/
def P14893527214167588211.Spec : Prop :=
  ∀ n, P14893527214167588211.a n = A373260 (n + 1)

end A373260

/-! ## A373260.P3477448698693775028

`A373143(A008600(n+1))`
-/

namespace A373260.P3477448698693775028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373143 (A008600 (n + 1)).toNat

end

end A373260.P3477448698693775028

namespace A373260

/-- `A373143(A008600(n+1))` -/
def P3477448698693775028.Spec : Prop :=
  ∀ n, P3477448698693775028.a n = A373260 (n + 1)

end A373260

/-! ## A373260.P9860988996506750442

`char[lt[A373153((n+1)²), 0]]`
-/

namespace A373260.P9860988996506750442
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373153 ((n + 1) ^ 2)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A373260.P9860988996506750442

namespace A373260

/-- `char[lt[A373153((n+1)²), 0]]` -/
def P9860988996506750442.Spec : Prop :=
  ∀ n, (P9860988996506750442.a n : ℤ) = A373260 (n + 1)

end A373260

/-! ## A373260.P1170766145629102034

`A374041(2*(n+1)²)`
-/

namespace A373260.P1170766145629102034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374041 (2 * (n + 1) ^ 2)

end

end A373260.P1170766145629102034

namespace A373260

/-- `A374041(2*(n+1)²)` -/
def P1170766145629102034.Spec : Prop :=
  ∀ n, P1170766145629102034.a n = A373260 (n + 1)

end A373260

/-! ## A373260.P8700011296016768291

`A373143((3*(n+1))²)`
-/

namespace A373260.P8700011296016768291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373143 ((3 * (n + 1)) ^ 2)

end

end A373260.P8700011296016768291

namespace A373260

/-- `A373143((3*(n+1))²)` -/
def P8700011296016768291.Spec : Prop :=
  ∀ n, P8700011296016768291.a n = A373260 (n + 1)

end A373260

/-!
# A373261: Numbers k for which A276085(k) == +1 (mod 3), where A276085 is the primorial base log-function.

The programs for A373261, the canonical program `A373261.P9001198650770506129` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373261 has offset 1).

The definition of A373261 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373261.P9001198650770506129

`lt[0, A373153(n+1)]+1`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A373261

/-- `lt[0, A373153(n+1)]+1` -/
def P9001198650770506129.Spec : Prop :=
  ∀ n, (P9001198650770506129.a n : ℤ) = A373261 (n + 1)

theorem P9001198650770506129.correct : P9001198650770506129.Spec := by
  intro n
  simp only [A373261, Nat.add_sub_cancel]

end A373261

/-! ## A373261.P8699844813320871888

`eq[1, A373153(1+n)]+1`
-/

namespace A373261.P8699844813320871888
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373153 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A373261.P8699844813320871888

namespace A373261

/-- `eq[1, A373153(1+n)]+1` -/
def P8699844813320871888.Spec : Prop :=
  ∀ n, (P8699844813320871888.a n : ℤ) = A373261 (n + 1)

end A373261

/-! ## A373261.P12533044601223607476

`eq[1, A373260(1+n)]+1`
-/

namespace A373261.P12533044601223607476
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373260 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A373261.P12533044601223607476

namespace A373261

/-- `eq[1, A373260(1+n)]+1` -/
def P12533044601223607476.Spec : Prop :=
  ∀ n, (P12533044601223607476.a n : ℤ) = A373261 (n + 1)

end A373261

/-! ## A373261.P1126639988497827305

`eq[1, A373263(2*(n+1))]+1`
-/

namespace A373261.P1126639988497827305
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373263 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A373261.P1126639988497827305

namespace A373261

/-- `eq[1, A373263(2*(n+1))]+1` -/
def P1126639988497827305.Spec : Prop :=
  ∀ n, (P1126639988497827305.a n : ℤ) = A373261 (n + 1)

end A373261

/-! ## A373261.P9884622108831157957

`filter[A344180(n), A373260(#)]`
-/

namespace A373261.P9884622108831157957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373260 (f1 j).toNat = 1) n)

end

end A373261.P9884622108831157957

namespace A373261

/-- `filter[A344180(n), A373260(#)]` -/
def P9884622108831157957.Spec : Prop :=
  ∀ n, P9884622108831157957.a n = A373261 (n + 1)

end A373261

/-! ## A373261.P15040040624349391660

`eq[A372573(2*(n+1)), A372573(n+1)]+1`
-/

namespace A373261.P15040040624349391660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372573 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372573 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A373261.P15040040624349391660

namespace A373261

/-- `eq[A372573(2*(n+1)), A372573(n+1)]+1` -/
def P15040040624349391660.Spec : Prop :=
  ∀ n, (P15040040624349391660.a n : ℤ) = A373261 (n + 1)

end A373261

/-! ## A373261.P6706860774898614678

`eq[1, A372573(3*(n+1))]+1`
-/

namespace A373261.P6706860774898614678
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372573 (3 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A373261.P6706860774898614678

namespace A373261

/-- `eq[1, A372573(3*(n+1))]+1` -/
def P6706860774898614678.Spec : Prop :=
  ∀ n, (P6706860774898614678.a n : ℤ) = A373261 (n + 1)

end A373261

/-! ## A373261.P15962804500718247147

`filter[A118672(n+1), A373260(#)]`
-/

namespace A373261.P15962804500718247147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118672 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373260 (f1 j).toNat = 1) n)

end

end A373261.P15962804500718247147

namespace A373261

/-- `filter[A118672(n+1), A373260(#)]` -/
def P15962804500718247147.Spec : Prop :=
  ∀ n, P15962804500718247147.a n = A373261 (n + 1)

end A373261

/-! ## A373261.P13794535440973652741

`eq[1, A372576(n+1)%3]+1`
-/

namespace A373261.P13794535440973652741
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A372576 (n + 1)) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A373261.P13794535440973652741

namespace A373261

/-- `eq[1, A372576(n+1)%3]+1` -/
def P13794535440973652741.Spec : Prop :=
  ∀ n, (P13794535440973652741.a n : ℤ) = A373261 (n + 1)

end A373261

/-! ## A373261.P15363161271468671850

`filter[A047229(n+2), A373260(#)]`
-/

namespace A373261.P15363161271468671850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047229 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373260 (f1 j).toNat = 1) n)

end

end A373261.P15363161271468671850

namespace A373261

/-- `filter[A047229(n+2), A373260(#)]` -/
def P15363161271468671850.Spec : Prop :=
  ∀ n, P15363161271468671850.a n = A373261 (n + 1)

end A373261

/-! ## A373261.P16661627711041159105

`filter[A389634(n+1), A373260(#)]`
-/

namespace A373261.P16661627711041159105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389634 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373260 (f1 j).toNat = 1) n)

end

end A373261.P16661627711041159105

namespace A373261

/-- `filter[A389634(n+1), A373260(#)]` -/
def P16661627711041159105.Spec : Prop :=
  ∀ n, P16661627711041159105.a n = A373261 (n + 1)

end A373261

/-! ## A373261.P2082507896784015459

`filter[A324560(n+1), A373260(#)]`
-/

namespace A373261.P2082507896784015459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324560 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373260 (f1 j).toNat = 1) n)

end

end A373261.P2082507896784015459

namespace A373261

/-- `filter[A324560(n+1), A373260(#)]` -/
def P2082507896784015459.Spec : Prop :=
  ∀ n, P2082507896784015459.a n = A373261 (n + 1)

end A373261

/-! ## A373261.P12505296620592303304

`filter[A391342(n+1), A373260(#)]`
-/

namespace A373261.P12505296620592303304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391342 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373260 (f1 j).toNat = 1) n)

end

end A373261.P12505296620592303304

namespace A373261

/-- `filter[A391342(n+1), A373260(#)]` -/
def P12505296620592303304.Spec : Prop :=
  ∀ n, P12505296620592303304.a n = A373261 (n + 1)

end A373261

/-! ## A373261.P17089698725577915765

`filter[A080671(n+1), A373260(#)]`
-/

namespace A373261.P17089698725577915765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080671 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373260 (f1 j).toNat = 1) n)

end

end A373261.P17089698725577915765

namespace A373261

/-- `filter[A080671(n+1), A373260(#)]` -/
def P17089698725577915765.Spec : Prop :=
  ∀ n, P17089698725577915765.a n = A373261 (n + 1)

end A373261

/-! ## A373261.P10253168199034049117

`filter[A080672(n+1), A373260(#)]`
-/

namespace A373261.P10253168199034049117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080672 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373260 (f1 j).toNat = 1) n)

end

end A373261.P10253168199034049117

namespace A373261

/-- `filter[A080672(n+1), A373260(#)]` -/
def P10253168199034049117.Spec : Prop :=
  ∀ n, P10253168199034049117.a n = A373261 (n + 1)

end A373261

/-! ## A373261.P5101260837106901351

`filter[A070331(n+1), A373260(#)]`
-/

namespace A373261.P5101260837106901351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070331 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373260 (f1 j).toNat = 1) n)

end

end A373261.P5101260837106901351

namespace A373261

/-- `filter[A070331(n+1), A373260(#)]` -/
def P5101260837106901351.Spec : Prop :=
  ∀ n, P5101260837106901351.a n = A373261 (n + 1)

end A373261

/-! ## A373261.P7273152554121371425

`filter[A151988(n+1), A373260(#)]`
-/

namespace A373261.P7273152554121371425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151988 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373260 (f1 j).toNat = 1) n)

end

end A373261.P7273152554121371425

namespace A373261

/-- `filter[A151988(n+1), A373260(#)]` -/
def P7273152554121371425.Spec : Prop :=
  ∀ n, P7273152554121371425.a n = A373261 (n + 1)

end A373261

/-! ## A373261.P9983689085208883565

`filter[A047226(n+2), A373260(#)]`
-/

namespace A373261.P9983689085208883565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047226 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373260 (f1 j).toNat = 1) n)

end

end A373261.P9983689085208883565

namespace A373261

/-- `filter[A047226(n+2), A373260(#)]` -/
def P9983689085208883565.Spec : Prop :=
  ∀ n, P9983689085208883565.a n = A373261 (n + 1)

end A373261

/-! ## A373261.P10432230687029468215

`filter[A047248(n+2), A373260(#)]`
-/

namespace A373261.P10432230687029468215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047248 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373260 (f1 j).toNat = 1) n)

end

end A373261.P10432230687029468215

namespace A373261

/-- `filter[A047248(n+2), A373260(#)]` -/
def P10432230687029468215.Spec : Prop :=
  ∀ n, P10432230687029468215.a n = A373261 (n + 1)

end A373261

/-! ## A373261.P8572636250731562579

`filter[A226946(n+1), A373260(#)]`
-/

namespace A373261.P8572636250731562579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226946 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373260 (f1 j).toNat = 1) n)

end

end A373261.P8572636250731562579

namespace A373261

/-- `filter[A226946(n+1), A373260(#)]` -/
def P8572636250731562579.Spec : Prop :=
  ∀ n, P8572636250731562579.a n = A373261 (n + 1)

end A373261

/-!
# A373262: Numbers k for which A276085(k) == -1 (mod 3), where A276085 is the primorial base log-function.

The programs for A373262, the canonical program `A373262.P3920179608283670955` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373262 has offset 1).

The definition of A373262 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373262.P3920179608283670955

`lt[A373153(n+1), 0]+1`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A373262

/-- `lt[A373153(n+1), 0]+1` -/
def P3920179608283670955.Spec : Prop :=
  ∀ n, (P3920179608283670955.a n : ℤ) = A373262 (n + 1)

theorem P3920179608283670955.correct : P3920179608283670955.Spec := by
  intro n
  simp only [A373262, Nat.add_sub_cancel]

end A373262

/-! ## A373262.P15007486958846300714

`eq[1, A373263(n+1)]+1`
-/

namespace A373262.P15007486958846300714
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373263 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A373262.P15007486958846300714

namespace A373262

/-- `eq[1, A373263(n+1)]+1` -/
def P15007486958846300714.Spec : Prop :=
  ∀ n, (P15007486958846300714.a n : ℤ) = A373262 (n + 1)

end A373262

/-! ## A373262.P13572116115570378134

`eq[-1, A373153(1+n)]+1`
-/

namespace A373262.P13572116115570378134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373153 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A373262.P13572116115570378134

namespace A373262

/-- `eq[-1, A373153(1+n)]+1` -/
def P13572116115570378134.Spec : Prop :=
  ∀ n, (P13572116115570378134.a n : ℤ) = A373262 (n + 1)

end A373262

/-! ## A373262.P6327143649623757199

`eq[1, A372573(2*(n+1))]+1`
-/

namespace A373262.P6327143649623757199
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372573 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A373262.P6327143649623757199

namespace A373262

/-- `eq[1, A372573(2*(n+1))]+1` -/
def P6327143649623757199.Spec : Prop :=
  ∀ n, (P6327143649623757199.a n : ℤ) = A373262 (n + 1)

end A373262

/-! ## A373262.P4880916552493626856

`filter[A344180(n), A373263(#)]`
-/

namespace A373262.P4880916552493626856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373263 (f1 j).toNat = 1) n)

end

end A373262.P4880916552493626856

namespace A373262

/-- `filter[A344180(n), A373263(#)]` -/
def P4880916552493626856.Spec : Prop :=
  ∀ n, P4880916552493626856.a n = A373262 (n + 1)

end A373262

/-! ## A373262.P3339472299340627723

`lt[A372573(n+1), A372573(2*(n+1))]+1`
-/

namespace A373262.P3339472299340627723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372573 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372573 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A373262.P3339472299340627723

namespace A373262

/-- `lt[A372573(n+1), A372573(2*(n+1))]+1` -/
def P3339472299340627723.Spec : Prop :=
  ∀ n, (P3339472299340627723.a n : ℤ) = A373262 (n + 1)

end A373262

/-! ## A373262.P9899193375236990718

`eq[1, A373260(3*(n+1))]+1`
-/

namespace A373262.P9899193375236990718
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373260 (3 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A373262.P9899193375236990718

namespace A373262

/-- `eq[1, A373260(3*(n+1))]+1` -/
def P9899193375236990718.Spec : Prop :=
  ∀ n, (P9899193375236990718.a n : ℤ) = A373262 (n + 1)

end A373262

/-! ## A373262.P1801562226773297487

`eq[A374133(3*(n+2)), A374133(n+2)]+2`
-/

namespace A373262.P1801562226773297487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374133 (3 * (n + 2))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374133 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A373262.P1801562226773297487

namespace A373262

/-- `eq[A374133(3*(n+2)), A374133(n+2)]+2` -/
def P1801562226773297487.Spec : Prop :=
  ∀ n, (P1801562226773297487.a n : ℤ) = A373262 (n + 1)

end A373262

/-! ## A373262.P15697854142462223960

`filter[A092486(n), A373263(#)]`
-/

namespace A373262.P15697854142462223960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092486 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373263 (f1 j).toNat = 1) n)

end

end A373262.P15697854142462223960

namespace A373262

/-- `filter[A092486(n), A373263(#)]` -/
def P15697854142462223960.Spec : Prop :=
  ∀ n, P15697854142462223960.a n = A373262 (n + 1)

end A373262

/-! ## A373262.P18103986795631859769

`filter[A355200(n+1), A373263(#)]`
-/

namespace A373262.P18103986795631859769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355200 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373263 (f1 j).toNat = 1) n)

end

end A373262.P18103986795631859769

namespace A373262

/-- `filter[A355200(n+1), A373263(#)]` -/
def P18103986795631859769.Spec : Prop :=
  ∀ n, P18103986795631859769.a n = A373262 (n + 1)

end A373262

/-! ## A373262.P9185633544503803884

`filter[A059267(n+1), A373263(#)]`
-/

namespace A373262.P9185633544503803884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059267 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373263 (f1 j).toNat = 1) n)

end

end A373262.P9185633544503803884

namespace A373262

/-- `filter[A059267(n+1), A373263(#)]` -/
def P9185633544503803884.Spec : Prop :=
  ∀ n, P9185633544503803884.a n = A373262 (n + 1)

end A373262

/-! ## A373262.P17353363344235199765

`filter[A366288(n+1), A373263(#)]`
-/

namespace A373262.P17353363344235199765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366288 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373263 (f1 j).toNat = 1) n)

end

end A373262.P17353363344235199765

namespace A373262

/-- `filter[A366288(n+1), A373263(#)]` -/
def P17353363344235199765.Spec : Prop :=
  ∀ n, P17353363344235199765.a n = A373262 (n + 1)

end A373262

/-! ## A373262.P3982006180273357280

`filter[A047229(n+2), A373263(#)]`
-/

namespace A373262.P3982006180273357280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047229 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373263 (f1 j).toNat = 1) n)

end

end A373262.P3982006180273357280

namespace A373262

/-- `filter[A047229(n+2), A373263(#)]` -/
def P3982006180273357280.Spec : Prop :=
  ∀ n, P3982006180273357280.a n = A373262 (n + 1)

end A373262

/-! ## A373262.P10313977201720143701

`filter[A389634(n+1), A373263(#)]`
-/

namespace A373262.P10313977201720143701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389634 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373263 (f1 j).toNat = 1) n)

end

end A373262.P10313977201720143701

namespace A373262

/-- `filter[A389634(n+1), A373263(#)]` -/
def P10313977201720143701.Spec : Prop :=
  ∀ n, P10313977201720143701.a n = A373262 (n + 1)

end A373262

/-! ## A373262.P11125123376459310600

`filter[A391342(n+1), A373263(#)]`
-/

namespace A373262.P11125123376459310600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391342 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373263 (f1 j).toNat = 1) n)

end

end A373262.P11125123376459310600

namespace A373262

/-- `filter[A391342(n+1), A373263(#)]` -/
def P11125123376459310600.Spec : Prop :=
  ∀ n, P11125123376459310600.a n = A373262 (n + 1)

end A373262

/-! ## A373262.P3028832728481337163

`filter[A080671(n+1), A373263(#)]`
-/

namespace A373262.P3028832728481337163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080671 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373263 (f1 j).toNat = 1) n)

end

end A373262.P3028832728481337163

namespace A373262

/-- `filter[A080671(n+1), A373263(#)]` -/
def P3028832728481337163.Spec : Prop :=
  ∀ n, P3028832728481337163.a n = A373262 (n + 1)

end A373262

/-! ## A373262.P716924951771573245

`filter[A080672(n+1), A373263(#)]`
-/

namespace A373262.P716924951771573245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080672 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373263 (f1 j).toNat = 1) n)

end

end A373262.P716924951771573245

namespace A373262

/-- `filter[A080672(n+1), A373263(#)]` -/
def P716924951771573245.Spec : Prop :=
  ∀ n, P716924951771573245.a n = A373262 (n + 1)

end A373262

/-! ## A373262.P3481346961909652118

`filter[A070331(n+1), A373263(#)]`
-/

namespace A373262.P3481346961909652118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070331 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373263 (f1 j).toNat = 1) n)

end

end A373262.P3481346961909652118

namespace A373262

/-- `filter[A070331(n+1), A373263(#)]` -/
def P3481346961909652118.Spec : Prop :=
  ∀ n, P3481346961909652118.a n = A373262 (n + 1)

end A373262

/-! ## A373262.P11953284638729467340

`filter[A151988(n+1), A373263(#)]`
-/

namespace A373262.P11953284638729467340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151988 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373263 (f1 j).toNat = 1) n)

end

end A373262.P11953284638729467340

namespace A373262

/-- `filter[A151988(n+1), A373263(#)]` -/
def P11953284638729467340.Spec : Prop :=
  ∀ n, P11953284638729467340.a n = A373262 (n + 1)

end A373262

/-! ## A373262.P8613508112291071585

`filter[A025020(n+1), A373263(#)]`
-/

namespace A373262.P8613508112291071585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025020 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373263 (f1 j).toNat = 1) n)

end

end A373262.P8613508112291071585

namespace A373262

/-- `filter[A025020(n+1), A373263(#)]` -/
def P8613508112291071585.Spec : Prop :=
  ∀ n, P8613508112291071585.a n = A373262 (n + 1)

end A373262

/-!
# A373263: a(n) = 1 if A276085(n) == -1 (mod 3), otherwise 0, where A276085 is the primorial base log-function.

The programs for A373263, the canonical program `A373263.P11936545737331509118` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373263 has offset 1).

The definition of A373263 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A372573, A373260, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373263.P11936545737331509118

`1-(A372573(n+1)+A373260(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A373263

/-- `1-(A372573(n+1)+A373260(n+1))` -/
def P11936545737331509118.Spec : Prop :=
  ∀ n, P11936545737331509118.a n = A373263 (n + 1)

theorem P11936545737331509118.correct : P11936545737331509118.Spec := by
  intro n
  simp only [A373263, Nat.add_sub_cancel]

end A373263

/-! ## A373263.P10718343078790436867

`A372573(2*(1+n))`
-/

namespace A373263.P10718343078790436867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372573 (2 * (1 + n))

end

end A373263.P10718343078790436867

namespace A373263

/-- `A372573(2*(1+n))` -/
def P10718343078790436867.Spec : Prop :=
  ∀ n, P10718343078790436867.a n = A373263 (n + 1)

end A373263

/-! ## A373263.P17228962159482585046

`A373260(3*(1+n))`
-/

namespace A373263.P17228962159482585046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373260 (3 * (1 + n))

end

end A373263.P17228962159482585046

namespace A373263

/-- `A373260(3*(1+n))` -/
def P17228962159482585046.Spec : Prop :=
  ∀ n, P17228962159482585046.a n = A373263 (n + 1)

end A373263

/-! ## A373263.P823404012048546936

`A373143(9*(n+1))`
-/

namespace A373263.P823404012048546936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373143 (9 * (n + 1))

end

end A373263.P823404012048546936

namespace A373263

/-- `A373143(9*(n+1))` -/
def P823404012048546936.Spec : Prop :=
  ∀ n, P823404012048546936.a n = A373263 (n + 1)

end A373263

/-! ## A373263.P12071519867236324147

`A374041(9*(n+1))`
-/

namespace A373263.P12071519867236324147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374041 (9 * (n + 1))

end

end A373263.P12071519867236324147

namespace A373263

/-- `A374041(9*(n+1))` -/
def P12071519867236324147.Spec : Prop :=
  ∀ n, P12071519867236324147.a n = A373263 (n + 1)

end A373263

/-! ## A373263.P541850780816894555

`Δ[fp[A373262(n+1)]]`
-/

namespace A373263.P541850780816894555
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373262 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373263.P541850780816894555

namespace A373263

/-- `Δ[fp[A373262(n+1)]]` -/
def P541850780816894555.Spec : Prop :=
  ∀ n, P541850780816894555.a n = A373263 (n + 1)

end A373263

/-! ## A373263.P6227307494931897759

`1-A373153(2*(n+1))²`
-/

namespace A373263.P6227307494931897759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A373153 (2 * (n + 1)) ^ 2

end

end A373263.P6227307494931897759

namespace A373263

/-- `1-A373153(2*(n+1))²` -/
def P6227307494931897759.Spec : Prop :=
  ∀ n, P6227307494931897759.a n = A373263 (n + 1)

end A373263

/-! ## A373263.P5410299407968383072

`A079978(A372576(n+1)+1)`
-/

namespace A373263.P5410299407968383072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 (A372576 (n + 1) + 1).toNat

end

end A373263.P5410299407968383072

namespace A373263

/-- `A079978(A372576(n+1)+1)` -/
def P5410299407968383072.Spec : Prop :=
  ∀ n, P5410299407968383072.a n = A373263 (n + 1)

end A373263

/-! ## A373263.P3001940936409648413

`A373260(n+1)-A373153(n+1)`
-/

namespace A373263.P3001940936409648413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373260 (n + 1) - A373153 (n + 1)

end

end A373263.P3001940936409648413

namespace A373263

/-- `A373260(n+1)-A373153(n+1)` -/
def P3001940936409648413.Spec : Prop :=
  ∀ n, P3001940936409648413.a n = A373263 (n + 1)

end A373263

/-!
# A373264: a(n) = 1 if n' / gcd(n,n') is of the form 4m+2, otherwise 0, where n' stands for the arithmetic derivative of n, A003415.

The programs for A373264, the canonical program `A373264.P15257868796649964191` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373264 has offset 1).

The definition of A373264 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373264.P15257868796649964191

`A369001(n+1)-A369004(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A373264

/-- `A369001(n+1)-A369004(n+1)` -/
def P15257868796649964191.Spec : Prop :=
  ∀ n, P15257868796649964191.a n = A373264 (n + 1)

theorem P15257868796649964191.correct : P15257868796649964191.Spec := by
  intro n
  simp only [A373264, Nat.add_sub_cancel]

end A373264

/-! ## A373264.P4695742899712638496

`Δ[fp[A373265(n+1)]]`
-/

namespace A373264.P4695742899712638496
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373265 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373264.P4695742899712638496

namespace A373264

/-- `Δ[fp[A373265(n+1)]]` -/
def P4695742899712638496.Spec : Prop :=
  ∀ n, P4695742899712638496.a n = A373264 (n + 1)

end A373264

/-! ## A373264.P7316371796995648505

`char[A373265(1+n)-1]`
-/

namespace A373264.P7316371796995648505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373265 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A373264.P7316371796995648505

namespace A373264

/-- `char[A373265(1+n)-1]` -/
def P7316371796995648505.Spec : Prop :=
  ∀ n, (P7316371796995648505.a n : ℤ) = A373264 (n + 1)

end A373264

/-! ## A373264.P9783221512309254002

`col(A083345(1+n)%4)`
-/

namespace A373264.P9783221512309254002
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (Int.tmod (A083345 (1 + n)) 4).toNat

end

end A373264.P9783221512309254002

namespace A373264

/-- `col(A083345(1+n)%4)` -/
def P9783221512309254002.Spec : Prop :=
  ∀ n, (P9783221512309254002.a n : ℤ) = A373264 (n + 1)

end A373264

/-! ## A373264.P14398236041332879713

`col(A010873(A083345(n+1)))`
-/

namespace A373264.P14398236041332879713
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (A010873 (A083345 (n + 1)).toNat).toNat

end

end A373264.P14398236041332879713

namespace A373264

/-- `col(A010873(A083345(n+1)))` -/
def P14398236041332879713.Spec : Prop :=
  ∀ n, (P14398236041332879713.a n : ℤ) = A373264 (n + 1)

end A373264

/-! ## A373264.P14364072388766964147

`A121262(A083345(n+1)+2)`
-/

namespace A373264.P14364072388766964147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121262 (A083345 (n + 1) + 2).toNat

end

end A373264.P14364072388766964147

namespace A373264

/-- `A121262(A083345(n+1)+2)` -/
def P14364072388766964147.Spec : Prop :=
  ∀ n, P14364072388766964147.a n = A373264 (n + 1)

end A373264

/-! ## A373264.P10246592022334578176

`A369004(9*(n+1))`
-/

namespace A373264.P10246592022334578176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369004 (9 * (n + 1))

end

end A373264.P10246592022334578176

namespace A373264

/-- `A369004(9*(n+1))` -/
def P10246592022334578176.Spec : Prop :=
  ∀ n, P10246592022334578176.a n = A373264 (n + 1)

end A373264

/-! ## A373264.P9797817100217293162

`A369004((n+1)²)-A369004(n+1)`
-/

namespace A373264.P9797817100217293162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369004 ((n + 1) ^ 2) - A369004 (n + 1)

end

end A373264.P9797817100217293162

namespace A373264

/-- `A369004((n+1)²)-A369004(n+1)` -/
def P9797817100217293162.Spec : Prop :=
  ∀ n, P9797817100217293162.a n = A373264 (n + 1)

end A373264

/-! ## A373264.P10350077565649231619

`A253513((2-A083345(n+1))²)`
-/

namespace A373264.P10350077565649231619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253513 ((2 - A083345 (n + 1)) ^ 2).toNat

end

end A373264.P10350077565649231619

namespace A373264

/-- `A253513((2-A083345(n+1))²)` -/
def P10350077565649231619.Spec : Prop :=
  ∀ n, P10350077565649231619.a n = A373264 (n + 1)

end A373264

/-! ## A373264.P913343817922506954

`A253513((A083345(n+1)+2)²)`
-/

namespace A373264.P913343817922506954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253513 ((A083345 (n + 1) + 2) ^ 2).toNat

end

end A373264.P913343817922506954

namespace A373264

/-- `A253513((A083345(n+1)+2)²)` -/
def P913343817922506954.Spec : Prop :=
  ∀ n, P913343817922506954.a n = A373264 (n + 1)

end A373264

/-! ## A373264.P12813019880521539267

`A373266(A276086(A083345((n+1)²)))`
-/

namespace A373264.P12813019880521539267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373266 (A276086 (A083345 ((n + 1) ^ 2)).toNat).toNat

end

end A373264.P12813019880521539267

namespace A373264

/-- `A373266(A276086(A083345((n+1)²)))` -/
def P12813019880521539267.Spec : Prop :=
  ∀ n, P12813019880521539267.a n = A373264 (n + 1)

end A373264

/-!
# A373265: Numbers k such that k' / gcd(k,k') is of the form 4m+2, where k' stands for the arithmetic derivative of k, A003415.

The programs for A373265, the canonical program `A373265.P7136862293357716820` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373265 has offset 1).

The definition of A373265 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8304 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373265.P11900277040235771401

`filter[row(ceil(n/2))+n+1, A373264(#)]`
-/

namespace A373265.P11900277040235771401
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow ⌈(n : ℚ) / 2⌉.toNat + n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373264 (f1 j) = 1) n)

end

end A373265.P11900277040235771401

namespace A373265

/-- `filter[row(ceil(n/2))+n+1, A373264(#)]` -/
def P11900277040235771401.Spec : Prop :=
  ∀ n, (P11900277040235771401.a n : ℤ) = A373265 (n + 1)

end A373265

/-! ## A373265.P12030386135945547659

`filter[A344180(n), A373264(#)]`
-/

namespace A373265.P12030386135945547659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373264 (f1 j).toNat = 1) n)

end

end A373265.P12030386135945547659

namespace A373265

/-- `filter[A344180(n), A373264(#)]` -/
def P12030386135945547659.Spec : Prop :=
  ∀ n, P12030386135945547659.a n = A373265 (n + 1)

end A373265

/-! ## A373265.P7136862293357716820

`eq[1, A373264(n+1)]+1`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A373265

/-- `eq[1, A373264(n+1)]+1` -/
def P7136862293357716820.Spec : Prop :=
  ∀ n, (P7136862293357716820.a n : ℤ) = A373265 (n + 1)

theorem P7136862293357716820.correct : P7136862293357716820.Spec := by
  intro n
  simp only [A373265, Nat.add_sub_cancel]

end A373265

/-! ## A373265.P17329620511960000448

`eq[2, A083345(n+1)%4]+1`
-/

namespace A373265.P17329620511960000448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083345 (n + 1)) 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A373265.P17329620511960000448

namespace A373265

/-- `eq[2, A083345(n+1)%4]+1` -/
def P17329620511960000448.Spec : Prop :=
  ∀ n, (P17329620511960000448.a n : ℤ) = A373265 (n + 1)

end A373265

/-! ## A373265.P1376859089055219210

`filter[A319701(n+1), A373264(#)]`
-/

namespace A373265.P1376859089055219210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319701 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373264 (f1 j).toNat = 1) n)

end

end A373265.P1376859089055219210

namespace A373265

/-- `filter[A319701(n+1), A373264(#)]` -/
def P1376859089055219210.Spec : Prop :=
  ∀ n, P1376859089055219210.a n = A373265 (n + 1)

end A373265

/-! ## A373265.P11133401581140069548

`filter[A319702(n+1), A373264(#)]`
-/

namespace A373265.P11133401581140069548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319702 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373264 (f1 j).toNat = 1) n)

end

end A373265.P11133401581140069548

namespace A373265

/-- `filter[A319702(n+1), A373264(#)]` -/
def P11133401581140069548.Spec : Prop :=
  ∀ n, P11133401581140069548.a n = A373265 (n + 1)

end A373265

/-! ## A373265.P11238020260585133403

`eq[A369004(n+1), A377874(n+1)]+1`
-/

namespace A373265.P11238020260585133403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369004 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377874 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A373265.P11238020260585133403

namespace A373265

/-- `eq[A369004(n+1), A377874(n+1)]+1` -/
def P11238020260585133403.Spec : Prop :=
  ∀ n, (P11238020260585133403.a n : ℤ) = A373265 (n + 1)

end A373265

/-! ## A373265.P4370676781178363452

`lt[A369004(n+1), A373264(n+1)]+1`
-/

namespace A373265.P4370676781178363452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369004 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373264 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A373265.P4370676781178363452

namespace A373265

/-- `lt[A369004(n+1), A373264(n+1)]+1` -/
def P4370676781178363452.Spec : Prop :=
  ∀ n, (P4370676781178363452.a n : ℤ) = A373265 (n + 1)

end A373265

/-! ## A373265.P8411234352010157347

`filter[A368998(n+1), A373264(#)]`
-/

namespace A373265.P8411234352010157347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368998 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373264 (f1 j).toNat = 1) n)

end

end A373265.P8411234352010157347

namespace A373265

/-- `filter[A368998(n+1), A373264(#)]` -/
def P8411234352010157347.Spec : Prop :=
  ∀ n, P8411234352010157347.a n = A373265 (n + 1)

end A373265

/-! ## A373265.P7231335405482847047

`filter[A326202(n+1), A373264(#)]`
-/

namespace A373265.P7231335405482847047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326202 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373264 (f1 j).toNat = 1) n)

end

end A373265.P7231335405482847047

namespace A373265

/-- `filter[A326202(n+1), A373264(#)]` -/
def P7231335405482847047.Spec : Prop :=
  ∀ n, P7231335405482847047.a n = A373265 (n + 1)

end A373265

/-! ## A373265.P14396987624630802266

`filter[A305980(n+1), A373264(#)]`
-/

namespace A373265.P14396987624630802266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305980 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373264 (f1 j).toNat = 1) n)

end

end A373265.P14396987624630802266

namespace A373265

/-- `filter[A305980(n+1), A373264(#)]` -/
def P14396987624630802266.Spec : Prop :=
  ∀ n, P14396987624630802266.a n = A373265 (n + 1)

end A373265

/-! ## A373265.P13063311719140547767

`filter[A322810(n+1), A373264(#)]`
-/

namespace A373265.P13063311719140547767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373264 (f1 j).toNat = 1) n)

end

end A373265.P13063311719140547767

namespace A373265

/-- `filter[A322810(n+1), A373264(#)]` -/
def P13063311719140547767.Spec : Prop :=
  ∀ n, P13063311719140547767.a n = A373265 (n + 1)

end A373265

/-! ## A373265.P17775825583415876201

`filter[A326201(n+1), A373264(#)]`
-/

namespace A373265.P17775825583415876201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326201 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373264 (f1 j).toNat = 1) n)

end

end A373265.P17775825583415876201

namespace A373265

/-- `filter[A326201(n+1), A373264(#)]` -/
def P17775825583415876201.Spec : Prop :=
  ∀ n, P17775825583415876201.a n = A373265 (n + 1)

end A373265

/-! ## A373265.P18313496153151892169

`filter[A369002(n+1), A373264(#)]`
-/

namespace A373265.P18313496153151892169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369002 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373264 (f1 j).toNat = 1) n)

end

end A373265.P18313496153151892169

namespace A373265

/-- `filter[A369002(n+1), A373264(#)]` -/
def P18313496153151892169.Spec : Prop :=
  ∀ n, P18313496153151892169.a n = A373265 (n + 1)

end A373265

/-! ## A373265.P14547294728635294947

`filter[A377873(n+1), A373264(#)]`
-/

namespace A373265.P14547294728635294947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377873 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373264 (f1 j).toNat = 1) n)

end

end A373265.P14547294728635294947

namespace A373265

/-- `filter[A377873(n+1), A373264(#)]` -/
def P14547294728635294947.Spec : Prop :=
  ∀ n, P14547294728635294947.a n = A373265 (n + 1)

end A373265

/-! ## A373265.P16115246830723736298

`filter[A264828(n+1), A373264(#)]`
-/

namespace A373265.P16115246830723736298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264828 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373264 (f1 j).toNat = 1) n)

end

end A373265.P16115246830723736298

namespace A373265

/-- `filter[A264828(n+1), A373264(#)]` -/
def P16115246830723736298.Spec : Prop :=
  ∀ n, P16115246830723736298.a n = A373265 (n + 1)

end A373265

/-! ## A373265.P15868788523071370292

`filter[A235992(n+2), A373264(#)]`
-/

namespace A373265.P15868788523071370292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235992 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373264 (f1 j).toNat = 1) n)

end

end A373265.P15868788523071370292

namespace A373265

/-- `filter[A235992(n+2), A373264(#)]` -/
def P15868788523071370292.Spec : Prop :=
  ∀ n, P15868788523071370292.a n = A373265 (n + 1)

end A373265

/-! ## A373265.P3774982386700434943

`filter[A002808(n+1), A373264(#)]`
-/

namespace A373265.P3774982386700434943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373264 (f1 j).toNat = 1) n)

end

end A373265.P3774982386700434943

namespace A373265

/-- `filter[A002808(n+1), A373264(#)]` -/
def P3774982386700434943.Spec : Prop :=
  ∀ n, P3774982386700434943.a n = A373265 (n + 1)

end A373265

/-! ## A373265.P289831393581721771

`filter[A018252(n+1), A373264(#)]`
-/

namespace A373265.P289831393581721771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373264 (f1 j).toNat = 1) n)

end

end A373265.P289831393581721771

namespace A373265

/-- `filter[A018252(n+1), A373264(#)]` -/
def P289831393581721771.Spec : Prop :=
  ∀ n, P289831393581721771.a n = A373265 (n + 1)

end A373265

/-! ## A373265.P14526878893510734134

`filter[A003159(n+1), A373264(#)]`
-/

namespace A373265.P14526878893510734134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003159 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373264 (f1 j).toNat = 1) n)

end

end A373265.P14526878893510734134

namespace A373265

/-- `filter[A003159(n+1), A373264(#)]` -/
def P14526878893510734134.Spec : Prop :=
  ∀ n, P14526878893510734134.a n = A373265 (n + 1)

end A373265

/-!
# A373266: a(n) = 1 if A276085(n) is of the form 8m+4, otherwise 0, where A276085 is the primorial base log-function.

The programs for A373266, the canonical program `A373266.P11769714245437534244` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373266 has offset 1).

The definition of A373266 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A373137, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373266.P11769714245437534244

`A369001(n+1)-A373137(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A373266

/-- `A369001(n+1)-A373137(n+1)` -/
def P11769714245437534244.Spec : Prop :=
  ∀ n, P11769714245437534244.a n = A373266 (n + 1)

theorem P11769714245437534244.correct : P11769714245437534244.Spec := by
  intro n
  simp only [A373266, Nat.add_sub_cancel]

end A373266

/-! ## A373266.P14610730961451899094

`A373137(9*(n+1))`
-/

namespace A373266.P14610730961451899094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373137 (9 * (n + 1))

end

end A373266.P14610730961451899094

namespace A373266

/-- `A373137(9*(n+1))` -/
def P14610730961451899094.Spec : Prop :=
  ∀ n, P14610730961451899094.a n = A373266 (n + 1)

end A373266

/-! ## A373266.P14944567648230376866

`Δ[fp[A373267(n+1)]]`
-/

namespace A373266.P14944567648230376866
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373267 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373266.P14944567648230376866

namespace A373266

/-- `Δ[fp[A373267(n+1)]]` -/
def P14944567648230376866.Spec : Prop :=
  ∀ n, P14944567648230376866.a n = A373266 (n + 1)

end A373266

/-! ## A373266.P13412538666383366375

`char[A373267(1+n)-1]`
-/

namespace A373266.P13412538666383366375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373267 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A373266.P13412538666383366375

namespace A373266

/-- `char[A373267(1+n)-1]` -/
def P13412538666383366375.Spec : Prop :=
  ∀ n, (P13412538666383366375.a n : ℤ) = A373266 (n + 1)

end A373266

/-! ## A373266.P4500158004430492323

`and(1, A373377(n+1)+1)-A373137(n+1)`
-/

namespace A373266.P4500158004430492323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A373377 (n + 1) + 1) - A373137 (n + 1)

end

end A373266.P4500158004430492323

namespace A373266

/-- `and(1, A373377(n+1)+1)-A373137(n+1)` -/
def P4500158004430492323.Spec : Prop :=
  ∀ n, P4500158004430492323.a n = A373266 (n + 1)

end A373266

/-! ## A373266.P5874672763899530666

`A035263(n+1)-(A373141(n+1)+A373137(n+1))`
-/

namespace A373266.P5874672763899530666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035263 (n + 1) - (A373141 (n + 1) + A373137 (n + 1))

end

end A373266.P5874672763899530666

namespace A373266

/-- `A035263(n+1)-(A373141(n+1)+A373137(n+1))` -/
def P5874672763899530666.Spec : Prop :=
  ∀ n, P5874672763899530666.a n = A373266 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5874672763899530666.correct : P5874672763899530666.Spec := by
  intro n
  simp only [A373266, Nat.add_sub_cancel, A373266.P5874672763899530666.a, A373266.P11769714245437534244.a, A035263, A035263.P6825362395192920526.a, A369001, A369001.P2904300838152435751.a, A373137, A373137.P12052186236849325634.a, A373141, A373141.P12083770546413304913.a, A000035, A000035.P2023072528413494694.a, A001511, A001511.P17146462531039486101.a, A059841, A059841.P7264174615531153985.a, A083345, A083345.P17056663291398447745.a, A253513, A253513.P7768194327896133816.a, A372576, A372576.P10992458721375840572.a, A006519, A006519.P10435570611646570274.a, A276085, A276085.P15454204715786806768.a, A342001, A342001.P4805983025243635594.a, A369008, A369008.P206606723966136315.a, A002110, A002110.P13704446489392701398.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A003557, A003557.P6364735403900941810.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, A067029, A067029.P8935409760018782162.a, A085731, A085731.P17818604226734037125.a, A171977, A171977.P14092944863121073856.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A373266

/-! ## A373266.P7275436047528462420

`A373137((n+1)²)-A373137(n+1)`
-/

namespace A373266.P7275436047528462420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373137 ((n + 1) ^ 2) - A373137 (n + 1)

end

end A373266.P7275436047528462420

namespace A373266

/-- `A373137((n+1)²)-A373137(n+1)` -/
def P7275436047528462420.Spec : Prop :=
  ∀ n, P7275436047528462420.a n = A373266 (n + 1)

end A373266

/-! ## A373266.P11741454604088752873

`A064911(gcd(A000079(n), A276085(n+1)))`
-/

namespace A373266.P11741454604088752873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064911 (Int.gcd (A000079 n) (A276085 (n + 1)))

end

end A373266.P11741454604088752873

namespace A373266

/-- `A064911(gcd(A000079(n), A276085(n+1)))` -/
def P11741454604088752873.Spec : Prop :=
  ∀ n, P11741454604088752873.a n = A373266 (n + 1)

end A373266

/-!
# A373267: Numbers k for which A276085(k) is of the form 8m+4, where A276085 is the primorial base log-function.

The programs for A373267, the canonical program `A373267.P2578606794001800641` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373267 has offset 1).

The definition of A373267 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8323 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373267.P16507228741117135992

`filter[A344180(n), A373266(#)]`
-/

namespace A373267.P16507228741117135992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373266 (f1 j).toNat = 1) n)

end

end A373267.P16507228741117135992

namespace A373267

/-- `filter[A344180(n), A373266(#)]` -/
def P16507228741117135992.Spec : Prop :=
  ∀ n, P16507228741117135992.a n = A373267 (n + 1)

end A373267

/-! ## A373267.P2578606794001800641

`eq[1, A373266(n+1)]+1`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A373267

/-- `eq[1, A373266(n+1)]+1` -/
def P2578606794001800641.Spec : Prop :=
  ∀ n, (P2578606794001800641.a n : ℤ) = A373267 (n + 1)

theorem P2578606794001800641.correct : P2578606794001800641.Spec := by
  intro n
  simp only [A373267, Nat.add_sub_cancel]

end A373267

/-! ## A373267.P8044683081082382840

`eq[2, A374132(n+2)]+2`
-/

namespace A373267.P8044683081082382840
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374132 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A373267.P8044683081082382840

namespace A373267

/-- `eq[2, A374132(n+2)]+2` -/
def P8044683081082382840.Spec : Prop :=
  ∀ n, (P8044683081082382840.a n : ℤ) = A373267 (n + 1)

end A373267

/-! ## A373267.P13001932432287651331

`filter[A319701(n+1), A373266(#)]`
-/

namespace A373267.P13001932432287651331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319701 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373266 (f1 j).toNat = 1) n)

end

end A373267.P13001932432287651331

namespace A373267

/-- `filter[A319701(n+1), A373266(#)]` -/
def P13001932432287651331.Spec : Prop :=
  ∀ n, P13001932432287651331.a n = A373267 (n + 1)

end A373267

/-! ## A373267.P491701581791459366

`filter[A319702(n+1), A373266(#)]`
-/

namespace A373267.P491701581791459366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319702 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373266 (f1 j).toNat = 1) n)

end

end A373267.P491701581791459366

namespace A373267

/-- `filter[A319702(n+1), A373266(#)]` -/
def P491701581791459366.Spec : Prop :=
  ∀ n, P491701581791459366.a n = A373267 (n + 1)

end A373267

/-! ## A373267.P8562967430138609092

`lt[A063524(n), A373266(n+1)]+1`
-/

namespace A373267.P8562967430138609092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373266 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A373267.P8562967430138609092

namespace A373267

/-- `lt[A063524(n), A373266(n+1)]+1` -/
def P8562967430138609092.Spec : Prop :=
  ∀ n, (P8562967430138609092.a n : ℤ) = A373267 (n + 1)

end A373267

/-! ## A373267.P14763841438185843718

`filter[A368998(n+1), A373266(#)]`
-/

namespace A373267.P14763841438185843718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368998 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373266 (f1 j).toNat = 1) n)

end

end A373267.P14763841438185843718

namespace A373267

/-- `filter[A368998(n+1), A373266(#)]` -/
def P14763841438185843718.Spec : Prop :=
  ∀ n, P14763841438185843718.a n = A373267 (n + 1)

end A373267

/-! ## A373267.P10977053252602318621

`filter[A326202(n+1), A373266(#)]`
-/

namespace A373267.P10977053252602318621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326202 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373266 (f1 j).toNat = 1) n)

end

end A373267.P10977053252602318621

namespace A373267

/-- `filter[A326202(n+1), A373266(#)]` -/
def P10977053252602318621.Spec : Prop :=
  ∀ n, P10977053252602318621.a n = A373267 (n + 1)

end A373267

/-! ## A373267.P8232495793883307107

`filter[A305980(n+1), A373266(#)]`
-/

namespace A373267.P8232495793883307107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305980 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373266 (f1 j).toNat = 1) n)

end

end A373267.P8232495793883307107

namespace A373267

/-- `filter[A305980(n+1), A373266(#)]` -/
def P8232495793883307107.Spec : Prop :=
  ∀ n, P8232495793883307107.a n = A373267 (n + 1)

end A373267

/-! ## A373267.P7125569867484908333

`filter[A322810(n+1), A373266(#)]`
-/

namespace A373267.P7125569867484908333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373266 (f1 j).toNat = 1) n)

end

end A373267.P7125569867484908333

namespace A373267

/-- `filter[A322810(n+1), A373266(#)]` -/
def P7125569867484908333.Spec : Prop :=
  ∀ n, P7125569867484908333.a n = A373267 (n + 1)

end A373267

/-! ## A373267.P5579766938548154841

`filter[A326201(n+1), A373266(#)]`
-/

namespace A373267.P5579766938548154841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326201 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373266 (f1 j).toNat = 1) n)

end

end A373267.P5579766938548154841

namespace A373267

/-- `filter[A326201(n+1), A373266(#)]` -/
def P5579766938548154841.Spec : Prop :=
  ∀ n, P5579766938548154841.a n = A373267 (n + 1)

end A373267

/-! ## A373267.P371723643244388039

`filter[A369002(n+1), A373266(#)]`
-/

namespace A373267.P371723643244388039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369002 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373266 (f1 j).toNat = 1) n)

end

end A373267.P371723643244388039

namespace A373267

/-- `filter[A369002(n+1), A373266(#)]` -/
def P371723643244388039.Spec : Prop :=
  ∀ n, P371723643244388039.a n = A373267 (n + 1)

end A373267

/-! ## A373267.P12285221041469871256

`filter[A377873(n+1), A373266(#)]`
-/

namespace A373267.P12285221041469871256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377873 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373266 (f1 j).toNat = 1) n)

end

end A373267.P12285221041469871256

namespace A373267

/-- `filter[A377873(n+1), A373266(#)]` -/
def P12285221041469871256.Spec : Prop :=
  ∀ n, P12285221041469871256.a n = A373267 (n + 1)

end A373267

/-! ## A373267.P17938307192512134979

`filter[A264828(n+1), A373266(#)]`
-/

namespace A373267.P17938307192512134979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264828 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373266 (f1 j).toNat = 1) n)

end

end A373267.P17938307192512134979

namespace A373267

/-- `filter[A264828(n+1), A373266(#)]` -/
def P17938307192512134979.Spec : Prop :=
  ∀ n, P17938307192512134979.a n = A373267 (n + 1)

end A373267

/-! ## A373267.P8831372049786031509

`filter[A235992(n+2), A373266(#)]`
-/

namespace A373267.P8831372049786031509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235992 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373266 (f1 j).toNat = 1) n)

end

end A373267.P8831372049786031509

namespace A373267

/-- `filter[A235992(n+2), A373266(#)]` -/
def P8831372049786031509.Spec : Prop :=
  ∀ n, P8831372049786031509.a n = A373267 (n + 1)

end A373267

/-! ## A373267.P9061997428498046377

`filter[A002808(n+1), A373266(#)]`
-/

namespace A373267.P9061997428498046377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373266 (f1 j).toNat = 1) n)

end

end A373267.P9061997428498046377

namespace A373267

/-- `filter[A002808(n+1), A373266(#)]` -/
def P9061997428498046377.Spec : Prop :=
  ∀ n, P9061997428498046377.a n = A373267 (n + 1)

end A373267

/-! ## A373267.P79566203009320467

`filter[A018252(n+1), A373266(#)]`
-/

namespace A373267.P79566203009320467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373266 (f1 j).toNat = 1) n)

end

end A373267.P79566203009320467

namespace A373267

/-- `filter[A018252(n+1), A373266(#)]` -/
def P79566203009320467.Spec : Prop :=
  ∀ n, P79566203009320467.a n = A373267 (n + 1)

end A373267

/-! ## A373267.P5506416746471068946

`filter[A003159(n+1), A373266(#)]`
-/

namespace A373267.P5506416746471068946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003159 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373266 (f1 j).toNat = 1) n)

end

end A373267.P5506416746471068946

namespace A373267

/-- `filter[A003159(n+1), A373266(#)]` -/
def P5506416746471068946.Spec : Prop :=
  ∀ n, P5506416746471068946.a n = A373267 (n + 1)

end A373267

/-! ## A373267.P5634392685351437874

`filter[A024352(n+1), A373266(#)]`
-/

namespace A373267.P5634392685351437874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024352 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373266 (f1 j).toNat = 1) n)

end

end A373267.P5634392685351437874

namespace A373267

/-- `filter[A024352(n+1), A373266(#)]` -/
def P5634392685351437874.Spec : Prop :=
  ∀ n, P5634392685351437874.a n = A373267 (n + 1)

end A373267

/-! ## A373267.P15107846620714439630

`filter[A107750(n+1), A373266(#)]`
-/

namespace A373267.P15107846620714439630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107750 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373266 (f1 j).toNat = 1) n)

end

end A373267.P15107846620714439630

namespace A373267

/-- `filter[A107750(n+1), A373266(#)]` -/
def P15107846620714439630.Spec : Prop :=
  ∀ n, P15107846620714439630.a n = A373267 (n + 1)

end A373267

/-!
# A373269: T(n,k) is the number of different multiplicities in the k-th partition of n in graded reverse lexicographic ordering (A080577).

The programs for A373269, there is no canonical definition to state claims against.
-/

/-! ## A373269.P372487991203768380

`A115623(n+1)-A373241(n+1)`
-/

namespace A373269.P372487991203768380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115623 (n + 1) - A373241 (n + 1)

end

end A373269.P372487991203768380

/-! ## A373269.P3822239544413940921

`A071625(A129129(n+1))`
-/

namespace A373269.P3822239544413940921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071625 (A129129 (n + 1)).toNat

end

end A373269.P3822239544413940921

/-! ## A373269.P17043134983221766834

`A323022(A063008(n+1))`
-/

namespace A373269.P17043134983221766834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323022 (A063008 (n + 1)).toNat

end

end A373269.P17043134983221766834

/-! ## A373269.P18088471764592564491

`A354579(A114994(n+1))`
-/

namespace A373269.P18088471764592564491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354579 (A114994 (n + 1)).toNat

end

end A373269.P18088471764592564491

/-! ## A373269.P13067305118232431549

`A080577(A102462(A329874(A072811(n+1))))`
-/

namespace A373269.P13067305118232431549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080577 (A102462 (A329874 (A072811 (n + 1)).toNat).toNat).toNat

end

end A373269.P13067305118232431549

/-!
# A373270: Triangle read by rows: T(n,k) is the sum for all integer partitions of n of length k of the number of different multiplicities.

The programs for A373270, there is no canonical definition to state claims against.
-/

/-! ## A373270.P17173492333391469957

`A092905(n)-A373242(n+1)`
-/

namespace A373270.P17173492333391469957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092905 n - A373242 (n + 1)

end

end A373270.P17173492333391469957

/-! ## A373270.P15619670922625003965

`A259324(n-A056944(n))-A373242(n+1)`
-/

namespace A373270.P15619670922625003965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259324 ((n : ℤ) - A056944 n).toNat - A373242 (n + 1)

end

end A373270.P15619670922625003965

/-! ## A373270.P14680486730272611778

`A259324(2*A057944(n)-n)-A373242(n+1)`
-/

namespace A373270.P14680486730272611778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259324 (2 * A057944 n - (n : ℤ)).toNat - A373242 (n + 1)

end

end A373270.P14680486730272611778

/-! ## A373270.P15012184211018310767

`A259324(1-A158405(n+1)+n)-A373242(n+1)`
-/

namespace A373270.P15012184211018310767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259324 (1 - A158405 (n + 1) + (n : ℤ)).toNat - A373242 (n + 1)

end

end A373270.P15012184211018310767

/-! ## A373270.P9740196714173275562

`A259324(A057944(n)-A002262(n))-A373242(n+1)`
-/

namespace A373270.P9740196714173275562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259324 (A057944 n - A002262 n).toNat - A373242 (n + 1)

end

end A373270.P9740196714173275562

/-!
# A373271: a(n) = sum for all integer partitions of n of the number of distinct multiplicities in each partition.

The programs for A373271, there is no canonical definition to state claims against.
-/

/-! ## A373271.P13441885944621971789

`A000070(n)-A373243(n+1)`
-/

namespace A373271.P13441885944621971789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000070 n - A373243 (n + 1)

end

end A373271.P13441885944621971789

/-! ## A373271.P5225370926039924742

`∑[A000041(n)]-A373243(n+1)`
-/

namespace A373271.P5225370926039924742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A373243 (n + 1)

end

end A373271.P5225370926039924742

/-! ## A373271.P11200792117313911551

`A247431(A065462(n+1))`
-/

namespace A373271.P11200792117313911551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247431 (A065462 (n + 1)).toNat

end

end A373271.P11200792117313911551

/-! ## A373271.P6673452075050701037

`A195098(A227566(n))`
-/

namespace A373271.P6673452075050701037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195098 (A227566 (n + 61)).toNat

end

end A373271.P6673452075050701037

/-!
# A373272: Triangle read by rows: T(n,k) = sum of all distinct multiplicities in the integer partitions of n with k parts.

The programs for A373272, there is no canonical definition to state claims against.
-/

/-! ## A373272.P3190282158248574797

`A007720(A059369(n+1))`
-/

namespace A373272.P3190282158248574797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007720 (A059369 (n + 1)).toNat

end

end A373272.P3190282158248574797

/-! ## A373272.P11438019659429528543

`A167287(A213800(n+1))`
-/

namespace A373272.P11438019659429528543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167287 (A213800 (n + 1)).toNat

end

end A373272.P11438019659429528543

/-! ## A373272.P13937991766577097948

`A182628(A187618(n)+A182665(n+1))`
-/

namespace A373272.P13937991766577097948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182628 (A187618 n + A182665 (n + 1)).toNat

end

end A373272.P13937991766577097948

/-!
# A373275: a(n) = Sum_{d|n} (-1)^(d-1) * 2^(n/d-1).

The programs for A373275, the canonical program `A373275.P6486594606769868910` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373275 has offset 1).

The definition of A373275 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373275.P6486594606769868910

`∑{d}[n+1, (-1)^(#-1)*2^((n+1)/#-1)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373275

/-- `∑{d}[n+1, (-1)^(#-1)*2^((n+1)/#-1)]` -/
def P6486594606769868910.Spec : Prop :=
  ∀ n, P6486594606769868910.a n = (A373275 (n + 1) : ℝ)

end A373275

/-! ## A373275.P6798155004229607742

`Δ[xor(a(n-1), A034729(n))]` with `a(0)=0`
-/

namespace A373275.P6798155004229607742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  Int.xor (f1 (n - 1)) (A034729 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A373275.P6798155004229607742

namespace A373275

/-- `Δ[xor(a(n-1), A034729(n))]` -/
def P6798155004229607742.Spec : Prop :=
  ∀ n, P6798155004229607742.a n = A373275 (n + 1)

end A373275

/-! ## A373275.P16423949237641383397

`Δ[A175879(n)]`
-/

namespace A373275.P16423949237641383397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175879 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A373275.P16423949237641383397

namespace A373275

/-- `Δ[A175879(n)]` -/
def P16423949237641383397.Spec : Prop :=
  ∀ n, P16423949237641383397.a n = A373275 (n + 1)

end A373275

/-! ## A373275.P15386854061928125838

`A175879(n+1)-A175879(n)`
-/

namespace A373275.P15386854061928125838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175879 (n + 1) - A175879 n

end

end A373275.P15386854061928125838

namespace A373275

/-- `A175879(n+1)-A175879(n)` -/
def P15386854061928125838.Spec : Prop :=
  ∀ n, P15386854061928125838.a n = A373275 (n + 1)

end A373275

/-! ## A373275.P4487487527200316919

`Δ[A371976(record[A365279(n)])]`
-/

namespace A373275.P4487487527200316919
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365279 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371976 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A373275.P4487487527200316919

namespace A373275

/-- `Δ[A371976(record[A365279(n)])]` -/
def P4487487527200316919.Spec : Prop :=
  ∀ n, P4487487527200316919.a n = A373275 (n + 1)

end A373275

/-!
# A373276: a(n) = Sum_{d|n} (-1)^(d-1) * 3^(n/d-1).

The programs for A373276, the canonical program `A373276.P18445858224069224769` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373276 has offset 1).

The definition of A373276 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373276.P18445858224069224769

`∑{d}[n+1, (-1)^(#-1)*3^((n+1)/#-1)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373276

/-- `∑{d}[n+1, (-1)^(#-1)*3^((n+1)/#-1)]` -/
def P18445858224069224769.Spec : Prop :=
  ∀ n, P18445858224069224769.a n = (A373276 (n + 1) : ℝ)

end A373276

/-! ## A373276.P12958201184050263855

`A000006(A000016(n+1)*A161905(n+1))`
-/

namespace A373276.P12958201184050263855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000006 (A000016 (n + 1) * A161905 (n + 1)).toNat

end

end A373276.P12958201184050263855

namespace A373276

/-- `A000006(A000016(n+1)*A161905(n+1))` -/
def P12958201184050263855.Spec : Prop :=
  ∀ n, P12958201184050263855.a n = A373276 (n + 1)

end A373276

/-!
# A373277: Number of monic irreducible polynomials over GF(7) with fixed nonzero trace.

The programs for A373277, there is no canonical definition to state claims against.
-/

/-! ## A373277.P8426911833320868531

`record[A110540(A167499(n)+2)]`
-/

namespace A373277.P8426911833320868531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110540 (A167499 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373277.P8426911833320868531

/-! ## A373277.P4326156821262582918

`A320072(n+1)/A000120(A081367(n))`
-/

namespace A373277.P4326156821262582918
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A320072 (n + 1) : ℚ) / (A000120 (A081367 n).toNat : ℚ)

end

end A373277.P4326156821262582918

/-!
# A373279: Expansion of Sum_{k>=0} x^(3^k) / (1 - 3*x^(3^k)).

The programs for A373279, the canonical program `A373279.P11473354882696235237` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373279 has offset 1).

The definition of A373279 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A046211, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373279.P11473354882696235237

`∑{d}[n+1, #*A046211(#)]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A373279

/-- `∑{d}[n+1, #*A046211(#)]` -/
def P11473354882696235237.Spec : Prop :=
  ∀ n, P11473354882696235237.a n = A373279 (n + 1)

theorem P11473354882696235237.correct : P11473354882696235237.Spec := by
  intro n
  simp only [A373279, Nat.add_sub_cancel]

end A373279

/-! ## A373279.P10574090034108966360

`∑{d}[n+1, A034741(#)*A051064((n+1)/#)]`
-/

namespace A373279.P10574090034108966360
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A034741 d * A051064 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A373279.P10574090034108966360

namespace A373279

/-- `∑{d}[n+1, A034741(#)*A051064((n+1)/#)]` -/
def P10574090034108966360.Spec : Prop :=
  ∀ n, P10574090034108966360.a n = A373279 (n + 1)

end A373279

/-! ## A373279.P14889796649480526603

`∑{d}[n+1, A034730(#)*A156277((n+1)/#)]`
-/

namespace A373279.P14889796649480526603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A034730 d * A156277 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A373279.P14889796649480526603

namespace A373279

/-- `∑{d}[n+1, A034730(#)*A156277((n+1)/#)]` -/
def P14889796649480526603.Spec : Prop :=
  ∀ n, P14889796649480526603.a n = A373279 (n + 1)

end A373279

/-! ## A373279.P4749532148668850352

`A007814(A033453(n))+3^n`
-/

namespace A373279.P4749532148668850352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A033453 n).toNat + (3 ^ n : ℤ)

end

end A373279.P4749532148668850352

namespace A373279

/-- `A007814(A033453(n))+3^n` -/
def P4749532148668850352.Spec : Prop :=
  ∀ n, P4749532148668850352.a n = A373279 (n + 1)

end A373279

/-!
# A373280: Expansion of Sum_{k>=0} x^(4^k) / (1 - 4*x^(4^k)).

The programs for A373280, the canonical program `A373280.P16964894581792831006` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373280 has offset 1).

The definition of A373280 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 167 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373280.P13992849695739965545

`∑{d}[n+1, A339684(#)*A355689((n+1)/#)]`
-/

namespace A373280.P13992849695739965545
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A339684 d * A355689 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A373280.P13992849695739965545

namespace A373280

/-- `∑{d}[n+1, A339684(#)*A355689((n+1)/#)]` -/
def P13992849695739965545.Spec : Prop :=
  ∀ n, P13992849695739965545.a n = A373280 (n + 1)

end A373280

/-! ## A373280.P16964894581792831006

`∑{d}[n+1, A115362(#-1)*A295505((n+1)/#)]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A373280

/-- `∑{d}[n+1, A115362(#-1)*A295505((n+1)/#)]` -/
def P16964894581792831006.Spec : Prop :=
  ∀ n, P16964894581792831006.a n = A373280 (n + 1)

theorem P16964894581792831006.correct : P16964894581792831006.Spec := by
  intro n
  simp only [A373280, Nat.add_sub_cancel]

end A373280

/-! ## A373280.P11102726324102493947

`A239261(A357195(n+1))+A000302(n)`
-/

namespace A373280.P11102726324102493947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239261 (A357195 (n + 1)).toNat + A000302 n

end

end A373280.P11102726324102493947

namespace A373280

/-- `A239261(A357195(n+1))+A000302(n)` -/
def P11102726324102493947.Spec : Prop :=
  ∀ n, P11102726324102493947.a n = A373280 (n + 1)

end A373280

/-! ## A373280.P7146694126460013653

`A091064(A068424(3*n+2))+A000079(n)²`
-/

namespace A373280.P7146694126460013653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091064 (A068424 (3 * n + 2)).toNat + A000079 n ^ 2

end

end A373280.P7146694126460013653

namespace A373280

/-- `A091064(A068424(3*n+2))+A000079(n)²` -/
def P7146694126460013653.Spec : Prop :=
  ∀ n, P7146694126460013653.a n = A373280 (n + 1)

end A373280

/-! ## A373280.P17826043402345671745

`A091064(A068424(3*n+2))+A000079(2*n)`
-/

namespace A373280.P17826043402345671745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091064 (A068424 (3 * n + 2)).toNat + A000079 (2 * n)

end

end A373280.P17826043402345671745

namespace A373280

/-- `A091064(A068424(3*n+2))+A000079(2*n)` -/
def P17826043402345671745.Spec : Prop :=
  ∀ n, P17826043402345671745.a n = A373280 (n + 1)

end A373280

/-!
# A373281: Expansion of Sum_{k>=0} x^(5^k) / (1 - 5*x^(5^k)).

The programs for A373281, the canonical program `A373281.P14728433294096842931` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373281 has offset 1).

The definition of A373281 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A054662, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373281.P14728433294096842931

`∑{d}[n+1, #*A054662(#)]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A373281

/-- `∑{d}[n+1, #*A054662(#)]` -/
def P14728433294096842931.Spec : Prop :=
  ∀ n, P14728433294096842931.a n = A373281 (n + 1)

theorem P14728433294096842931.correct : P14728433294096842931.Spec := by
  intro n
  simp only [A373281, Nat.add_sub_cancel]

end A373281

/-! ## A373281.P13452111074385285743

`A025442(A000085(n+1))+A000351(n)`
-/

namespace A373281.P13452111074385285743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025442 (A000085 (n + 1)).toNat + A000351 n

end

end A373281.P13452111074385285743

namespace A373281

/-- `A025442(A000085(n+1))+A000351(n)` -/
def P13452111074385285743.Spec : Prop :=
  ∀ n, P13452111074385285743.a n = A373281 (n + 1)

end A373281

/-! ## A373281.P13876466685775003367

`A007920(A078224(n+1))+A000351(n)`
-/

namespace A373281.P13876466685775003367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007920 (A078224 (n + 1)).toNat + A000351 n

end

end A373281.P13876466685775003367

namespace A373281

/-- `A007920(A078224(n+1))+A000351(n)` -/
def P13876466685775003367.Spec : Prop :=
  ∀ n, P13876466685775003367.a n = A373281 (n + 1)

end A373281

/-! ## A373281.P11870578251217033192

`A222118(A062559(3*n+2)+A227590(n+1))+5^n`
-/

namespace A373281.P11870578251217033192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222118 (A062559 (3 * n + 2) + A227590 (n + 1)).toNat + (5 ^ n : ℤ)

end

end A373281.P11870578251217033192

namespace A373281

/-- `A222118(A062559(3*n+2)+A227590(n+1))+5^n` -/
def P11870578251217033192.Spec : Prop :=
  ∀ n, P11870578251217033192.a n = A373281 (n + 1)

end A373281

/-! ## A373281.P6433403508174211554

`A339165(n)^10^n+5^n`
-/

namespace A373281.P6433403508174211554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339165 n ^ 10 ^ n + (5 ^ n : ℤ)

end

end A373281.P6433403508174211554

namespace A373281

/-- `A339165(n)^10^n+5^n` -/
def P6433403508174211554.Spec : Prop :=
  ∀ n, P6433403508174211554.a n = A373281 (n + 1)

end A373281

/-!
# A373282: Expansion of Sum_{k>=0} x^(6^k) / (1 - 6*x^(6^k)).

The programs for A373282, there is no canonical definition to state claims against.
-/

/-! ## A373282.P12151478815632708214

`A033043(A065205(n+1)+A000079(n))`
-/

namespace A373282.P12151478815632708214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033043 (A065205 (n + 1) + A000079 n).toNat

end

end A373282.P12151478815632708214

/-! ## A373282.P5247861788348417658

`A086010(n)+6^A062399(n)`
-/

namespace A373282.P5247861788348417658
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A086010 n : ℚ) + (6 : ℚ) ^ (A062399 n : ℤ)

end

end A373282.P5247861788348417658

/-! ## A373282.P1574637059031688760

`A359475(A007689(n))+6^n`
-/

namespace A373282.P1574637059031688760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359475 (A007689 n).toNat + (6 ^ n : ℤ)

end

end A373282.P1574637059031688760

/-! ## A373282.P10803403889429086076

`A083919(A216923(n+1))+6^n`
-/

namespace A373282.P10803403889429086076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083919 (A216923 (n + 1)).toNat + (6 ^ n : ℤ)

end

end A373282.P10803403889429086076

/-! ## A373282.P8814468737397565719

`A376514(A001333(n+1))+6^n`
-/

namespace A373282.P8814468737397565719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376514 (A001333 (n + 1)).toNat + (6 ^ n : ℤ)

end

end A373282.P8814468737397565719

/-!
# A373283: Expansion of Sum_{k>=0} x^(7^k) / (1 - 7*x^(7^k)).

The programs for A373283, there is no canonical definition to state claims against.
-/

/-! ## A373283.P72778886776747465

`∑{d}[n+1, #*A373277(#)]`
-/

namespace A373283.P72778886776747465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A373277 d

end

end A373283.P72778886776747465

/-! ## A373283.P16953835130312809684

`A185709(A056363(n))+7^n`
-/

namespace A373283.P16953835130312809684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185709 (A056363 n).toNat + (7 ^ n : ℤ)

end

end A373283.P16953835130312809684

/-! ## A373283.P12793221588994833104

`A010894((6-n)²)+A000420(n)`
-/

namespace A373283.P12793221588994833104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010894 (((6 - (n : ℤ)) ^ 2).toNat + 21) + A000420 n

end

end A373283.P12793221588994833104

/-! ## A373283.P13087457556960555147

`A089484(A210216(3*(n+1)))%2+7^n`
-/

namespace A373283.P13087457556960555147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A089484 (A210216 (3 * (n + 1))).toNat) 2 + (7 ^ n : ℤ)

end

end A373283.P13087457556960555147

/-! ## A373283.P10523666713760626987

`A034491(n)-floor(sqrt(A172444(2*(n+2))+1))%2`
-/

namespace A373283.P10523666713760626987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034491 n - Int.tmod (Int.sqrt (A172444 (2 * (n + 2)) + 1)) 2

end

end A373283.P10523666713760626987

/-!
# A373284: Number of permutations of {1, 2, 3, ..., n} that result in a final value of 0 by repeatedly iterating the process of "subtracting if the next item is greater or equal, otherwise adding" until there's only one number left.

The programs for A373284, there is no canonical definition to state claims against.
-/

/-! ## A373284.P14889089915311259088

`A002265(A393578(n+1)+n)`
-/

namespace A373284.P14889089915311259088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A393578 (n + 1) + (n : ℤ)).toNat

end

end A373284.P14889089915311259088

/-!
# A373287: Perfect powers such that the two numbers before and the two numbers after are squarefree.

The programs for A373287, there is no canonical definition to state claims against.
-/

/-! ## A373287.P10550633501368031500

`∩[A124143(n+1), A349521(n+1)]`
-/

namespace A373287.P10550633501368031500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124143 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349521 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373287.P10550633501368031500

/-!
# A373289: Triangle read by rows: for 1 <= k <= n, T(n,k) is a number with n binary digits and binary weight k whose sum of decimal digits is least; in case of a tie, choose the least such number.

The programs for A373289, there is no canonical definition to state claims against.
-/

/-! ## A373289.P6758995326213195142

`A380806(n+1)+A339927(A095303(2*n+3))`
-/

namespace A373289.P6758995326213195142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380806 (n + 1) + A339927 (A095303 (2 * n + 3)).toNat

end

end A373289.P6758995326213195142

/-! ## A373289.P2622173095311447035

`∑[A000196(A004737(2^n))]`
-/

namespace A373289.P2622173095311447035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A004737 (2 ^ n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A373289.P2622173095311447035

/-!
# A373291: Least perfect power of n containing some decimal digit of n.

The programs for A373291, there is no canonical definition to state claims against.
-/

/-! ## A373291.P16300208240207889920

`(n+1)^A253600(n+1)`
-/

namespace A373291.P16300208240207889920
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (A253600 (n + 1) : ℤ)

end

end A373291.P16300208240207889920

/-!
# A373292: Expansion of 1/(1 - x/(1 - 8*x^3)^(1/4)).

The programs for A373292, there is no canonical definition to state claims against.
-/

/-! ## A373292.P1966029520790247784

`or(A007318(n), A162343(A131090(n)))`
-/

namespace A373292.P1966029520790247784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A007318 n) (A162343 (A131090 n).toNat)

end

end A373292.P1966029520790247784

/-! ## A373292.P14009346983768524667

`or(A109449(n), A162343(A131090(n)))`
-/

namespace A373292.P14009346983768524667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A109449 n) (A162343 (A131090 n).toNat)

end

end A373292.P14009346983768524667

/-! ## A373292.P2657682661062303635

`A309247(A091565(n))`
-/

namespace A373292.P2657682661062303635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309247 (A091565 n).toNat

end

end A373292.P2657682661062303635

/-! ## A373292.P16133319240276420749

`A357409(A371458(n))`
-/

namespace A373292.P16133319240276420749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357409 (A371458 n).toNat

end

end A373292.P16133319240276420749

/-! ## A373292.P4362431398772929938

`A377482(A393181(n))`
-/

namespace A373292.P4362431398772929938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377482 (A393181 n).toNat

end

end A373292.P4362431398772929938

/-!
# A373293: Number of edge covers of the fan graph F_{n,3}.

The programs for A373293, the canonical program `A373293.P11612267397813151893` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373293 has offset 1).

The definition of A373293 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373293.P11852923166035265629

`ogf((16-22x+42x^2)/(1-11x+31x^2-21x^3))`
-/

namespace A373293.P11852923166035265629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [16, -22, 42] [1, -11, 31, -21] n

end

end A373293.P11852923166035265629

namespace A373293

/-- `ogf((16-22x+42x^2)/(1-11x+31x^2-21x^3))` -/
def P11852923166035265629.Spec : Prop :=
  ∀ n, P11852923166035265629.a n = A373293 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11852923166035265629.correct : P11852923166035265629.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A373293, Nat.add_sub_cancel, A373293.P11852923166035265629.a, A373293.P11612267397813151893.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A373293

/-! ## A373293.P11612267397813151893

`4*7^(n+1)-5*3^(n+1)+3`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373293

/-- `4*7^(n+1)-5*3^(n+1)+3` -/
def P11612267397813151893.Spec : Prop :=
  ∀ n, P11612267397813151893.a n = A373293 (n + 1)

theorem P11612267397813151893.correct : P11612267397813151893.Spec := by
  intro n
  simp only [A373293, Nat.add_sub_cancel]

end A373293

/-!
# A373294: a(n) is the number of n-digit primes that have at least one zero among their digits (A056709).

The programs for A373294, there is no canonical definition to state claims against.
-/

/-! ## A373294.P14992394565760226256

`Δ[A091644(A028310(n))]`
-/

namespace A373294.P14992394565760226256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091644 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A373294.P14992394565760226256

/-! ## A373294.P4628826139220401769

`A091644(n+1)-A091644(A028310(n))`
-/

namespace A373294.P4628826139220401769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091644 (n + 1) - A091644 (A028310 n).toNat

end

end A373294.P4628826139220401769

/-! ## A373294.P7838095980183727744

`A091644(n+1)-A091644(A233583(n+1))`
-/

namespace A373294.P7838095980183727744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091644 (n + 1) - A091644 (A233583 (n + 1)).toNat

end

end A373294.P7838095980183727744

/-!
# A373295: Expansion of 1/Product_{k>=1} (1 - x^k)^(valuation(k,4) + 1).

The programs for A373295, there is no canonical definition to state claims against.
-/

/-! ## A373295.P13177781297776708937

`A318027(n)+A131576(A173779(n))`
-/

namespace A373295.P13177781297776708937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318027 n + A131576 (A173779 n).toNat

end

end A373295.P13177781297776708937

/-! ## A373295.P17982124869465857113

`or(A010054(A029804(n+1)), A318027(n))`
-/

namespace A373295.P17982124869465857113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A010054 (A029804 (n + 1)).toNat) (A318027 n)

end

end A373295.P17982124869465857113

/-! ## A373295.P13467344756344151279

`A225859(A238865(n))`
-/

namespace A373295.P13467344756344151279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225859 (A238865 n).toNat

end

end A373295.P13467344756344151279

/-! ## A373295.P839684792703260629

`A057561(A385011(n))`
-/

namespace A373295.P839684792703260629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057561 (A385011 n).toNat

end

end A373295.P839684792703260629

/-!
# A373296: Euler transform of A055457.

The programs for A373296, there is no canonical definition to state claims against.
-/

/-! ## A373296.P4973591284771718172

`A259899(A391641(n+1))`
-/

namespace A373296.P4973591284771718172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259899 (A391641 (n + 1)).toNat

end

end A373296.P4973591284771718172

/-! ## A373296.P10003327486236684888

`A056556(A037028(n))`
-/

namespace A373296.P10003327486236684888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056556 (A037028 n).toNat

end

end A373296.P10003327486236684888

/-! ## A373296.P16363176022850767749

`A123731(A018060(n))`
-/

namespace A373296.P16363176022850767749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123731 (A018060 n).toNat

end

end A373296.P16363176022850767749

/-! ## A373296.P8996711866236011242

`A105224(A128553(n))`
-/

namespace A373296.P8996711866236011242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105224 (A128553 n).toNat

end

end A373296.P8996711866236011242

/-!
# A373297: Euler transform of A373216.

The programs for A373297, there is no canonical definition to state claims against.
-/

/-! ## A373297.P15938486873199188544

`or(A266775(n), A327051(A343379(2*(n+1))))`
-/

namespace A373297.P15938486873199188544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A266775 n) (A327051 (A343379 (2 * (n + 1))).toNat)

end

end A373297.P15938486873199188544

/-!
# A373298: Euler transform of A373217.

The programs for A373298, there is no canonical definition to state claims against.
-/

/-! ## A373298.P10270950666639129246

`A318274(A323656(n)+n)`
-/

namespace A373298.P10270950666639129246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318274 (A323656 n + (n : ℤ)).toNat

end

end A373298.P10270950666639129246

/-! ## A373298.P7962180882106199333

`A003056(A323656(n)+n+1)`
-/

namespace A373298.P7962180882106199333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A323656 n + (n + 1 : ℤ)).toNat

end

end A373298.P7962180882106199333

/-! ## A373298.P7123675129551102466

`A026813(n)+A000688(A000079(n))`
-/

namespace A373298.P7123675129551102466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026813 n + A000688 (A000079 n).toNat

end

end A373298.P7123675129551102466

/-! ## A373298.P3931691048824035884

`A308927(n)+A001055(A000079(n))`
-/

namespace A373298.P3931691048824035884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308927 n + A001055 (A000079 n).toNat

end

end A373298.P3931691048824035884

/-! ## A373298.P18263761488443792128

`A319472(n)+A000688(A000079(n))`
-/

namespace A373298.P18263761488443792128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319472 n + A000688 (A000079 n).toNat

end

end A373298.P18263761488443792128

/-!
# A373299: Numbers prime(k) such that prime(k) - prime(k-1) = prime(k+2) - prime(k+1).

The programs for A373299, the canonical program `A373299.P1347449349989211872` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373299 has offset 1).

The definition of A373299 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A022885, A151800, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373299.P1347449349989211872

`A151800(A022885(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373299

/-- `A151800(A022885(n+1))` -/
def P1347449349989211872.Spec : Prop :=
  ∀ n, P1347449349989211872.a n = A373299 (n + 1)

theorem P1347449349989211872.correct : P1347449349989211872.Spec := by
  intro n
  simp only [A373299, Nat.add_sub_cancel]

end A373299

/-! ## A373299.P12446365788646629597

`A022885(n+1)+A001223(A022884(n+1))`
-/

namespace A373299.P12446365788646629597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022885 (n + 1) + A001223 (A022884 (n + 1)).toNat

end

end A373299.P12446365788646629597

namespace A373299

/-- `A022885(n+1)+A001223(A022884(n+1))` -/
def P12446365788646629597.Spec : Prop :=
  ∀ n, P12446365788646629597.a n = A373299 (n + 1)

end A373299

/-! ## A373299.P17109546724110498414

`A045319(A022884(n+1))`
-/

namespace A373299.P17109546724110498414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A022884 (n + 1)).toNat

end

end A373299.P17109546724110498414

namespace A373299

/-- `A045319(A022884(n+1))` -/
def P17109546724110498414.Spec : Prop :=
  ∀ n, P17109546724110498414.a n = A373299 (n + 1)

end A373299

/-! ## A373299.P17506106240194438227

`A000040(1+A022884(n+1))`
-/

namespace A373299.P17506106240194438227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (1 + A022884 (n + 1)).toNat

end

end A373299.P17506106240194438227

namespace A373299

/-- `A000040(1+A022884(n+1))` -/
def P17506106240194438227.Spec : Prop :=
  ∀ n, P17506106240194438227.a n = A373299 (n + 1)

end A373299

/-! ## A373299.P12853760838145655826

`A006005(A022884(n+1)+1)`
-/

namespace A373299.P12853760838145655826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (A022884 (n + 1) + 1).toNat

end

end A373299.P12853760838145655826

namespace A373299

/-- `A006005(A022884(n+1)+1)` -/
def P12853760838145655826.Spec : Prop :=
  ∀ n, P12853760838145655826.a n = A373299 (n + 1)

end A373299

/-! ## A373299.P14205665674735576566

`A008578(A022884(n+1)+2)`
-/

namespace A373299.P14205665674735576566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A022884 (n + 1) + 2).toNat

end

end A373299.P14205665674735576566

namespace A373299

/-- `A008578(A022884(n+1)+2)` -/
def P14205665674735576566.Spec : Prop :=
  ∀ n, P14205665674735576566.a n = A373299 (n + 1)

end A373299

/-! ## A373299.P3785048376887929712

`A151799(A263674(n+1))`
-/

namespace A373299.P3785048376887929712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (A263674 (n + 1)).toNat

end

end A373299.P3785048376887929712

namespace A373299

/-- `A151799(A263674(n+1))` -/
def P3785048376887929712.Spec : Prop :=
  ∀ n, P3785048376887929712.a n = A373299 (n + 1)

end A373299

/-! ## A373299.P1572338526427407555

`A003961(A022885(n+1))`
-/

namespace A373299.P1572338526427407555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A022885 (n + 1)).toNat

end

end A373299.P1572338526427407555

namespace A373299

/-- `A003961(A022885(n+1))` -/
def P1572338526427407555.Spec : Prop :=
  ∀ n, P1572338526427407555.a n = A373299 (n + 1)

end A373299

/-! ## A373299.P14162540024233802004

`A002374(A263674(n+1))`
-/

namespace A373299.P14162540024233802004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002374 (A263674 (n + 1)).toNat

end

end A373299.P14162540024233802004

namespace A373299

/-- `A002374(A263674(n+1))` -/
def P14162540024233802004.Spec : Prop :=
  ∀ n, P14162540024233802004.a n = A373299 (n + 1)

end A373299

/-! ## A373299.P16117698860292816516

`A007918(A022885(n+1)+1)`
-/

namespace A373299.P16117698860292816516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007918 (A022885 (n + 1) + 1).toNat

end

end A373299.P16117698860292816516

namespace A373299

/-- `A007918(A022885(n+1)+1)` -/
def P16117698860292816516.Spec : Prop :=
  ∀ n, P16117698860292816516.a n = A373299 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16117698860292816516.correct : P16117698860292816516.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373299] [A373299.P16117698860292816516.a, A373299.P1347449349989211872.a] [A007918, A007918.P9623913995348804173.f2, A007918.P9623913995348804173.f1, A007918.P9623913995348804173.a, A022885, A022885.P9407388956969530620.a, A151800, A151800.P4570031678714564115.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, A022884, A022884.P12664025452067953784.f1, A022884.P12664025452067953784.f2, A022884.P12664025452067953784.a, A001223, A001223.P5034056745985311719.a]

end A373299

/-! ## A373299.P14825682710897655006

`A055377(A105093(n+1))`
-/

namespace A373299.P14825682710897655006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055377 (A105093 (n + 1)).toNat

end

end A373299.P14825682710897655006

namespace A373299

/-- `A055377(A105093(n+1))` -/
def P14825682710897655006.Spec : Prop :=
  ∀ n, P14825682710897655006.a n = A373299 (n + 1)

end A373299

