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
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C049
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C001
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A364300: a(n) = [x^n] 1/(1 + x) * Legendre_P(n, (1 - x)/(1 + x))^(-2) for n >= 0.

The programs for A364300, there is no canonical definition to state claims against.
-/

/-! ## A364300.P16072149360719019245

`A364298(∑[2+n])`
-/

namespace A364300.P16072149360719019245
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364298 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A364300.P16072149360719019245

/-! ## A364300.P6621959727320978275

`record[A104544(n)*A364298(n+1)]`
-/

namespace A364300.P6621959727320978275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104544 n * A364298 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A364300.P6621959727320978275

/-! ## A364300.P11505899167140148025

`record[and(A128132(n+1), A364298(n+1))]`
-/

namespace A364300.P11505899167140148025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A128132 (n + 1)) (A364298 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A364300.P11505899167140148025

/-!
# A364301: a(n) = [x^n] 1/(1 + x) * Legendre_P(n, (1 - x)/(1 + x))^(-n) for n >= 0.

The programs for A364301, there is no canonical definition to state claims against.
-/

/-! ## A364301.P9726799774957269517

`A364298(2*n²+1)`
-/

namespace A364301.P9726799774957269517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364298 (2 * n ^ 2 + 1)

end

end A364301.P9726799774957269517

/-!
# A364302: a(n) = [x^n] 1/(1 + x) * Legendre_P(n, (1 - x)/(1 + x))^(-n-1) for n >= 0.

The programs for A364302, there is no canonical definition to state claims against.
-/

/-! ## A364302.P9797618285174988239

`A364298((n+1)²+n²)`
-/

namespace A364302.P9797618285174988239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364298 ((n + 1) ^ 2 + n ^ 2)

end

end A364302.P9797618285174988239

/-!
# A364305: a(n) = (8*n)!*(5*n)!*(3*n)! / ( (6*n)!*(4*n)!^2*n!^2 ).

The programs for A364305, the canonical program `A364305.P374939516415009892` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A364305 has offset 0).

The definition of A364305 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A364305.P374939516415009892

`A001449(n)*A211421(n)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A364305

/-- `A001449(n)*A211421(n)` -/
def P374939516415009892.Spec : Prop :=
  ∀ n, P374939516415009892.a n = A364305 n

theorem P374939516415009892.correct : P374939516415009892.Spec := by
  intro n
  simp only [A364305]

end A364305

/-! ## A364305.P1102418830923915970

`C(8*n, 2*n)*C(5*n, n)*C(2*n, n)/C(4*n, n)`
-/

namespace A364305.P1102418830923915970
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (8 * n) (2 * n) * Nat.choose (5 * n) n * Nat.choose (2 * n) n : ℚ) / (Nat.choose (4 * n) n : ℚ)

end

end A364305.P1102418830923915970

namespace A364305

/-- `C(8*n, 2*n)*C(5*n, n)*C(2*n, n)/C(4*n, n)` -/
def P1102418830923915970.Spec : Prop :=
  ∀ n, P1102418830923915970.a n = (A364305 n : ℚ)

end A364305

/-!
# A364306: Number of free asymmetrical polyhexes with n cells.

The programs for A364306, there is no canonical definition to state claims against.
-/

/-! ## A364306.P1000883664536890235

`A065710((A068774(n+1)+n+1)*(n+2))`
-/

namespace A364306.P1000883664536890235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065710 ((A068774 (n + 1) + (n + 1 : ℤ)) * (n + 2 : ℤ)).toNat

end

end A364306.P1000883664536890235

/-! ## A364306.P757348067900258700

`A105514(xor(A109153(n), A109155(n)))`
-/

namespace A364306.P757348067900258700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105514 (Int.xor (A109153 n) (A109155 n)).toNat

end

end A364306.P757348067900258700

/-! ## A364306.P9232365664723092595

`A105519(xor(A002413(n), A349427(n)))`
-/

namespace A364306.P9232365664723092595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105519 (Int.xor (A002413 n) (A349427 n)).toNat

end

end A364306.P9232365664723092595

/-!
# A364307: Numbers k such that k, k+1 and k+2 have exactly 2 distinct prime factors.

The programs for A364307, the canonical program `A364307.P8166646294760291665` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A364307 has offset 1).

The definition of A364307 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2404 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A364307.P8166646294760291665

`∩[A006073(n+1), A074851(n+1)]`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A364307

/-- `∩[A006073(n+1), A074851(n+1)]` -/
def P8166646294760291665.Spec : Prop :=
  ∀ n, (P8166646294760291665.a n : ℤ) = A364307 (n + 1)

theorem P8166646294760291665.correct : P8166646294760291665.Spec := by
  intro n
  simp only [A364307, Nat.add_sub_cancel]

end A364307

/-! ## A364307.P16629420111361207124

`∩[A074851(n+1), A207006(n+1)]`
-/

namespace A364307.P16629420111361207124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074851 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207006 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A364307.P16629420111361207124

namespace A364307

/-- `∩[A074851(n+1), A207006(n+1)]` -/
def P16629420111361207124.Spec : Prop :=
  ∀ n, (P16629420111361207124.a n : ℤ) = A364307 (n + 1)

end A364307

/-! ## A364307.P1346538304204937562

`∩[A063464(n+1), A074851(n+1)]`
-/

namespace A364307.P1346538304204937562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063464 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074851 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A364307.P1346538304204937562

namespace A364307

/-- `∩[A063464(n+1), A074851(n+1)]` -/
def P1346538304204937562.Spec : Prop :=
  ∀ n, (P1346538304204937562.a n : ℤ) = A364307 (n + 1)

end A364307

/-! ## A364307.P11872406561417960213

`∩[A006073(n+1), A007774(n+1)]`
-/

namespace A364307.P11872406561417960213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006073 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007774 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A364307.P11872406561417960213

namespace A364307

/-- `∩[A006073(n+1), A007774(n+1)]` -/
def P11872406561417960213.Spec : Prop :=
  ∀ n, (P11872406561417960213.a n : ℤ) = A364307 (n + 1)

end A364307

/-! ## A364307.P14639832142794206157

`∩[A006073(n+1), A030231(n+1)]`
-/

namespace A364307.P14639832142794206157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006073 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030231 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A364307.P14639832142794206157

namespace A364307

/-- `∩[A006073(n+1), A030231(n+1)]` -/
def P14639832142794206157.Spec : Prop :=
  ∀ n, (P14639832142794206157.a n : ℤ) = A364307 (n + 1)

end A364307

/-! ## A364307.P8914590848412742278

`filter[A006073(n+1), A215480(#)]`
-/

namespace A364307.P8914590848412742278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006073 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A215480 (f1 j).toNat = 1) n)

end

end A364307.P8914590848412742278

namespace A364307

/-- `filter[A006073(n+1), A215480(#)]` -/
def P8914590848412742278.Spec : Prop :=
  ∀ n, P8914590848412742278.a n = A364307 (n + 1)

end A364307

/-! ## A364307.P2244883536236906854

`∩[A006073(n+1), A089017(n+1)]`
-/

namespace A364307.P2244883536236906854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006073 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089017 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A364307.P2244883536236906854

namespace A364307

/-- `∩[A006073(n+1), A089017(n+1)]` -/
def P2244883536236906854.Spec : Prop :=
  ∀ n, (P2244883536236906854.a n : ℤ) = A364307 (n + 1)

end A364307

/-!
# A364308: Numbers k such that k, k+1 and k+2 have exactly 3 distinct prime factors.

The programs for A364308, the canonical program `A364308.P6684160361608899668` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A364308 has offset 1).

The definition of A364308 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3762 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A364308.P6684160361608899668

`∩[A006073(n+1), A140077(n+1)]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A364308

/-- `∩[A006073(n+1), A140077(n+1)]` -/
def P6684160361608899668.Spec : Prop :=
  ∀ n, (P6684160361608899668.a n : ℤ) = A364308 (n + 1)

theorem P6684160361608899668.correct : P6684160361608899668.Spec := by
  intro n
  simp only [A364308, Nat.add_sub_cancel]

end A364308

/-! ## A364308.P17640574156784613916

`∩[A140077(n+1)-1, A140077(n+5)]`
-/

namespace A364308.P17640574156784613916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140077 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140077 (n + 5)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A364308.P17640574156784613916

namespace A364308

/-- `∩[A140077(n+1)-1, A140077(n+5)]` -/
def P17640574156784613916.Spec : Prop :=
  ∀ n, (P17640574156784613916.a n : ℤ) = A364308 (n + 1)

end A364308

/-! ## A364308.P15799257292683473022

`∩[A140077(n+1), A023443(A140077(n+2))]`
-/

namespace A364308.P15799257292683473022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140077 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A140077 (n + 2)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A364308.P15799257292683473022

namespace A364308

/-- `∩[A140077(n+1), A023443(A140077(n+2))]` -/
def P15799257292683473022.Spec : Prop :=
  ∀ n, (P15799257292683473022.a n : ℤ) = A364308 (n + 1)

end A364308

/-!
# A364309: Numbers k such that k, k+1 and k+2 have exactly 4 distinct prime factors.

The programs for A364309, there is no canonical definition to state claims against.
-/

/-! ## A364309.P17912956064306074769

`A168628(1+n)-1`
-/

namespace A364309.P17912956064306074769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168628 (1 + n) - 1

end

end A364309.P17912956064306074769

/-! ## A364309.P14599257910103399656

`∩[A140078(n+1)-1, A140078(n+1)]`
-/

namespace A364309.P14599257910103399656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140078 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140078 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A364309.P14599257910103399656

/-!
# A364310: Number T(n,k) of partitions of n into k parts where each block of part i with multiplicity j is marked with a word of length i*j over an n-ary alphabet whose letters appear in alphabetical order and all n letters occur exactly once in the partition; triangle T(n,k), n>=0, 0<=k<=n, read by rows.

The programs for A364310, there is no canonical definition to state claims against.
-/

/-! ## A364310.P9311409981014022365

`A048993(n)-A067898(A020695(n))`
-/

namespace A364310.P9311409981014022365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048993 n - A067898 (A020695 n).toNat

end

end A364310.P9311409981014022365

/-! ## A364310.P15096519734993008852

`A048993(n)-A037134(A212607(n))`
-/

namespace A364310.P15096519734993008852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048993 n - A037134 (A212607 n).toNat

end

end A364310.P15096519734993008852

/-! ## A364310.P13408685773441143278

`A048993(n)-A316866(A374764(n))`
-/

namespace A364310.P13408685773441143278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048993 n - A316866 (A374764 n).toNat

end

end A364310.P13408685773441143278

/-! ## A364310.P16483411350365243343

`and(A048993(n), A147681(A009766(n)))`
-/

namespace A364310.P16483411350365243343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A048993 n) (A147681 (A009766 n).toNat)

end

end A364310.P16483411350365243343

/-! ## A364310.P11061768055148164080

`A048993(n)-A000122(A058959(n+1))`
-/

namespace A364310.P11061768055148164080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048993 n - A000122 (A058959 (n + 1)).toNat

end

end A364310.P11061768055148164080

/-!
# A364311: Lexicographically earliest infinite sequence of nonnegative integers, {a(n)} for n>=0, such that all lines with equations y = a(n)*x + n are in general position.

The programs for A364311, there is no canonical definition to state claims against.
-/

/-! ## A364311.P10872703066303903544

`A231334(1+n)-1`
-/

namespace A364311.P10872703066303903544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231334 (1 + n) - 1

end

end A364311.P10872703066303903544

/-! ## A364311.P4063434038172696363

`A023443(A231334(1+n))`
-/

namespace A364311.P4063434038172696363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A231334 (1 + n)).toNat

end

end A364311.P4063434038172696363

/-! ## A364311.P10713333659767926178

`A351831(A231334(n+1))`
-/

namespace A364311.P10713333659767926178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351831 (A231334 (n + 1)).toNat

end

end A364311.P10713333659767926178

/-!
# A364312: Irregular triangle T read by rows, giving in row n the nonnegative coefficients of polynomials of height n and degree k (of decreasing powers), for k = 1, 2, ..., n-1, used for Cantor's counting of algebraic numbers, written for m = 1, 2, ..., A364313(n), for n >= 2, and for n = 1 the degree is k = 1.

The programs for A364312, there is no canonical definition to state claims against.
-/

/-! ## A364312.P6044800814926727175

`A325195(A144615(n))`
-/

namespace A364312.P6044800814926727175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325195 (A144615 n).toNat

end

end A364312.P6044800814926727175

/-! ## A364312.P2820120521600316877

`A330944(A098859(n)+A000079(n))`
-/

namespace A364312.P2820120521600316877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330944 (A098859 n + A000079 n).toNat

end

end A364312.P2820120521600316877

/-! ## A364312.P11811295972918351278

`A193238(A000040(n+1)*A212804(n))`
-/

namespace A364312.P11811295972918351278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193238 (A000040 (n + 1) * A212804 n).toNat

end

end A364312.P11811295972918351278

/-! ## A364312.P12591835140060484379

`A278216(A061804(n+1))`
-/

namespace A364312.P12591835140060484379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278216 (A061804 (n + 1)).toNat

end

end A364312.P12591835140060484379

/-!
# A364313: Length of row n of the irregular triangle A364312.

The programs for A364313, there is no canonical definition to state claims against.
-/

/-! ## A364313.P13538844258705590474

`or(A001787(n), A275310(n))+1`
-/

namespace A364313.P13538844258705590474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001787 n) (A275310 n) + 1

end

end A364313.P13538844258705590474

/-! ## A364313.P2519533561671148715

`A212058(A219601(n))+A027750(n+1)`
-/

namespace A364313.P2519533561671148715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212058 (A219601 n).toNat + A027750 (n + 1)

end

end A364313.P2519533561671148715

/-! ## A364313.P3996427251397984974

`A212058(A008667(2*n))+A027750(n+1)`
-/

namespace A364313.P3996427251397984974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212058 (A008667 (2 * n)).toNat + A027750 (n + 1)

end

end A364313.P3996427251397984974

/-!
# A364316: Number of real algebraic numbers of Cantor's height n.

The programs for A364316, there is no canonical definition to state claims against.
-/

/-! ## A364316.P4326726161274223510

`ogf((1-x-3x^2+4x^3)/(1-3x-x^2+6x^3))`
-/

namespace A364316.P4326726161274223510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -3, 4] [1, -3, -1, 6] n

end

end A364316.P4326726161274223510

/-! ## A364316.P14726828367519763010

`(n-1)*a(n-2)+8*(n-2)` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A364316.P14726828367519763010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  ((n : ℤ) - 1) * a (n - 2) + 8 * ((n : ℤ) - 2)

end

end A364316.P14726828367519763010

/-! ## A364316.P14922797798638204371

`floor(lt[6, A300751(n+1)]^(n/5))`
-/

namespace A364316.P14922797798638204371
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300751 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℝ) ^ ((n : ℚ) / 5 : ℝ)⌋

end

end A364316.P14922797798638204371

/-!
# A364317: Irregular triangle T read by rows: T(n, k) gives the number of permutations of [n] = {1, 2, ..., n} with a cycle of length m = floor(n/2) + k = A138099(n, k), for 1 <= k <= n - floor(n/2) = ceiling(n/2).

The programs for A364317, the canonical program `A364317.P15545560452963243187` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A364317 has offset 1).

The definition of A364317 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1024 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A364317.P15545560452963243187

`A000267(n)!/A138099(n+1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A364317

/-- `A000267(n)!/A138099(n+1)` -/
def P15545560452963243187.Spec : Prop :=
  ∀ n, P15545560452963243187.a n = (A364317 (n + 1) : ℚ)

end A364317

/-! ## A364317.P8037325105556740046

`A094310(lt[A157521(n), 1]+1)`
-/

namespace A364317.P8037325105556740046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157521 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094310 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1)

end

end A364317.P8037325105556740046

namespace A364317

/-- `A094310(lt[A157521(n), 1]+1)` -/
def P8037325105556740046.Spec : Prop :=
  ∀ n, P8037325105556740046.a n = A364317 (n + 1)

end A364317

/-!
# A364319: a(n) = (A077446(n) + 1)/2 for n >= 0.

The programs for A364319, the canonical program `A364319.P2477563347350556282` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A364319 has offset 0).

The definition of A364319 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A364319.P2477563347350556282

`6*a(n-2)-a(n-4)-2` with `a(0)=0, a(1)=1, a(2)=3, a(3)=6`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A364319

/-- `6*a(n-2)-a(n-4)-2` -/
def P2477563347350556282.Spec : Prop :=
  ∀ n, P2477563347350556282.a n = A364319 n

theorem P2477563347350556282.correct : P2477563347350556282.Spec := by
  intro n
  simp only [A364319]

end A364319

/-! ## A364319.P18343699189289102491

`∑[record[A249576(A106619(n))]]`
-/

namespace A364319.P18343699189289102491
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249576 (A106619 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A364319.P18343699189289102491

namespace A364319

/-- `∑[record[A249576(A106619(n))]]` -/
def P18343699189289102491.Spec : Prop :=
  ∀ n, P18343699189289102491.a n = A364319 n

end A364319

/-! ## A364319.P10147985911691965906

`A216134(n)+1-A006452(n)`
-/

namespace A364319.P10147985911691965906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216134 n + (1 - A006452 n)

end

end A364319.P10147985911691965906

namespace A364319

/-- `A216134(n)+1-A006452(n)` -/
def P10147985911691965906.Spec : Prop :=
  ∀ n, P10147985911691965906.a n = A364319 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10147985911691965906.correct : P10147985911691965906.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A364319] [A364319.P10147985911691965906.a, A364319.P2477563347350556282.a] [A006452, A006452.P10442096349668342578.a, A216134, A216134.P4956538792221097694.a]

end A364319

/-! ## A364319.P9466996289337064288

`∑[A079496(n)]-A216162(2*n)`
-/

namespace A364319.P9466996289337064288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079496 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A216162 (2 * n)

end

end A364319.P9466996289337064288

namespace A364319

/-- `∑[A079496(n)]-A216162(2*n)` -/
def P9466996289337064288.Spec : Prop :=
  ∀ n, P9466996289337064288.a n = A364319 n

end A364319

/-! ## A364319.P15707593575197068364

`∑[A079496(n)]-A266504(A042948(n))/2`
-/

namespace A364319.P15707593575197068364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079496 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) - (A266504 (A042948 n).toNat : ℚ) / 2

end

end A364319.P15707593575197068364

namespace A364319

/-- `∑[A079496(n)]-A266504(A042948(n))/2` -/
def P15707593575197068364.Spec : Prop :=
  ∀ n, P15707593575197068364.a n = (A364319 n : ℚ)

end A364319

/-! ## A364319.P6096018434792342122

`A077442(n)-A124124(n+1)`
-/

namespace A364319.P6096018434792342122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077442 n - A124124 (n + 1)

end

end A364319.P6096018434792342122

namespace A364319

/-- `A077442(n)-A124124(n+1)` -/
def P6096018434792342122.Spec : Prop :=
  ∀ n, P6096018434792342122.a n = A364319 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6096018434792342122.correct : P6096018434792342122.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A364319] [A364319.P6096018434792342122.a, A364319.P2477563347350556282.a] [A077442, A077442.P5365725196135431376.a, A124124, A124124.P2045263938805169186.a]

end A364319

/-! ## A364319.P5763850640612251183

`A006451(n+1)-(A124124(n+1)+A124124(n+1))`
-/

namespace A364319.P5763850640612251183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006451 (n + 1) - (A124124 (n + 1) + A124124 (n + 1))

end

end A364319.P5763850640612251183

namespace A364319

/-- `A006451(n+1)-(A124124(n+1)+A124124(n+1))` -/
def P5763850640612251183.Spec : Prop :=
  ∀ n, P5763850640612251183.a n = A364319 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5763850640612251183.correct : P5763850640612251183.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A364319] [A364319.P5763850640612251183.a, A364319.P2477563347350556282.a] [A006451, A006451.P9202226410721621247.a, A124124, A124124.P2045263938805169186.a]

end A364319

/-! ## A364319.P7003621287717093674

`A154144(n+1)-(A006451(n+1)+A006451(n))`
-/

namespace A364319.P7003621287717093674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154144 (n + 1) - (A006451 (n + 1) + A006451 n)

end

end A364319.P7003621287717093674

namespace A364319

/-- `A154144(n+1)-(A006451(n+1)+A006451(n))` -/
def P7003621287717093674.Spec : Prop :=
  ∀ n, P7003621287717093674.a n = A364319 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7003621287717093674.correct : P7003621287717093674.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A364319] [A364319.P7003621287717093674.a, A364319.P2477563347350556282.a] [A006451, A006451.P9202226410721621247.a, A154144, A154144.P4668697629490694785.a]

end A364319

/-! ## A364319.P321304622855133450

`A154154(n+1)-(A154141(n+1)+A006451(n+1))`
-/

namespace A364319.P321304622855133450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154154 (n + 1) - (A154141 (n + 1) + A006451 (n + 1))

end

end A364319.P321304622855133450

namespace A364319

/-- `A154154(n+1)-(A154141(n+1)+A006451(n+1))` -/
def P321304622855133450.Spec : Prop :=
  ∀ n, P321304622855133450.a n = A364319 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P321304622855133450.correct : P321304622855133450.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A364319] [A364319.P321304622855133450.a, A364319.P2477563347350556282.a] [A006451, A006451.P9202226410721621247.a, A154141, A154141.P15143111333930356715.a, A154154, A154154.P16311721674498044286.a]

end A364319

/-!
# A364322: Number of partitions of 2n with largest part n where each block of part i with multiplicity j is marked with a word of length i*j over a (2n)-ary alphabet whose letters appear in alphabetical order and all 2n letters occur exactly once in the partition.

The programs for A364322, there is no canonical definition to state claims against.
-/

/-! ## A364322.P18366510956769318762

`A364285(C(2*n+1, 2)+n)`
-/

namespace A364322.P18366510956769318762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364285 (Nat.choose (2 * n + 1) 2 + n)

end

end A364322.P18366510956769318762

/-! ## A364322.P9401916689473542601

`A364285(∑[4*n])`
-/

namespace A364322.P9401916689473542601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364285 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A364322.P9401916689473542601

/-!
# A364323: Number of partitions of 2n into n parts where each block of part i with multiplicity j is marked with a word of length i*j over a (2n)-ary alphabet whose letters appear in alphabetical order and all 2n letters occur exactly once in the partition.

The programs for A364323, there is no canonical definition to state claims against.
-/

/-! ## A364323.P6469140631929085776

`A364310(C(2*n+1, 2)+n)`
-/

namespace A364323.P6469140631929085776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364310 (Nat.choose (2 * n + 1) 2 + n)

end

end A364323.P6469140631929085776

/-! ## A364323.P17356502498751558886

`A364310(∑[4*n])`
-/

namespace A364323.P17356502498751558886
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364310 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A364323.P17356502498751558886

/-!
# A364324: a(n) = n!*tribonacci(n+2).

The programs for A364324, the canonical program `A364324.P2265542604978520711` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A364324 has offset 0).

The definition of A364324 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A364324.P2265542604978520711

`A000142(n)*A000073(n+2)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A364324

/-- `A000142(n)*A000073(n+2)` -/
def P2265542604978520711.Spec : Prop :=
  ∀ n, P2265542604978520711.a n = A364324 n

theorem P2265542604978520711.correct : P2265542604978520711.Spec := by
  intro n
  simp only [A364324]

end A364324

/-! ## A364324.P5831566409937112237

`(A089068(n)+1)*n!`
-/

namespace A364324.P5831566409937112237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A089068 n + 1) * (Nat.factorial n : ℤ)

end

end A364324.P5831566409937112237

namespace A364324

/-- `(A089068(n)+1)*n!` -/
def P5831566409937112237.Spec : Prop :=
  ∀ n, P5831566409937112237.a n = A364324 n

end A364324

/-! ## A364324.P12701844519663361675

`A000073(n+2)*n!`
-/

namespace A364324.P12701844519663361675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 (n + 2) * (Nat.factorial n : ℤ)

end

end A364324.P12701844519663361675

namespace A364324

/-- `A000073(n+2)*n!` -/
def P12701844519663361675.Spec : Prop :=
  ∀ n, P12701844519663361675.a n = A364324 n

/-- Found by the tactic `unfold_references`. -/
theorem P12701844519663361675.correct : P12701844519663361675.Spec := by
  intro n
  simp only [A364324, Nat.add_sub_cancel, A364324.P12701844519663361675.a, A364324.P2265542604978520711.a, A000073, A000073.P7141908421961241923.a, A000142, A000142.P3272619076580183195.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A364324

/-! ## A364324.P15284988665525490701

`n!*A213816(2*n+1)`
-/

namespace A364324.P15284988665525490701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A213816 (2 * n + 1)

end

end A364324.P15284988665525490701

namespace A364324

/-- `n!*A213816(2*n+1)` -/
def P15284988665525490701.Spec : Prop :=
  ∀ n, P15284988665525490701.a n = A364324 n

end A364324

/-! ## A364324.P17299322697077556090

`Δ[A008937(n)]*A000142(n)`
-/

namespace A364324.P17299322697077556090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008937 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000142 n

end

end A364324.P17299322697077556090

namespace A364324

/-- `Δ[A008937(n)]*A000142(n)` -/
def P17299322697077556090.Spec : Prop :=
  ∀ n, P17299322697077556090.a n = A364324 n

end A364324

/-! ## A364324.P8740798568914735926

`(A089068(n)+1)*A000142(n)`
-/

namespace A364324.P8740798568914735926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A089068 n + 1) * A000142 n

end

end A364324.P8740798568914735926

namespace A364324

/-- `(A089068(n)+1)*A000142(n)` -/
def P8740798568914735926.Spec : Prop :=
  ∀ n, P8740798568914735926.a n = A364324 n

end A364324

/-! ## A364324.P8258489743964780783

`∑[A001590(n+1)]*A000142(n)`
-/

namespace A364324.P8258489743964780783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001590 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000142 n

end

end A364324.P8258489743964780783

namespace A364324

/-- `∑[A001590(n+1)]*A000142(n)` -/
def P8258489743964780783.Spec : Prop :=
  ∀ n, P8258489743964780783.a n = A364324 n

end A364324

/-! ## A364324.P7183383102414845683

`Δ[A003422(n)]*A000073(n+2)`
-/

namespace A364324.P7183383102414845683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003422 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000073 (n + 2)

end

end A364324.P7183383102414845683

namespace A364324

/-- `Δ[A003422(n)]*A000073(n+2)` -/
def P7183383102414845683.Spec : Prop :=
  ∀ n, P7183383102414845683.a n = A364324 n

end A364324

/-!
# A364325: Underline the k-th digit of a(n), k being the leftmost digit of a(n). This is the lexicographically earliest sequence of distinct terms > 0 such that the succession of underlined digits is the succession of the sequence's digits themselves.

The programs for A364325, there is no canonical definition to state claims against.
-/

/-! ## A364325.P14843758208021031531

`A007089(eq[A234944(n+1), A289438(n+2)])`
-/

namespace A364325.P14843758208021031531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234944 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289438 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007089 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A364325.P14843758208021031531

/-!
# A364326: Underline the k-th digit of a(n), k being the rightmost digit of a(n). This is the lexicographically earliest sequence of distinct terms > 0 such that the succession of the underlined digit is the succession of the sequence's digits themselves.

The programs for A364326, there is no canonical definition to state claims against.
-/

/-! ## A364326.P18088164197029948401

`or(A000001(A102599(n+1)), A305701(n+1))`
-/

namespace A364326.P18088164197029948401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000001 (A102599 (n + 1)).toNat) (A305701 (n + 1))

end

end A364326.P18088164197029948401

/-!
# A364327: Number of endofunctions on [n] such that the number of elements that are mapped to i is either 0 or a divisor of i.

The programs for A364327, there is no canonical definition to state claims against.
-/

/-! ## A364327.P14512883048810470703

`A118849(A048211(n+1))-A117402(n)`
-/

namespace A364327.P14512883048810470703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118849 (A048211 (n + 1)).toNat - A117402 n

end

end A364327.P14512883048810470703

/-!
# A364329: G.f. satisfies A(x) = (1 + x^3) * (1 + x*A(x)^2).

The programs for A364329, there is no canonical definition to state claims against.
-/

/-! ## A364329.P5298883175998660524

`A023193(A150112(n))`
-/

namespace A364329.P5298883175998660524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023193 (A150112 n).toNat

end

end A364329.P5298883175998660524

/-! ## A364329.P5975413976221815570

`A024417(A149489(n))`
-/

namespace A364329.P5975413976221815570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024417 (A149489 n).toNat

end

end A364329.P5975413976221815570

/-! ## A364329.P15875387360306970611

`A141204(A202153(n))`
-/

namespace A364329.P15875387360306970611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141204 (A202153 n).toNat

end

end A364329.P15875387360306970611

/-!
# A364330: G.f. satisfies A(x) = (1 + x^4) * (1 + x*A(x)^2).

The programs for A364330, there is no canonical definition to state claims against.
-/

/-! ## A364330.P4464153498803168576

`A194698(A194691(n))+A000108(n)`
-/

namespace A364330.P4464153498803168576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194698 (A194691 n).toNat + A000108 n

end

end A364330.P4464153498803168576

/-! ## A364330.P14498527447453226921

`A090620(13*A000108(n))`
-/

namespace A364330.P14498527447453226921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090620 (13 * A000108 n).toNat

end

end A364330.P14498527447453226921

/-! ## A364330.P10254832756245012819

`A110656(A102898(n)+n²)`
-/

namespace A364330.P10254832756245012819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110656 (A102898 n + (n ^ 2 : ℤ)).toNat

end

end A364330.P10254832756245012819

/-! ## A364330.P11668574730213962294

`A167025(A000332(n))+A000108(n)`
-/

namespace A364330.P11668574730213962294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167025 (A000332 n).toNat + A000108 n

end

end A364330.P11668574730213962294

/-!
# A364331: G.f. satisfies A(x) = (1 + x*A(x)^2) * (1 + x*A(x)^5).

The programs for A364331, there is no canonical definition to state claims against.
-/

/-! ## A364331.P8148209050361345225

`A005374(A145165(n))+A002275(n)`
-/

namespace A364331.P8148209050361345225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005374 (A145165 n).toNat + A002275 n

end

end A364331.P8148209050361345225

/-!
# A364332: a(n) = f(prime(n)), where f(2) = 0 and for an odd prime p, f(p) = max{f(q)+1: q ranges over all prime factors of p-1}.

The programs for A364332, the canonical program `A364332.P12118188046320296518` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A364332 has offset 1).

The definition of A364332 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1229 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A364332.P5079384469011345160

`A333870(A241195(n+1))`
-/

namespace A364332.P5079384469011345160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333870 (A241195 (n + 1)).toNat

end

end A364332.P5079384469011345160

namespace A364332

/-- `A333870(A241195(n+1))` -/
def P5079384469011345160.Spec : Prop :=
  ∀ n, P5079384469011345160.a n = A364332 (n + 1)

end A364332

/-! ## A364332.P12118188046320296518

`A333870(A006093(n+1))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A364332

/-- `A333870(A006093(n+1))` -/
def P12118188046320296518.Spec : Prop :=
  ∀ n, P12118188046320296518.a n = A364332 (n + 1)

theorem P12118188046320296518.correct : P12118188046320296518.Spec := by
  intro n
  simp only [A364332, Nat.add_sub_cancel]

end A364332

/-!
# A364333: G.f. satisfies A(x) = (1 + x*A(x)^2) * (1 + x*A(x)^6).

The programs for A364333, there is no canonical definition to state claims against.
-/

/-! ## A364333.P12391392301809821727

`A219361(A103885(n))-A048881(n)`
-/

namespace A364333.P12391392301809821727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219361 (A103885 n).toNat - A048881 n

end

end A364333.P12391392301809821727

/-!
# A364334: a(2) = 0; a(n) = a(n-1) + 1 if n is an odd prime; otherwise a(n) = max{a(k) : k is divisor of n, 1 < k < n}.

The programs for A364334, the canonical program `A364334.P7053385915572530638` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A364334 has offset 2).

The definition of A364334 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 111 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A364334.P7053385915572530638

`A333870(n+2)-1`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A364334

/-- `A333870(n+2)-1` -/
def P7053385915572530638.Spec : Prop :=
  ∀ n, P7053385915572530638.a n = A364334 (n + 2)

theorem P7053385915572530638.correct : P7053385915572530638.Spec := by
  intro n
  simp only [A364334, Nat.add_sub_cancel]

end A364334

/-! ## A364334.P13129695865235825271

`A083647(A061395(n+2))`
-/

namespace A364334.P13129695865235825271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083647 (A061395 (n + 2)).toNat

end

end A364334.P13129695865235825271

namespace A364334

/-- `A083647(A061395(n+2))` -/
def P13129695865235825271.Spec : Prop :=
  ∀ n, P13129695865235825271.a n = A364334 (n + 2)

end A364334

/-! ## A364334.P5923946665043025994

`A333870(A003958(2+n))`
-/

namespace A364334.P5923946665043025994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333870 (A003958 (2 + n)).toNat

end

end A364334.P5923946665043025994

namespace A364334

/-- `A333870(A003958(2+n))` -/
def P5923946665043025994.Spec : Prop :=
  ∀ n, P5923946665043025994.a n = A364334 (n + 2)

end A364334

/-! ## A364334.P512024655093895414

`A071823(A078479(A006530(n+2)))`
-/

namespace A364334.P512024655093895414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071823 (A078479 (A006530 (n + 2)).toNat).toNat

end

end A364334.P512024655093895414

namespace A364334

/-- `A071823(A078479(A006530(n+2)))` -/
def P512024655093895414.Spec : Prop :=
  ∀ n, P512024655093895414.a n = A364334 (n + 2)

end A364334

/-! ## A364334.P8679787335487557802

`A001221(A023900(A053191(n+2))²)`
-/

namespace A364334.P8679787335487557802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A023900 (A053191 (n + 2)).toNat ^ 2).toNat

end

end A364334.P8679787335487557802

namespace A364334

/-- `A001221(A023900(A053191(n+2))²)` -/
def P8679787335487557802.Spec : Prop :=
  ∀ n, P8679787335487557802.a n = A364334 (n + 2)

end A364334

/-!
# A364335: G.f. satisfies A(x) = (1 + x*A(x)^3) * (1 + x*A(x)^5).

The programs for A364335, there is no canonical definition to state claims against.
-/

/-! ## A364335.P12434468811637542329

`A037474(A379284(n))`
-/

namespace A364335.P12434468811637542329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037474 (A379284 n).toNat

end

end A364335.P12434468811637542329

/-!
# A364336: G.f. satisfies A(x) = (1 + x) * (1 + x*A(x)^3).

The programs for A364336, the canonical program `A364336.P589422727976292725` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A364336 has offset 0).

The definition of A364336 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A364336.P589422727976292725

`∑{#}[n, C(3*#+1, #)*C(3*#+1, n-#)/(3*#+1)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A364336

/-- `∑{#}[n, C(3*#+1, #)*C(3*#+1, n-#)/(3*#+1)]` -/
def P589422727976292725.Spec : Prop :=
  ∀ n, P589422727976292725.a n = (A364336 n : ℚ)

end A364336

/-!
# A364337: G.f. satisfies A(x) = (1 + x) * (1 + x*A(x)^4).

The programs for A364337, the canonical program `A364337.P18156636188450958020` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A364337 has offset 0).

The definition of A364337 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A364337.P18156636188450958020

`∑{#}[n, C(4*#+1, #)*C(4*#+1, n-#)/(4*#+1)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A364337

/-- `∑{#}[n, C(4*#+1, #)*C(4*#+1, n-#)/(4*#+1)]` -/
def P18156636188450958020.Spec : Prop :=
  ∀ n, P18156636188450958020.a n = (A364337 n : ℚ)

end A364337

/-!
# A364338: G.f. satisfies A(x) = (1 + x) * (1 + x*A(x)^5).

The programs for A364338, the canonical program `A364338.P5035081717719423305` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A364338 has offset 0).

The definition of A364338 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A364338.P5035081717719423305

`∑{#}[n, C(5*#+1, #)*C(5*#+1, n-#)/(5*#+1)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A364338

/-- `∑{#}[n, C(5*#+1, #)*C(5*#+1, n-#)/(5*#+1)]` -/
def P5035081717719423305.Spec : Prop :=
  ∀ n, P5035081717719423305.a n = (A364338 n : ℚ)

end A364338

/-!
# A364339: G.f. satisfies A(x) = (1 + x) * (1 + x*A(x)^6).

The programs for A364339, the canonical program `A364339.P12215653864160352282` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A364339 has offset 0).

The definition of A364339 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A364339.P12215653864160352282

`∑{#}[n, C(6*#+1, #)*C(6*#+1, n-#)/(6*#+1)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A364339

/-- `∑{#}[n, C(6*#+1, #)*C(6*#+1, n-#)/(6*#+1)]` -/
def P12215653864160352282.Spec : Prop :=
  ∀ n, P12215653864160352282.a n = (A364339 n : ℚ)

end A364339

/-!
# A364340: G.f. satisfies A(x) = (1 + x*A(x)) * (1 + x*A(x)^6).

The programs for A364340, the canonical program `A364340.P13268076063542018642` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A364340 has offset 0).

The definition of A364340 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A364340.P13268076063542018642

`∑{#}[n, C(n+5*#+1, #)*C(n+5*#+1, n-#)/(n+5*#+1)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A364340

/-- `∑{#}[n, C(n+5*#+1, #)*C(n+5*#+1, n-#)/(n+5*#+1)]` -/
def P13268076063542018642.Spec : Prop :=
  ∀ n, P13268076063542018642.a n = (A364340 n : ℚ)

end A364340

/-!
# A364342: a(n) is the number of base-10 nonbouncy numbers below 10^n.

The programs for A364342, the canonical program `A364342.P9323735188721773187` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A364342 has offset 1).

The definition of A364342 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A364342.P6134502708031205019

`ogf((10-10x-75x^2+300x^3-546x^4+588x^5-390x^6+150x^7-25x^8-2x^9+x^10)/(1-11x+55x^2-165x^3+330x^4-462x^5+462x^6-330x^7+165x^8-55x^9+11x^10-x^11))`
-/

namespace A364342.P6134502708031205019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [10, -10, -75, 300, -546, 588, -390, 150, -25, -2, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] n

end

end A364342.P6134502708031205019

namespace A364342

/-- `ogf((10-10x-75x^2+300x^3-546x^4+588x^5-390x^6+150x^7-25x^8-2x^9+x^10)/(1-11x+55x^2-165x^3+330x^4-462x^5+462x^6-330x^7+165x^8-55x^9+11x^10-x^11))` -/
def P6134502708031205019.Spec : Prop :=
  ∀ n, P6134502708031205019.a n = A364342 (n + 1)

end A364342

/-! ## A364342.P9323735188721773187

`C(n+10, n+1)+(n+2)*C(n+11, n+2)/10-10*(n+1)-1`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A364342

/-- `C(n+10, n+1)+(n+2)*C(n+11, n+2)/10-10*(n+1)-1` -/
def P9323735188721773187.Spec : Prop :=
  ∀ n, P9323735188721773187.a n = (A364342 (n + 1) : ℚ)

end A364342

/-! ## A364342.P508183809317008673

`C(n+11, 10)+C(n+10, 9)-1-10*(n+1)`
-/

namespace A364342.P508183809317008673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 11) 10 + Nat.choose (n + 10) 9 : ℤ) - 1 - (10 * (n + 1) : ℤ)

end

end A364342.P508183809317008673

namespace A364342

/-- `C(n+11, 10)+C(n+10, 9)-1-10*(n+1)` -/
def P508183809317008673.Spec : Prop :=
  ∀ n, P508183809317008673.a n = A364342 (n + 1)

end A364342

/-!
# A364343: Expansion of Sum_{k>0} k * x^k/(1 + x^k)^3.

The programs for A364343, the canonical program `A364343.P7180893498198076980` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A364343 has offset 1).

The definition of A364343 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A364343.P16747963027325901673

`(n+1)/2*∑{d}[n+1, (-1)^(#+1)*(#+1)]`
-/

namespace A364343.P16747963027325901673
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 2 * ((∑ d ∈ Nat.divisors (f1 n), (-1) ^ (d + 1) * (d + 1 : ℤ) : ℤ) : ℚ)

end

end A364343.P16747963027325901673

namespace A364343

/-- `(n+1)/2*∑{d}[n+1, (-1)^(#+1)*(#+1)]` -/
def P16747963027325901673.Spec : Prop :=
  ∀ n, P16747963027325901673.a n = (A364343 (n + 1) : ℚ)

end A364343

/-! ## A364343.P7180893498198076980

`(n+1)/2*(A002129(n+1)+A048272(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A364343

/-- `(n+1)/2*(A002129(n+1)+A048272(n+1))` -/
def P7180893498198076980.Spec : Prop :=
  ∀ n, P7180893498198076980.a n = (A364343 (n + 1) : ℚ)

end A364343

/-! ## A364343.P3896195141050524414

`∑{d}[n+1, A001478(#)*A089594((n+1)/#)]`
-/

namespace A364343.P3896195141050524414
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A001478 d * A089594 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A364343.P3896195141050524414

namespace A364343

/-- `∑{d}[n+1, A001478(#)*A089594((n+1)/#)]` -/
def P3896195141050524414.Spec : Prop :=
  ∀ n, P3896195141050524414.a n = A364343 (n + 1)

end A364343

/-! ## A364343.P3423735662118196063

`∑{d}[n+1, A000010(#)*A320900((n+1)/#)]`
-/

namespace A364343.P3423735662118196063
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A320900 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A364343.P3423735662118196063

namespace A364343

/-- `∑{d}[n+1, A000010(#)*A320900((n+1)/#)]` -/
def P3423735662118196063.Spec : Prop :=
  ∀ n, P3423735662118196063.a n = A364343 (n + 1)

end A364343

/-!
# A364344: Number of endofunctions on [n] such that the number of elements that are mapped to i is a multiple or a divisor of i.

The programs for A364344, there is no canonical definition to state claims against.
-/

/-! ## A364344.P10735268393439770721

`A338802(xor(floor(n/3)², n^n))`
-/

namespace A364344.P10735268393439770721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338802 (Int.xor (⌊(n : ℚ) / 3⌋ ^ 2) (n ^ n : ℤ)).toNat

end

end A364344.P10735268393439770721

/-!
# A364345: Number of integer partitions of n without any three parts (a,b,c) (repeats allowed) satisfying a + b = c. A variation of sum-free partitions.

The programs for A364345, there is no canonical definition to state claims against.
-/

/-! ## A364345.P12274783827305002558

`A000041(n)-A363225(n)`
-/

namespace A364345.P12274783827305002558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A363225 n

end

end A364345.P12274783827305002558

/-! ## A364345.P16300102949342620275

`A213598(n)-A363225(n)`
-/

namespace A364345.P16300102949342620275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213598 n - A363225 n

end

end A364345.P16300102949342620275

/-! ## A364345.P4128903212631339247

`∑[A002865(n)]-A363225(n)`
-/

namespace A364345.P4128903212631339247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A363225 n

end

end A364345.P4128903212631339247

/-! ## A364345.P5944559752645073318

`A000065(n)+1-A363225(n)`
-/

namespace A364345.P5944559752645073318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000065 n + (1 - A363225 n)

end

end A364345.P5944559752645073318

/-! ## A364345.P9902920996990308477

`A035363(2*n)-A363225(n)`
-/

namespace A364345.P9902920996990308477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 (2 * n) - A363225 n

end

end A364345.P9902920996990308477

/-!
# A364346: Number of strict integer partitions of n such that there is no ordered triple of parts (a,b,c) (repeats allowed) satisfying a + b = c. A variation of sum-free strict partitions.

The programs for A364346, there is no canonical definition to state claims against.
-/

/-! ## A364346.P6275672610528637767

`A000009(n)-A363226(n)`
-/

namespace A364346.P6275672610528637767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n - A363226 n

end

end A364346.P6275672610528637767

/-! ## A364346.P15769319967166249230

`abs(A081360(n))-A363226(n)`
-/

namespace A364346.P15769319967166249230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A081360 n| - A363226 n

end

end A364346.P15769319967166249230

/-! ## A364346.P15752740641827110422

`A111133(n)+1-A363226(n)`
-/

namespace A364346.P15752740641827110422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111133 n + (1 - A363226 n)

end

end A364346.P15752740641827110422

/-! ## A364346.P3732442648287744113

`ceil(A087135(n)/2)-A363226(n)`
-/

namespace A364346.P3732442648287744113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A087135 n : ℚ) / 2⌉ - A363226 n

end

end A364346.P3732442648287744113

/-! ## A364346.P7942387214290370992

`A364916(A000217(n))-A363226(n)`
-/

namespace A364346.P7942387214290370992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364916 (A000217 n).toNat - A363226 n

end

end A364346.P7942387214290370992

/-! ## A364346.P12282356277173629948

`A057428(n)+A052839(n)-A363226(n)`
-/

namespace A364346.P12282356277173629948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n + A052839 n - A363226 n

end

end A364346.P12282356277173629948

/-! ## A364346.P10437439120360426692

`A000700(n)+A331848(n)-A363226(n)`
-/

namespace A364346.P10437439120360426692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000700 n + (A331848 n - A363226 n)

end

end A364346.P10437439120360426692

/-! ## A364346.P5923213103049826157

`A240855(n)+A240861(n)-A363226(n)`
-/

namespace A364346.P5923213103049826157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240855 n + (A240861 n - A363226 n)

end

end A364346.P5923213103049826157

/-! ## A364346.P17771948562929665941

`A316996(n)+A317239(n)-A363226(n)`
-/

namespace A364346.P17771948562929665941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316996 n + (A317239 n - A363226 n)

end

end A364346.P17771948562929665941

/-! ## A364346.P11264975321035012579

`gcd(A000038(n), A081360(n))-A363226(n)`
-/

namespace A364346.P11264975321035012579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A000038 n) (A081360 n) : ℤ) - A363226 n

end

end A364346.P11264975321035012579

/-!
# A364347: Numbers k > 0 such that if prime(a) and prime(b) both divide k, then prime(a+b) does not.

The programs for A364347, there is no canonical definition to state claims against.
-/

/-! ## A364347.P8181482070276758458

`comp[A364348(1+n)-1]+1`
-/

namespace A364347.P8181482070276758458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364348 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A364347.P8181482070276758458

/-! ## A364347.P2910574994352095662

`comp[A364537(1+n)-1]+1`
-/

namespace A364347.P2910574994352095662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364537 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A364347.P2910574994352095662

/-! ## A364347.P14607983597129670288

`comp[A383513(1+n)-1]+1`
-/

namespace A364347.P14607983597129670288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383513 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A364347.P14607983597129670288

/-! ## A364347.P2267047254734715564

`A320340(1+floor((n+1)/56)+n)`
-/

namespace A364347.P2267047254734715564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320340 (1 + (⌊(n + 1 : ℚ) / 56⌋ + (n : ℤ))).toNat

end

end A364347.P2267047254734715564

/-! ## A364347.P11102768933367651102

`comp[A236861(n)*A364537(n+1)]`
-/

namespace A364347.P11102768933367651102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236861 n * A364537 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A364347.P11102768933367651102

/-! ## A364347.P9887573638968008218

`comp[lcm(A382857(n), A383513(n+1))]`
-/

namespace A364347.P9887573638968008218
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A382857 n) (A383513 (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A364347.P9887573638968008218

/-! ## A364347.P9060438773684240624

`comp[∪[A364537(n+1), A097259(n)]]`
-/

namespace A364347.P9060438773684240624
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364537 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097259 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A364347.P9060438773684240624

/-! ## A364347.P14558294386770100763

`∩[A070915(n+1), A320340(n+1)]`
-/

namespace A364347.P14558294386770100763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070915 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320340 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A364347.P14558294386770100763

/-! ## A364347.P18152066641077267424

`∩[A320340(n+1), A364461(n+1)]`
-/

namespace A364347.P18152066641077267424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320340 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364461 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A364347.P18152066641077267424

/-! ## A364347.P5592891045409658910

`comp[∪[A125261(n+1), A383513(n+1)]]`
-/

namespace A364347.P5592891045409658910
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125261 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383513 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A364347.P5592891045409658910

/-!
# A364348: Numbers with two possibly equal divisors prime(a) and prime(b) such that prime(a+b) is also a divisor.

The programs for A364348, there is no canonical definition to state claims against.
-/

/-! ## A364348.P1739129646351793077

`∪[A364537(1+n), A001546(n)]`
-/

namespace A364348.P1739129646351793077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364537 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001546 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A364348.P1739129646351793077

/-! ## A364348.P13367782399236703009

`∪[A027788(n), A364537(n+1)]`
-/

namespace A364348.P13367782399236703009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027788 (n + 13)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364537 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A364348.P13367782399236703009

/-! ## A364348.P16847090514766406197

`∪[A364537(1+n), A133767(n)]`
-/

namespace A364348.P16847090514766406197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364537 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133767 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A364348.P16847090514766406197

/-! ## A364348.P15886695202900410595

`∪[A364537(n+1), A154633(n)]`
-/

namespace A364348.P15886695202900410595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364537 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154633 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A364348.P15886695202900410595

/-! ## A364348.P8673014121237424211

`∪[A013590(n+1), A364537(n+1)]`
-/

namespace A364348.P8673014121237424211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013590 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364537 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A364348.P8673014121237424211

/-! ## A364348.P400145759166084544

`∪[A024198(n+1), A364537(n+1)]`
-/

namespace A364348.P400145759166084544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024198 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364537 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A364348.P400145759166084544

/-! ## A364348.P8820403335738217424

`∪[A036798(n+1), A364537(n+1)]`
-/

namespace A364348.P8820403335738217424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036798 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364537 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A364348.P8820403335738217424

/-! ## A364348.P8894782407173069954

`∪[A044275(n+1), A364537(n+1)]`
-/

namespace A364348.P8894782407173069954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044275 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364537 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A364348.P8894782407173069954

/-! ## A364348.P10247984327061822253

`∪[A046299(n+1), A364537(n+1)]`
-/

namespace A364348.P10247984327061822253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046299 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364537 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A364348.P10247984327061822253

/-! ## A364348.P9939182278784219011

`∪[A046301(n+1), A364537(n+1)]`
-/

namespace A364348.P9939182278784219011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046301 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364537 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A364348.P9939182278784219011

/-!
# A364349: Number of strict integer partitions of n containing the sum of no subset of the parts.

The programs for A364349, there is no canonical definition to state claims against.
-/

/-! ## A364349.P1207469539348683420

`A000009(n)-A364272(n)`
-/

namespace A364349.P1207469539348683420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n - A364272 n

end

end A364349.P1207469539348683420

/-! ## A364349.P1672233162253184961

`abs(A081360(n))-A364272(n)`
-/

namespace A364349.P1672233162253184961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A081360 n| - A364272 n

end

end A364349.P1672233162253184961

/-! ## A364349.P3308705272524134407

`∑[A087897(n)]-A364272(n)`
-/

namespace A364349.P3308705272524134407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087897 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A364272 n

end

end A364349.P3308705272524134407

/-! ## A364349.P11340787981399805670

`A111133(n)+1-A364272(n)`
-/

namespace A364349.P11340787981399805670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111133 n + (1 - A364272 n)

end

end A364349.P11340787981399805670

/-! ## A364349.P13705872194133178191

`A035457(2*n)-A364272(n)`
-/

namespace A364349.P13705872194133178191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035457 (2 * n) - A364272 n

end

end A364349.P13705872194133178191

/-! ## A364349.P2511955482220031189

`A172033(2*n)-A364272(n)`
-/

namespace A364349.P2511955482220031189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172033 (2 * n) - A364272 n

end

end A364349.P2511955482220031189

/-! ## A364349.P3527443733899315444

`A240855(n)+A240861(n)-A364272(n)`
-/

namespace A364349.P3527443733899315444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240855 n + (A240861 n - A364272 n)

end

end A364349.P3527443733899315444

/-! ## A364349.P14047773048294203824

`A367220(n)+A367221(n)-A364272(n)`
-/

namespace A364349.P14047773048294203824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367220 n + (A367221 n - A364272 n)

end

end A364349.P14047773048294203824

/-!
# A364350: Number of strict integer partitions of n such that no part can be written as a nonnegative linear combination of the others.

The programs for A364350, there is no canonical definition to state claims against.
-/

/-! ## A364350.P15682075982240900385

`A000009(n)-A364839(n)`
-/

namespace A364350.P15682075982240900385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n - A364839 n

end

end A364350.P15682075982240900385

/-! ## A364350.P5524585344028955876

`abs(A081360(n))-A364839(n)`
-/

namespace A364350.P5524585344028955876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A081360 n| - A364839 n

end

end A364350.P5524585344028955876

/-! ## A364350.P7039054754815610614

`A054242(∑[n])-A364839(n)`
-/

namespace A364350.P7039054754815610614
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054242 (∑ j ∈ Finset.range (n + 1), f1 j) - A364839 n

end

end A364350.P7039054754815610614

/-! ## A364350.P796546190409719636

`∑[A087897(n)]-A364839(n)`
-/

namespace A364350.P796546190409719636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087897 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A364839 n

end

end A364350.P796546190409719636

/-! ## A364350.P6047937429242533263

`A316996(n)+A317239(n)-A364839(n)`
-/

namespace A364350.P6047937429242533263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316996 n + (A317239 n - A364839 n)

end

end A364350.P6047937429242533263

/-! ## A364350.P11000670406306152229

`lcm(A020985(n), A081360(n))-A364839(n)`
-/

namespace A364350.P11000670406306152229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A020985 n) (A081360 n) : ℤ) - A364839 n

end

end A364350.P11000670406306152229

/-!
# A364351: Expansion of Sum_{k>0} k^2 * x^k/(1 + x^k)^3.

The programs for A364351, the canonical program `A364351.P8907097505146139643` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A364351 has offset 1).

The definition of A364351 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A364351.P11518197461193803696

`(n+1)/2*∑{d}[n+1, (-1)^((n+1)/#+1)*(#+n+1)]`
-/

namespace A364351.P11518197461193803696
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℚ) / 2 : ℝ) * (∑ d ∈ Nat.divisors (f1 n), (-1 : ℝ) ^ ((n + 1 : ℚ) / (d : ℚ) + 1 : ℝ) * (d + (n + 1) : ℝ))

end

end A364351.P11518197461193803696

namespace A364351

/-- `(n+1)/2*∑{d}[n+1, (-1)^((n+1)/#+1)*(#+n+1)]` -/
def P11518197461193803696.Spec : Prop :=
  ∀ n, P11518197461193803696.a n = (A364351 (n + 1) : ℝ)

end A364351

/-! ## A364351.P8907097505146139643

`(n+1)/2*(A000593(n+1)+(n+1)*A048272(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A364351

/-- `(n+1)/2*(A000593(n+1)+(n+1)*A048272(n+1))` -/
def P8907097505146139643.Spec : Prop :=
  ∀ n, P8907097505146139643.a n = (A364351 (n + 1) : ℚ)

end A364351

/-! ## A364351.P11666477294992422391

`∑{d}[n+1, A007434(#)*A320900((n+1)/#)]`
-/

namespace A364351.P11666477294992422391
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007434 d * A320900 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A364351.P11666477294992422391

namespace A364351

/-- `∑{d}[n+1, A007434(#)*A320900((n+1)/#)]` -/
def P11666477294992422391.Spec : Prop :=
  ∀ n, P11666477294992422391.a n = A364351 (n + 1)

end A364351

/-! ## A364351.P13537042206036392638

`∑{d}[n+1, A002618(#)*A364343((n+1)/#)]`
-/

namespace A364351.P13537042206036392638
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A002618 d * A364343 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A364351.P13537042206036392638

namespace A364351

/-- `∑{d}[n+1, A002618(#)*A364343((n+1)/#)]` -/
def P13537042206036392638.Spec : Prop :=
  ∀ n, P13537042206036392638.a n = A364351 (n + 1)

end A364351

/-!
# A364352: a(n) is the number of regions into which the plane is divided by n lines parallel to each edge of an equilateral triangle with side n such that the lines extend the parallel edge and divide the other edges into unit segments.

The programs for A364352, the canonical program `A364352.P15577420210323882218` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A364352 has offset 1).

The definition of A364352 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A364352.P15577420210323882218

`ogf((7-5x+3x^2)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A364352

/-- `ogf((7-5x+3x^2)/(1-3x+3x^2-x^3))` -/
def P15577420210323882218.Spec : Prop :=
  ∀ n, P15577420210323882218.a n = A364352 (n + 1)

theorem P15577420210323882218.correct : P15577420210323882218.Spec := by
  intro n
  simp only [A364352, Nat.add_sub_cancel]

end A364352

/-! ## A364352.P7919482247160416023

`(n+1)*(5*(n+1)+3)/2+3`
-/

namespace A364352.P7919482247160416023
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (5 * (n + 1) + 3) : ℚ) / 2 + 3

end

end A364352.P7919482247160416023

namespace A364352

/-- `(n+1)*(5*(n+1)+3)/2+3` -/
def P7919482247160416023.Spec : Prop :=
  ∀ n, P7919482247160416023.a n = (A364352 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7919482247160416023.correct : P7919482247160416023.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A364352, Nat.add_sub_cancel, A364352.P7919482247160416023.a, A364352.P15577420210323882218.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A364352

/-! ## A364352.P7944341312759761948

`∑[5+a(n-1)]` with `a(0)=7, a(1)=9`
-/

namespace A364352.P7944341312759761948
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [7, 9] fun n f1 =>
  5 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A364352.P7944341312759761948

namespace A364352

/-- `∑[5+a(n-1)]` -/
def P7944341312759761948.Spec : Prop :=
  ∀ n, (P7944341312759761948.a n : ℤ) = A364352 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7944341312759761948.correct : P7944341312759761948.Spec := by
  sequence_tactic Tactics.keepers_merged [A364352] [A364352.P7944341312759761948.f1, A364352.P7944341312759761948.a, A364352.P15577420210323882218.a] []

end A364352

/-! ## A364352.P5837599095285170818

`∑[ogf((7-5x+3x^2)/(1-2x+x^2))]`
-/

namespace A364352.P5837599095285170818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, -5, 3] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A364352.P5837599095285170818

namespace A364352

/-- `∑[ogf((7-5x+3x^2)/(1-2x+x^2))]` -/
def P5837599095285170818.Spec : Prop :=
  ∀ n, P5837599095285170818.a n = A364352 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P5837599095285170818.correct : P5837599095285170818.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A364352, Nat.add_sub_cancel, A364352.P5837599095285170818.f1, A364352.P5837599095285170818.a, A364352.P15577420210323882218.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [7, -5, 3] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [7, -5, 3] [1, -2, 1] [1] [1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A364352

/-! ## A364352.P11321308229791419193

`∑[lcm(5*n, n)+4]+3`
-/

namespace A364352.P11321308229791419193
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (5 * n) n + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 3

end

end A364352.P11321308229791419193

namespace A364352

/-- `∑[lcm(5*n, n)+4]+3` -/
def P11321308229791419193.Spec : Prop :=
  ∀ n, (P11321308229791419193.a n : ℤ) = A364352 (n + 1)

end A364352

/-! ## A364352.P14848528240630345710

`∑[n+7]+C(2*n, 2)`
-/

namespace A364352.P14848528240630345710
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose (2 * n) 2

end

end A364352.P14848528240630345710

namespace A364352

/-- `∑[n+7]+C(2*n, 2)` -/
def P14848528240630345710.Spec : Prop :=
  ∀ n, (P14848528240630345710.a n : ℤ) = A364352 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14848528240630345710.correct : P14848528240630345710.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A364352, Nat.add_sub_cancel, A364352.P14848528240630345710.f1, A364352.P14848528240630345710.a, A364352.P15577420210323882218.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A364352

/-! ## A364352.P3075423326241358578

`3-∑[a(n-1)-5]` with `a(0)=-4`
-/

namespace A364352.P3075423326241358578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-4] fun n f1 =>
  f1 (n - 1) - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A364352.P3075423326241358578

namespace A364352

/-- `3-∑[a(n-1)-5]` -/
def P3075423326241358578.Spec : Prop :=
  ∀ n, P3075423326241358578.a n = A364352 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P3075423326241358578.correct : P3075423326241358578.Spec := by
  sequence_tactic Tactics.keepers_merged [A364352] [A364352.P3075423326241358578.f1, A364352.P3075423326241358578.a, A364352.P15577420210323882218.a] []

end A364352

/-! ## A364352.P18329273854468060802

`5*C(n+2, 2)-n+2`
-/

namespace A364352.P18329273854468060802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * Nat.choose (n + 2) 2 : ℤ) - (n : ℤ) + 2

end

end A364352.P18329273854468060802

namespace A364352

/-- `5*C(n+2, 2)-n+2` -/
def P18329273854468060802.Spec : Prop :=
  ∀ n, P18329273854468060802.a n = A364352 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P18329273854468060802.correct : P18329273854468060802.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A364352, Nat.add_sub_cancel, A364352.P18329273854468060802.a, A364352.P15577420210323882218.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A364352

/-! ## A364352.P14238863466597393233

`7+9*n+5*C(n, 2)`
-/

namespace A364352.P14238863466597393233
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 + 9 * n + 5 * Nat.choose n 2

end

end A364352.P14238863466597393233

namespace A364352

/-- `7+9*n+5*C(n, 2)` -/
def P14238863466597393233.Spec : Prop :=
  ∀ n, (P14238863466597393233.a n : ℤ) = A364352 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14238863466597393233.correct : P14238863466597393233.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A364352, Nat.add_sub_cancel, A364352.P14238863466597393233.a, A364352.P15577420210323882218.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A364352

/-! ## A364352.P6382206874916906672

`5*n+a(n-1)+4` with `a(0)=7`
-/

namespace A364352.P6382206874916906672
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [7] fun n a =>
  5 * n + (a (n - 1) + 4)

end

end A364352.P6382206874916906672

namespace A364352

/-- `5*n+a(n-1)+4` -/
def P6382206874916906672.Spec : Prop :=
  ∀ n, (P6382206874916906672.a n : ℤ) = A364352 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6382206874916906672.correct : P6382206874916906672.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A364352, Nat.add_sub_cancel, A364352.P6382206874916906672.a, A364352.P15577420210323882218.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A364352

/-! ## A364352.P16003547228832529255

`∑[A029629(n²)-(n+1)]`
-/

namespace A364352.P16003547228832529255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029629 (n ^ 2) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A364352.P16003547228832529255

namespace A364352

/-- `∑[A029629(n²)-(n+1)]` -/
def P16003547228832529255.Spec : Prop :=
  ∀ n, P16003547228832529255.a n = A364352 (n + 1)

end A364352

/-!
# A364353: Numbers that cannot be expressed as the sum of the squares of four Fibonacci numbers.

The programs for A364353, there is no canonical definition to state claims against.
-/

/-! ## A364353.P17677019988504755752

`comp[A364354(n+1)]`
-/

namespace A364353.P17677019988504755752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364354 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A364353.P17677019988504755752

/-!
# A364354: Numbers that can be expressed as the sum of the squares of four Fibonacci numbers.

The programs for A364354, there is no canonical definition to state claims against.
-/

/-! ## A364354.P10554975768020869268

`comp[A364353(1+n)]`
-/

namespace A364354.P10554975768020869268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364353 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A364354.P10554975768020869268

/-! ## A364354.P16508207173997273900

`lt[A114324(2*n+3), A045971(A016993(n))]`
-/

namespace A364354.P16508207173997273900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114324 (2 * n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045971 (A016993 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A364354.P16508207173997273900

/-! ## A364354.P12027555954330756183

`lt[A066099(A378083(n+1)), 4]`
-/

namespace A364354.P12027555954330756183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066099 (A378083 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A364354.P12027555954330756183

/-! ## A364354.P748741268352020765

`lt[A154227(n), A376187(n+1)]`
-/

namespace A364354.P748741268352020765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154227 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376187 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A364354.P748741268352020765

/-! ## A364354.P4742975981394780487

`lt[A001935(n), A263602(n+5)]`
-/

namespace A364354.P4742975981394780487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001935 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263602 (n + 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A364354.P4742975981394780487

/-!
# A364357: Number of divisors of n of the form 3*k+2 that are at most sqrt(n).

The programs for A364357, there is no canonical definition to state claims against.
-/

/-! ## A364357.P6775308808914619841

`A001222(gcd(A015949(3*(n+1)), A072504(n+1)))`
-/

namespace A364357.P6775308808914619841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (Int.gcd (A015949 (3 * (n + 1))) (A072504 (n + 1)))

end

end A364357.P6775308808914619841

/-! ## A364357.P14784079808381671254

`A324966(A072504(1+n)^A096811(n))`
-/

namespace A364357.P14784079808381671254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324966 (SequenceMachineLib.roundAway ((A072504 (1 + n) : ℚ) ^ (A096811 n : ℤ))).toNat

end

end A364357.P14784079808381671254

/-! ## A364357.P10334184248473626346

`A321101(A347159(n+1))`
-/

namespace A364357.P10334184248473626346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321101 (A347159 (n + 1)).toNat

end

end A364357.P10334184248473626346

/-! ## A364357.P12263736916375597012

`A005090(A396079(n+1))`
-/

namespace A364357.P12263736916375597012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005090 (A396079 (n + 1)).toNat

end

end A364357.P12263736916375597012

/-!
# A364358: Number of divisors of n of the form 4*k+1 that are at most sqrt(n).

The programs for A364358, there is no canonical definition to state claims against.
-/

/-! ## A364358.P4304188252002062046

`A069288(n+1)-A364387(n+1)`
-/

namespace A364358.P4304188252002062046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069288 (n + 1) - A364387 (n + 1)

end

end A364358.P4304188252002062046

/-! ## A364358.P16024205238414591894

`A001227(n+1)-A341594(n+1)-A364387(n+1)`
-/

namespace A364358.P16024205238414591894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (n + 1) - A341594 (n + 1) - A364387 (n + 1)

end

end A364358.P16024205238414591894

/-! ## A364358.P7057705554049333855

`A000005(A336158(n+1))-A341594(n+1)-A364387(n+1)`
-/

namespace A364358.P7057705554049333855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A336158 (n + 1)).toNat - A341594 (n + 1) - A364387 (n + 1)

end

end A364358.P7057705554049333855

/-! ## A364358.P15441557088656452523

`A043562(A112765(n+1)*A349530(n+1))`
-/

namespace A364358.P15441557088656452523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043562 (A112765 (n + 1) * A349530 (n + 1)).toNat

end

end A364358.P15441557088656452523

/-! ## A364358.P9343522168139370413

`gcd(A048766(A157684(n+2)), A250120(3*(n+1)))`
-/

namespace A364358.P9343522168139370413
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A048766 (A157684 (n + 2)).toNat) (A250120 (3 * (n + 1)))

end

end A364358.P9343522168139370413

/-! ## A364358.P16227269910074260086

`A325032(gcd(A011531(n+1), A144786(n+1)))`
-/

namespace A364358.P16227269910074260086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325032 (Int.gcd (A011531 (n + 1)) (A144786 (n + 1)))

end

end A364358.P16227269910074260086

/-! ## A364358.P10585985155518678470

`∑{e}[gcd(A017545(n), A179832(2*n+3)), #]!`
-/

namespace A364358.P10585985155518678470
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A017545 n) (A179832 (2 * n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)

end

end A364358.P10585985155518678470

/-! ## A364358.P11398890907129131740

`A294207(A217581(n+1)%A346447(n+1))`
-/

namespace A364358.P11398890907129131740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294207 (Int.tmod (A217581 (n + 1)) (A346447 (n + 1))).toNat

end

end A364358.P11398890907129131740

/-! ## A364358.P6569025122218047633

`gcd(A018244(n+1), A271509(n+1))`
-/

namespace A364358.P6569025122218047633
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A018244 (n + 1)) (A271509 (n + 1))

end

end A364358.P6569025122218047633

/-!
# A364360: a(n) = dpf(n) ^ tpf(n), where dpf(n) is the number of distinct prime factors of n if n >= 2 and otherwise = 0; tpf(n) is the number of all prime factors of n if n >= 2 and otherwise = 0.

The programs for A364360, the canonical program `A364360.P2176297382082199936` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A364360 has offset 0).

The definition of A364360 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 420 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A364360.P9657417059081750081

`∑{e}[∏{p}[n, #], #]^∑{e}[n, #]`
-/

namespace A364360.P9657417059081750081
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) ^ (∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p)

end

end A364360.P9657417059081750081

namespace A364360

/-- `∑{e}[∏{p}[n, #], #]^∑{e}[n, #]` -/
def P9657417059081750081.Spec : Prop :=
  ∀ n, (P9657417059081750081.a n : ℤ) = A364360 n

end A364360

/-! ## A364360.P2176297382082199936

`∏{e}[n, A001221(n)^#]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A364360

/-- `∏{e}[n, A001221(n)^#]` -/
def P2176297382082199936.Spec : Prop :=
  ∀ n, P2176297382082199936.a n = A364360 n

theorem P2176297382082199936.correct : P2176297382082199936.Spec := by
  intro n
  simp only [A364360]

end A364360

/-! ## A364360.P18241809758854792401

`A001222(∏{p}[n, #])^∑{e}[n, #]`
-/

namespace A364360.P18241809758854792401
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (∏ p ∈ Nat.primeFactors (f1 n), p) ^ (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p)

end

end A364360.P18241809758854792401

namespace A364360

/-- `A001222(∏{p}[n, #])^∑{e}[n, #]` -/
def P18241809758854792401.Spec : Prop :=
  ∀ n, P18241809758854792401.a n = A364360 n

end A364360

/-! ## A364360.P3817572584096616893

`A001221(A028310(n))^A001222(A028310(n))`
-/

namespace A364360.P3817572584096616893
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001221 (A028310 n).toNat : ℚ) ^ (A001222 (A028310 n).toNat : ℤ)

end

end A364360.P3817572584096616893

namespace A364360

/-- `A001221(A028310(n))^A001222(A028310(n))` -/
def P3817572584096616893.Spec : Prop :=
  ∀ n, P3817572584096616893.a n = (A364360 n : ℚ)

end A364360

/-! ## A364360.P3217936178179183722

`A013609(A001222(∏{d}[n, #]))`
-/

namespace A364360.P3217936178179183722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013609 (A001222 (∏ d ∈ Nat.divisors (f1 n), d)).toNat

end

end A364360.P3217936178179183722

namespace A364360

/-- `A013609(A001222(∏{d}[n, #]))` -/
def P3217936178179183722.Spec : Prop :=
  ∀ n, P3217936178179183722.a n = A364360 n

end A364360

/-!
# A364361: Table read by rows. T(n, k) = Sum_{j=0..n-k} k*binomial(k, j)*binomial(n - j, k).

The programs for A364361, the canonical program `A364361.P12967177701790032429` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A364361 has offset 0).

The definition of A364361 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A364361.P10619823521554180165

`col(n)*A008288(n)`
-/

namespace A364361.P10619823521554180165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n : ℤ) * A008288 n

end

end A364361.P10619823521554180165

namespace A364361

/-- `col(n)*A008288(n)` -/
def P10619823521554180165.Spec : Prop :=
  ∀ n, P10619823521554180165.a n = A364361 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P10619823521554180165.correct : P10619823521554180165.Spec := by
  sequence_tactic Tactics.offset_window_closers [A364361] [A364361.P10619823521554180165.a, A364361.P12967177701790032429.a] []

end A364361

/-! ## A364361.P18359369932611719300

`A122542(n)+T(n-1,k)+T(n-1,k-1)+T(n-2,k-1)` with `a(0)=0`
-/

namespace A364361.P18359369932611719300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A122542 n + (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2Left a n)

end

end A364361.P18359369932611719300

namespace A364361

/-- `A122542(n)+T(n-1,k)+T(n-1,k-1)+T(n-2,k-1)` -/
def P18359369932611719300.Spec : Prop :=
  ∀ n, P18359369932611719300.a n = A364361 n

end A364361

/-! ## A364361.P12967177701790032429

`A002262(n)*A008288(n)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A364361

/-- `A002262(n)*A008288(n)` -/
def P12967177701790032429.Spec : Prop :=
  ∀ n, P12967177701790032429.a n = A364361 n

theorem P12967177701790032429.correct : P12967177701790032429.Spec := by
  intro n
  simp only [A364361]

end A364361

/-! ## A364361.P8981009727523917302

`log2(A059268(n))*A008288(n)`
-/

namespace A364361.P8981009727523917302
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A059268 n : ℝ) * (A008288 n : ℝ)

end

end A364361.P8981009727523917302

namespace A364361

/-- `log2(A059268(n))*A008288(n)` -/
def P8981009727523917302.Spec : Prop :=
  ∀ n, P8981009727523917302.a n = (A364361 n : ℝ)

end A364361

/-! ## A364361.P6299637633357514221

`row(A112367(n))*A008288(n)`
-/

namespace A364361.P6299637633357514221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow (A112367 n).toNat : ℤ) * A008288 n

end

end A364361.P6299637633357514221

namespace A364361

/-- `row(A112367(n))*A008288(n)` -/
def P6299637633357514221.Spec : Prop :=
  ∀ n, P6299637633357514221.a n = A364361 n

end A364361

/-! ## A364361.P9001609990963214337

`(n-A057944(n))*A008288(n)`
-/

namespace A364361.P9001609990963214337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - A057944 n) * A008288 n

end

end A364361.P9001609990963214337

namespace A364361

/-- `(n-A057944(n))*A008288(n)` -/
def P9001609990963214337.Spec : Prop :=
  ∀ n, P9001609990963214337.a n = A364361 n

end A364361

/-! ## A364361.P14603641201853705774

`(A002260(n+1)-1)*A008288(n)`
-/

namespace A364361.P14603641201853705774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002260 (n + 1) - 1) * A008288 n

end

end A364361.P14603641201853705774

namespace A364361

/-- `(A002260(n+1)-1)*A008288(n)` -/
def P14603641201853705774.Spec : Prop :=
  ∀ n, P14603641201853705774.a n = A364361 n

/-- Found by the tactic `unfold_references`. -/
theorem P14603641201853705774.correct : P14603641201853705774.Spec := by
  intro n
  simp only [A364361, Nat.add_sub_cancel, A364361.P14603641201853705774.a, A364361.P12967177701790032429.a, A002260, A002260.P9170571874073898642.a, A002262, A002262.P17823619022233514403.a, A008288, A008288.P3441482626856859975.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A364361

/-! ## A364361.P3276986378930732031

`col(n)*A112475(comp[∑[n]])`
-/

namespace A364361.P3276986378930732031
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n : ℤ) * A112475 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A364361.P3276986378930732031

namespace A364361

/-- `col(n)*A112475(comp[∑[n]])` -/
def P3276986378930732031.Spec : Prop :=
  ∀ n, P3276986378930732031.a n = A364361 n

end A364361

/-! ## A364361.P3500579642824027500

`(A122542(A014132(n+1))+A122542(n))/2*A002262(n)`
-/

namespace A364361.P3500579642824027500
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122542 (A014132 (n + 1)).toNat + A122542 n : ℚ) / 2 * (A002262 n : ℚ)

end

end A364361.P3500579642824027500

namespace A364361

/-- `(A122542(A014132(n+1))+A122542(n))/2*A002262(n)` -/
def P3500579642824027500.Spec : Prop :=
  ∀ n, P3500579642824027500.a n = (A364361 n : ℚ)

end A364361

/-!
# A364362: Consider all the ways to make sequences of distinct nonnegative integers using all the digits of n, such that no term has leading 0's or appears more than once in the sequence. a(n) is the minimum possible sum of any sequence of n.

The programs for A364362, there is no canonical definition to state claims against.
-/

/-! ## A364362.P4837481512525781304

`A331472(or(n, A118759(n)))`
-/

namespace A364362.P4837481512525781304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331472 (Int.lor (n : ℤ) (A118759 n)).toNat

end

end A364362.P4837481512525781304

/-!
# A364366: An irregular triangle read by rows, the 3rd row-symmetric Fibonaccian triangle: T(n,k) is the Whitney number of level k of the (3,n)-th symmetric Fibonaccian lattice (0 <= n, 0 <= k <= 2*n).

The programs for A364366, there is no canonical definition to state claims against.
-/

/-! ## A364366.P8825098083071247554

`A079487(A316670(1+n)%A000047(n))`
-/

namespace A364366.P8825098083071247554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079487 (Int.tmod (A316670 (1 + n)) (A000047 n)).toNat

end

end A364366.P8825098083071247554

/-! ## A364366.P3662278777415667067

`A123245(A161983(n))`
-/

namespace A364366.P3662278777415667067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123245 (A161983 n).toNat

end

end A364366.P3662278777415667067

/-! ## A364366.P9565571337485433686

`A161358(A249790(n))`
-/

namespace A364366.P9565571337485433686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161358 (A249790 n).toNat

end

end A364366.P9565571337485433686

/-! ## A364366.P10123504752592727053

`A325678(A136206(n+1))`
-/

namespace A364366.P10123504752592727053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325678 (A136206 (n + 1)).toNat

end

end A364366.P10123504752592727053

/-!
# A364370: Number of chordless cycles (of length > 3) in the complement of the n-hypercube graph.

The programs for A364370, there is no canonical definition to state claims against.
-/

/-! ## A364370.P3164086559069151901

`A129231(A202655(n+1))`
-/

namespace A364370.P3164086559069151901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129231 (A202655 (n + 1)).toNat

end

end A364370.P3164086559069151901

/-! ## A364370.P3571126660273219813

`A048720(A365824(n)+A081138(n))`
-/

namespace A364370.P3571126660273219813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048720 (A365824 n + A081138 n).toNat

end

end A364370.P3571126660273219813

/-!
# A364371: G.f. satisfies A(x) = (1 + x) * (1 - x*A(x)^2).

The programs for A364371, the canonical program `A364371.P15133866069966379555` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A364371 has offset 0).

The definition of A364371 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A364371.P15133866069966379555

`∑{#}[n, (-1)^#*C(2*#+1, #)*C(2*#+1, n-#)/(2*#+1)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A364371

/-- `∑{#}[n, (-1)^#*C(2*#+1, #)*C(2*#+1, n-#)/(2*#+1)]` -/
def P15133866069966379555.Spec : Prop :=
  ∀ n, P15133866069966379555.a n = (A364371 n : ℚ)

end A364371

/-!
# A364372: G.f. satisfies A(x) = (1 + x) * (1 - x*A(x)^3).

The programs for A364372, the canonical program `A364372.P16628559613542246009` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A364372 has offset 0).

The definition of A364372 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A364372.P16628559613542246009

`∑{#}[n, (-1)^#*C(3*#+1, #)*C(3*#+1, n-#)/(3*#+1)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A364372

/-- `∑{#}[n, (-1)^#*C(3*#+1, #)*C(3*#+1, n-#)/(3*#+1)]` -/
def P16628559613542246009.Spec : Prop :=
  ∀ n, P16628559613542246009.a n = (A364372 n : ℚ)

end A364372

/-!
# A364373: G.f. satisfies A(x) = (1 + x) * (1 - x*A(x)^4).

The programs for A364373, the canonical program `A364373.P16878808531156724469` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A364373 has offset 0).

The definition of A364373 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A364373.P16878808531156724469

`∑{#}[n, (-1)^#*C(4*#+1, #)*C(4*#+1, n-#)/(4*#+1)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A364373

/-- `∑{#}[n, (-1)^#*C(4*#+1, #)*C(4*#+1, n-#)/(4*#+1)]` -/
def P16878808531156724469.Spec : Prop :=
  ∀ n, P16878808531156724469.a n = (A364373 n : ℚ)

end A364373

/-!
# A364374: G.f. satisfies A(x) = (1 + x*A(x)) * (1 - x*A(x)^2).

The programs for A364374, the canonical program `A364374.P14818672419837191988` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A364374 has offset 0).

The definition of A364374 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A364374.P14818672419837191988

`∑{#}[n, (-1)^#*C(n+#+1, #)*C(n+#+1, n-#)/(n+#+1)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A364374

/-- `∑{#}[n, (-1)^#*C(n+#+1, #)*C(n+#+1, n-#)/(n+#+1)]` -/
def P14818672419837191988.Spec : Prop :=
  ∀ n, P14818672419837191988.a n = (A364374 n : ℚ)

end A364374

/-!
# A364377: The number of trailing 0's in the representation of n in Jacobsthal greedy base (A265747).

The programs for A364377, the canonical program `A364377.P9444076824307639335` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A364377 has offset 1).

The definition of A364377 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A364377.P9444076824307639335

`val(A265747(n+1), 10)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A364377

/-- `val(A265747(n+1), 10)` -/
def P9444076824307639335.Spec : Prop :=
  ∀ n, (P9444076824307639335.a n : ℤ) = A364377 (n + 1)

theorem P9444076824307639335.correct : P9444076824307639335.Spec := by
  intro n
  simp only [A364377, Nat.add_sub_cancel]

end A364377

/-! ## A364377.P83358524250641334

`val(A265746(1+n), 3)`
-/

namespace A364377.P83358524250641334
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A265746 (1 + n)).toNat 3

end

end A364377.P83358524250641334

namespace A364377

/-- `val(A265746(1+n), 3)` -/
def P83358524250641334.Spec : Prop :=
  ∀ n, (P83358524250641334.a n : ℤ) = A364377 (n + 1)

end A364377

/-! ## A364377.P14230888705903267712

`A337821(∑[runs[A001285(2+n)]])`
-/

namespace A364377.P14230888705903267712
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 (2 + n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337821 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A364377.P14230888705903267712

namespace A364377

/-- `A337821(∑[runs[A001285(2+n)]])` -/
def P14230888705903267712.Spec : Prop :=
  ∀ n, P14230888705903267712.a n = A364377 (n + 1)

end A364377

/-! ## A364377.P5934138232320393376

`runs[A324477(n+1)]-1`
-/

namespace A364377.P5934138232320393376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324477 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℤ) - 1

end

end A364377.P5934138232320393376

namespace A364377

/-- `runs[A324477(n+1)]-1` -/
def P5934138232320393376.Spec : Prop :=
  ∀ n, P5934138232320393376.a n = A364377 (n + 1)

end A364377

/-! ## A364377.P11221367423956723528

`A007949(A265746(n+1))`
-/

namespace A364377.P11221367423956723528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007949 (A265746 (n + 1)).toNat

end

end A364377.P11221367423956723528

namespace A364377

/-- `A007949(A265746(n+1))` -/
def P11221367423956723528.Spec : Prop :=
  ∀ n, P11221367423956723528.a n = A364377 (n + 1)

end A364377

/-!
# A364378: Numbers whose representation in Jacobsthal greedy base (A265747) is palindromic.

The programs for A364378, there is no canonical definition to state claims against.
-/

/-! ## A364378.P4716134451572817429

`eq[A004086(A265747(n)), A265747(n)]`
-/

namespace A364378.P4716134451572817429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 (A265747 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265747 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A364378.P4716134451572817429

/-! ## A364378.P10935053739154354472

`∑[A004526(A176837(2*n+1)-A176837(n+1))]`
-/

namespace A364378.P10935053739154354472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A176837 (2 * n + 1) - A176837 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A364378.P10935053739154354472

/-!
# A364380: Numbers k such that k and k+1 are both greedy Jacobsthal-Niven numbers (A364379).

The programs for A364380, there is no canonical definition to state claims against.
-/

/-! ## A364380.P18231697312836933980

`∩[A364379(n+1)-1, A364379(n+1)]`
-/

namespace A364380.P18231697312836933980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364379 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364379 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A364380.P18231697312836933980

/-!
# A364381: Starts of runs of 3 consecutive integers that are greedy Jacobsthal-Niven numbers (A364379).

The programs for A364381, there is no canonical definition to state claims against.
-/

/-! ## A364381.P10184188189036141577

`∩[A364380(n+1)-1, A364380(n+1)]`
-/

namespace A364381.P10184188189036141577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364380 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364380 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A364381.P10184188189036141577

/-!
# A364382: Starts of runs of 4 consecutive integers that are greedy Jacobsthal-Niven numbers (A364379).

The programs for A364382, there is no canonical definition to state claims against.
-/

/-! ## A364382.P8528795143660768677

`∩[A364381(n+1)-1, A364381(n+1)]`
-/

namespace A364382.P8528795143660768677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364381 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364381 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A364382.P8528795143660768677

/-! ## A364382.P13299046029358137863

`∩[A364380(n+1)-2, A364380(n+1)]`
-/

namespace A364382.P13299046029358137863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364380 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364380 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A364382.P13299046029358137863

/-! ## A364382.P11197930055659968818

`∩[A023443(A364381(n+1)), A364381(n+1)]`
-/

namespace A364382.P11197930055659968818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A364381 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364381 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A364382.P11197930055659968818

/-! ## A364382.P7104952171265000710

`∪[A020725(A364383(n+1)), A364383(n+1)]`
-/

namespace A364382.P7104952171265000710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A364383 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364383 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A364382.P7104952171265000710

/-!
# A364383: Starts of runs of 5 consecutive integers that are greedy Jacobsthal-Niven numbers (A364379).

The programs for A364383, there is no canonical definition to state claims against.
-/

/-! ## A364383.P2070256047128787224

`∩[A364382(n+1)-1, A364382(n+1)]`
-/

namespace A364383.P2070256047128787224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364382 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364382 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A364383.P2070256047128787224

/-! ## A364383.P294094759506024108

`∩[A364381(n+1)-2, A364381(n+1)]`
-/

namespace A364383.P294094759506024108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364381 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364381 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A364383.P294094759506024108

/-! ## A364383.P5964876301016890927

`A364382(lt[A177383(n), A331679(n+1)])`
-/

namespace A364383.P5964876301016890927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177383 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331679 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364382 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A364383.P5964876301016890927

/-! ## A364383.P11285187182570738783

`A364382(2*n+1)-A185115(A303480(n+3))`
-/

namespace A364383.P11285187182570738783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364382 (2 * n + 1) - A185115 (A303480 (n + 3)).toNat

end

end A364383.P11285187182570738783

/-!
# A364384: a(n) is the number of quadratic equations u*x^2 + v*x + w = 0 with different solution sets L != {}, where n = abs(u) + abs(v) + abs(w), the coefficients u, v, w as well as the solutions x_1, x_2 are integers and GCD(u, v, w) = 1.

The programs for A364384, there is no canonical definition to state claims against.
-/

/-! ## A364384.P16598575349133639990

`Δ[∪[A006301(2*n+3), A364385(n+1)]]`
-/

namespace A364384.P16598575349133639990
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006301 (2 * n + 3)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364385 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A364384.P16598575349133639990

/-!
# A364385: a(n) is the number of quadratic equations u*x^2 + v*x + w = 0 with different solution sets L != {}, where n >= abs(u) + abs(v) + abs(w) and the coefficients u, v, w as well as the solutions x_1, x_2 are integers.

The programs for A364385, there is no canonical definition to state claims against.
-/

/-! ## A364385.P8608156702092744059

`∑[A364384(1+n)]`
-/

namespace A364385.P8608156702092744059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364384 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A364385.P8608156702092744059

/-! ## A364385.P4791721529992782903

`A364384(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A364385.P4791721529992782903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A364384 (n + 1) + a (n - 1)

end

end A364385.P4791721529992782903

/-!
# A364386: Triangle T(n,k) read by rows: the number of Motzkin paths of length n that have k nodes at their peak level, 1 <= k <= n+1.

The programs for A364386, there is no canonical definition to state claims against.
-/

/-! ## A364386.P18373362433909061410

`A352746(A124539(n+1))`
-/

namespace A364386.P18373362433909061410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352746 (A124539 (n + 1)).toNat

end

end A364386.P18373362433909061410

/-! ## A364386.P11249850848257715863

`A369258(A066119(n+2))`
-/

namespace A364386.P11249850848257715863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369258 (A066119 (n + 2)).toNat

end

end A364386.P11249850848257715863

/-! ## A364386.P3241529475565757818

`A285189(A399098(n+2))`
-/

namespace A364386.P3241529475565757818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285189 (A399098 (n + 2)).toNat

end

end A364386.P3241529475565757818

/-!
# A364387: Number of divisors of n of the form 4*k+3 that are at most sqrt(n).

The programs for A364387, there is no canonical definition to state claims against.
-/

/-! ## A364387.P17470748758807281236

`A069288(n+1)-A364358(n+1)`
-/

namespace A364387.P17470748758807281236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069288 (n + 1) - A364358 (n + 1)

end

end A364387.P17470748758807281236

/-! ## A364387.P12963363923837469778

`A001227(n+1)-(A364358(n+1)+A341594(n+1))`
-/

namespace A364387.P12963363923837469778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (n + 1) - (A364358 (n + 1) + A341594 (n + 1))

end

end A364387.P12963363923837469778

/-! ## A364387.P8243763534337434878

`A000005(A336158(n+1))-A341594(n+1)-A364358(n+1)`
-/

namespace A364387.P8243763534337434878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A336158 (n + 1)).toNat - A341594 (n + 1) - A364358 (n + 1)

end

end A364387.P8243763534337434878

/-! ## A364387.P14399272033533279956

`A005091(A396068(n+1))`
-/

namespace A364387.P14399272033533279956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005091 (A396068 (n + 1)).toNat

end

end A364387.P14399272033533279956

/-! ## A364387.P8125092563906926016

`A005091(A072499(n+1))`
-/

namespace A364387.P8125092563906926016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005091 (A072499 (n + 1)).toNat

end

end A364387.P8125092563906926016

/-! ## A364387.P12221317129707930251

`A357905(6*A072499(n+1))`
-/

namespace A364387.P12221317129707930251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357905 (6 * A072499 (n + 1)).toNat

end

end A364387.P12221317129707930251

/-! ## A364387.P7535340210798612692

`A147645(A396079(n+1))`
-/

namespace A364387.P7535340210798612692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147645 (A396079 (n + 1)).toNat

end

end A364387.P7535340210798612692

/-!
# A364388: Number of divisors of n of the form 5*k+1 that are at most sqrt(n).

The programs for A364388, the canonical program `A364388.P12022940422579637757` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A364388 has offset 1).

The definition of A364388 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 120 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A364388.P12022940422579637757

`1+char[A016969(A005940(n+5))]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A364388

/-- `1+char[A016969(A005940(n+5))]` -/
def P12022940422579637757.Spec : Prop :=
  ∀ n, (P12022940422579637757.a n : ℤ) = A364388 (n + 1)

theorem P12022940422579637757.correct : P12022940422579637757.Spec := by
  intro n
  simp only [A364388, Nat.add_sub_cancel]

end A364388

/-! ## A364388.P9874742806949132002

`gcd(floor(n^(1/5)), A078978(A324537(n+1)))`
-/

namespace A364388.P9874742806949132002
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ⌊(n : ℝ) ^ ((1 : ℚ) / 5 : ℝ)⌋ (A078978 (A324537 (n + 1)).toNat)

end

end A364388.P9874742806949132002

namespace A364388

/-- `gcd(floor(n^(1/5)), A078978(A324537(n+1)))` -/
def P9874742806949132002.Spec : Prop :=
  ∀ n, (P9874742806949132002.a n : ℤ) = A364388 (n + 1)

end A364388

/-! ## A364388.P2078693850891356789

`gcd(A323812(n), A372362(n))`
-/

namespace A364388.P2078693850891356789
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A323812 n) (A372362 n)

end

end A364388.P2078693850891356789

namespace A364388

/-- `gcd(A323812(n), A372362(n))` -/
def P2078693850891356789.Spec : Prop :=
  ∀ n, (P2078693850891356789.a n : ℤ) = A364388 (n + 1)

end A364388

/-! ## A364388.P17289830034670046727

`A055642(floor(n^(1/5))^A123556(n+1))`
-/

namespace A364388.P17289830034670046727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (SequenceMachineLib.roundAway ((⌊(n : ℝ) ^ ((1 : ℚ) / 5 : ℝ)⌋ : ℚ) ^ (A123556 (n + 1) : ℤ))).toNat

end

end A364388.P17289830034670046727

namespace A364388

/-- `A055642(floor(n^(1/5))^A123556(n+1))` -/
def P17289830034670046727.Spec : Prop :=
  ∀ n, P17289830034670046727.a n = A364388 (n + 1)

end A364388

/-! ## A364388.P18190644970294676660

`A334926(gcd(A007947(n+1), A243098(n)))`
-/

namespace A364388.P18190644970294676660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334926 (Int.gcd (A007947 (n + 1)) (A243098 n))

end

end A364388.P18190644970294676660

namespace A364388

/-- `A334926(gcd(A007947(n+1), A243098(n)))` -/
def P18190644970294676660.Spec : Prop :=
  ∀ n, P18190644970294676660.a n = A364388 (n + 1)

end A364388

/-! ## A364388.P12052514548432288557

`gcd(A055642(A285573(n+1)), A254296(n+1))`
-/

namespace A364388.P12052514548432288557
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A055642 (A285573 (n + 1)).toNat) (A254296 (n + 1))

end

end A364388.P12052514548432288557

namespace A364388

/-- `gcd(A055642(A285573(n+1)), A254296(n+1))` -/
def P12052514548432288557.Spec : Prop :=
  ∀ n, (P12052514548432288557.a n : ℤ) = A364388 (n + 1)

end A364388

/-! ## A364388.P5445415028875275660

`A245477(n*A273058(n+1))`
-/

namespace A364388.P5445415028875275660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245477 ((n : ℤ) * A273058 (n + 1)).toNat

end

end A364388.P5445415028875275660

namespace A364388

/-- `A245477(n*A273058(n+1))` -/
def P5445415028875275660.Spec : Prop :=
  ∀ n, P5445415028875275660.a n = A364388 (n + 1)

end A364388

/-! ## A364388.P17073883525150313596

`A057237(A008000(n+4)*A055642(3*n+1))`
-/

namespace A364388.P17073883525150313596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057237 (A008000 (n + 4) * A055642 (3 * n + 1)).toNat

end

end A364388.P17073883525150313596

namespace A364388

/-- `A057237(A008000(n+4)*A055642(3*n+1))` -/
def P17073883525150313596.Spec : Prop :=
  ∀ n, P17073883525150313596.a n = A364388 (n + 1)

end A364388

/-! ## A364388.P17744772858726680890

`A082061(gcd(∏{p}[n+1, #], A338238(n+2)))`
-/

namespace A364388.P17744772858726680890
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082061 (Int.gcd ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℤ) (A338238 (n + 2)))

end

end A364388.P17744772858726680890

namespace A364388

/-- `A082061(gcd(∏{p}[n+1, #], A338238(n+2)))` -/
def P17744772858726680890.Spec : Prop :=
  ∀ n, P17744772858726680890.a n = A364388 (n + 1)

end A364388

/-! ## A364388.P18209724560528586539

`A153452(gcd(A020338(n+1), A338238(n+2)))`
-/

namespace A364388.P18209724560528586539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153452 (Int.gcd (A020338 (n + 1)) (A338238 (n + 2)))

end

end A364388.P18209724560528586539

namespace A364388

/-- `A153452(gcd(A020338(n+1), A338238(n+2)))` -/
def P18209724560528586539.Spec : Prop :=
  ∀ n, P18209724560528586539.a n = A364388 (n + 1)

end A364388

/-!
# A364389: Number of divisors of n of the form 5*k+2 that are at most sqrt(n).

The programs for A364389, there is no canonical definition to state claims against.
-/

/-! ## A364389.P6892652462950306011

`floor(A296910(n)/A184400(n+1))`
-/

namespace A364389.P6892652462950306011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A296910 n : ℚ) / (A184400 (n + 1) : ℚ)⌋

end

end A364389.P6892652462950306011

/-! ## A364389.P17405296482698604855

`col(gcd(A020639(n+1), A171698(n)))`
-/

namespace A364389.P17405296482698604855
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (Int.gcd (A020639 (n + 1)) (A171698 n))

end

end A364389.P17405296482698604855

/-! ## A364389.P12214564449487446452

`A265759(n+1)%runs[A186718(n+1)]`
-/

namespace A364389.P12214564449487446452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186718 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A265759 (n + 1)) ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℤ)

end

end A364389.P12214564449487446452

/-! ## A364389.P9241034650125364843

`A103673(gcd(n%or(1, n), A366209(n+1)))`
-/

namespace A364389.P9241034650125364843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103673 (Int.gcd ((n % Nat.lor 1 n : ℕ) : ℤ) (A366209 (n + 1)))

end

end A364389.P9241034650125364843

/-! ## A364389.P5041001232221800622

`round(A344404(3*n+1)/A195199(n+2))`
-/

namespace A364389.P5041001232221800622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A344404 (3 * n + 1) : ℚ) / (A195199 (n + 2) : ℚ))

end

end A364389.P5041001232221800622

/-! ## A364389.P9240106185134459361

`A267423(lcm(A001651(2*(n+2)), A329411(n+3)))`
-/

namespace A364389.P9240106185134459361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267423 (Int.lcm (A001651 (2 * (n + 2))) (A329411 (n + 3)))

end

end A364389.P9240106185134459361

/-! ## A364389.P4337599802081564077

`A129251(A271289(n))`
-/

namespace A364389.P4337599802081564077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129251 (A271289 n).toNat

end

end A364389.P4337599802081564077

/-! ## A364389.P5044351190615519398

`A175421(n)%A084100(n)`
-/

namespace A364389.P5044351190615519398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A175421 n) (A084100 n)

end

end A364389.P5044351190615519398

/-! ## A364389.P1949627353522939676

`and(A060576(n), A175421(n))`
-/

namespace A364389.P1949627353522939676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A060576 n) (A175421 n)

end

end A364389.P1949627353522939676

/-!
# A364391: a(n) = n - (largest nontrivial divisor of n, or 0 if there is none).

The programs for A364391, there is no canonical definition to state claims against.
-/

/-! ## A364391.P6907496684327997078

`A060681(n+1)+∑{e}[n+1, #]!%2`
-/

namespace A364391.P6907496684327997078
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060681 (n + 1) + ((Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) % 2 : ℕ) : ℤ)

end

end A364391.P6907496684327997078

/-! ## A364391.P12341465571727515472

`A080339(n+1)+A060681(n+1)`
-/

namespace A364391.P12341465571727515472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080339 (n + 1) + A060681 (n + 1)

end

end A364391.P12341465571727515472

/-! ## A364391.P16116172852563218948

`n+1-A087156(A032742(n+1))`
-/

namespace A364391.P16116172852563218948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A087156 (A032742 (n + 1)).toNat

end

end A364391.P16116172852563218948

/-! ## A364391.P11384259910734497745

`A061228(n+1)-A134889(n+1)`
-/

namespace A364391.P11384259910734497745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061228 (n + 1) - A134889 (n + 1)

end

end A364391.P11384259910734497745

/-! ## A364391.P1981745070599821043

`max(A006530(n+1), A060681(n+1))`
-/

namespace A364391.P1981745070599821043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A006530 (n + 1)) (A060681 (n + 1))

end

end A364391.P1981745070599821043

/-! ## A364391.P9441932809650640441

`max(A020639(n+1), A060681(n+1))`
-/

namespace A364391.P9441932809650640441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A020639 (n + 1)) (A060681 (n + 1))

end

end A364391.P9441932809650640441

/-! ## A364391.P12539405359194136818

`max(A055023(n+1), A060681(n+1))`
-/

namespace A364391.P12539405359194136818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A055023 (n + 1)) (A060681 (n + 1))

end

end A364391.P12539405359194136818

/-! ## A364391.P4619576854069818903

`max(A060681(n+1), A323071(n+1))`
-/

namespace A364391.P4619576854069818903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A060681 (n + 1)) (A323071 (n + 1))

end

end A364391.P4619576854069818903

/-!
# A364392: a(1)=1 and thereafter a(n) is the least number of locations 1..n-1 which can be visited in a single path beginning at i=n-1, in which one proceeds from location i to i +- a(i) (within 1..n-1) until no further unvisited location is available.

The programs for A364392, there is no canonical definition to state claims against.
-/

/-! ## A364392.P14804847703838592493

`A104484(xor(A064840(n+1), A175000(n+1)))`
-/

namespace A364392.P14804847703838592493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104484 (Int.xor (A064840 (n + 1)) (A175000 (n + 1))).toNat

end

end A364392.P14804847703838592493

/-!
# A364393: G.f. satisfies A(x) = 1 + x*(1 + 1/A(x)^2).

The programs for A364393, there is no canonical definition to state claims against.
-/

/-! ## A364393.P12873365991482227047

`A291193(A036498(n+1))`
-/

namespace A364393.P12873365991482227047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291193 (A036498 (n + 1)).toNat

end

end A364393.P12873365991482227047

/-!
# A364394: G.f. satisfies A(x) = 1 + x/A(x)*(1 + 1/A(x)).

The programs for A364394, there is no canonical definition to state claims against.
-/

/-! ## A364394.P14856109998272449895

`A366365(n)+A065368(A049964(2*n+5))`
-/

namespace A364394.P14856109998272449895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366365 n + A065368 (A049964 (2 * n + 5)).toNat

end

end A364394.P14856109998272449895

