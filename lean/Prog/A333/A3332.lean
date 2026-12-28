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
import Seq.B000.C013
import Seq.B000.C015
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C050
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
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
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
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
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
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.offset_window_closers_references
import Tactics.Generated.unfold_grind_references
import Tactics.generating_function

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A333200: Rectangular array read by antidiagonals: row n shows the primes p(k) such that p(k) = p(k-1) + 2n, with 2 prefixed to row 1.

The programs for A333200, there is no canonical definition to state claims against.
-/

/-! ## A333200.P11212173617634906999

`A000040(A333201(n+1))`
-/

namespace A333200.P11212173617634906999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A333201 (n + 1)).toNat

end

end A333200.P11212173617634906999

/-! ## A333200.P2367745735245231654

`A008578(A333201(1+n)+1)`
-/

namespace A333200.P2367745735245231654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A333201 (1 + n) + 1).toNat

end

end A333200.P2367745735245231654

/-! ## A333200.P12582451256932773519

`A182986(A333201(1+n)+1)`
-/

namespace A333200.P12582451256932773519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A333201 (1 + n) + 1).toNat

end

end A333200.P12582451256932773519

/-! ## A333200.P14510240316497916944

`∑{d}[A333201(n+1), A007444(#)]`
-/

namespace A333200.P14510240316497916944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333201 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A007444 d

end

end A333200.P14510240316497916944

/-!
# A333201: Rectangular array read by antidiagonals: row n shows the numbers k such that p(k) = prime(k-1) + 2n, where prime(k) = k-th prime, with 1 prefixed to row 1.

The programs for A333201, there is no canonical definition to state claims against.
-/

/-! ## A333201.P9591978460446980157

`A000720(A333200(1+n))`
-/

namespace A333201.P9591978460446980157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A333200 (1 + n)).toNat

end

end A333201.P9591978460446980157

/-! ## A333201.P5534274084315673297

`A003963(2*A333200(n+1))`
-/

namespace A333201.P5534274084315673297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (2 * A333200 (n + 1)).toNat

end

end A333201.P5534274084315673297

/-! ## A333201.P4698917735736039743

`A055679(2*A333200(1+n))`
-/

namespace A333201.P4698917735736039743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055679 (2 * A333200 (1 + n)).toNat

end

end A333201.P4698917735736039743

/-! ## A333201.P17622532602318507959

`A056172(2*A333200(n+1))`
-/

namespace A333201.P17622532602318507959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056172 (2 * A333200 (n + 1)).toNat

end

end A333201.P17622532602318507959

/-! ## A333201.P9732005130722507470

`A102885(A333200(n+1))`
-/

namespace A333201.P9732005130722507470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102885 (A333200 (n + 1)).toNat

end

end A333201.P9732005130722507470

/-!
# A333206: a(n) is the least decimal digit of n^3.

The programs for A333206, the canonical program `A333206.P6668117811611631188` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A333206 has offset 0).

The definition of A333206 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A054054, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A333206.P6668117811611631188

`A054054(n^3)`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A333206

/-- `A054054(n^3)` -/
def P6668117811611631188.Spec : Prop :=
  ∀ n, P6668117811611631188.a n = A333206 n

theorem P6668117811611631188.correct : P6668117811611631188.Spec := by
  intro n
  simp only [A333206]

end A333206

/-! ## A333206.P7603872620741800793

`A032554(n)%10`
-/

namespace A333206.P7603872620741800793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A032554 n) 10

end

end A333206.P7603872620741800793

namespace A333206

/-- `A032554(n)%10` -/
def P7603872620741800793.Spec : Prop :=
  ∀ n, P7603872620741800793.a n = A333206 n

end A333206

/-! ## A333206.P7751694602819653114

`(A151949(n^3)+A032553(n))%10`
-/

namespace A333206.P7751694602819653114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A151949 (n ^ 3) + A032553 n) 10

end

end A333206.P7751694602819653114

namespace A333206

/-- `(A151949(n^3)+A032553(n))%10` -/
def P7751694602819653114.Spec : Prop :=
  ∀ n, P7751694602819653114.a n = A333206 n

end A333206

/-! ## A333206.P10284456765243858642

`(A151949(A000578(n))+A004185(A032553(n)))%10`
-/

namespace A333206.P10284456765243858642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A151949 (A000578 n).toNat + A004185 (A032553 n).toNat) 10

end

end A333206.P10284456765243858642

namespace A333206

/-- `(A151949(A000578(n))+A004185(A032553(n)))%10` -/
def P10284456765243858642.Spec : Prop :=
  ∀ n, P10284456765243858642.a n = A333206 n

end A333206

/-! ## A333206.P597753654390594668

`val(A086066(n^3), 2)`
-/

namespace A333206.P597753654390594668
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A086066 (n ^ 3)).toNat 2

end

end A333206.P597753654390594668

namespace A333206

/-- `val(A086066(n^3), 2)` -/
def P597753654390594668.Spec : Prop :=
  ∀ n, (P597753654390594668.a n : ℤ) = A333206 n

end A333206

/-!
# A333207: Twin primes whose base-10 digit reversals are also twin primes.

The programs for A333207, there is no canonical definition to state claims against.
-/

/-! ## A333207.P14798191072519938123

`A118725(∑[A287383(n)]+1)`
-/

namespace A333207.P14798191072519938123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287383 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118725 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A333207.P14798191072519938123

/-! ## A333207.P10367393787586007945

`filter[A118725(n+1), A137161(#)]`
-/

namespace A333207.P10367393787586007945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118725 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A137161 (f1 j).toNat = 1) n)

end

end A333207.P10367393787586007945

/-! ## A333207.P16105998169531318346

`filter[A253717(n+2), A089829(#)]`
-/

namespace A333207.P16105998169531318346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253717 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A089829 (f1 j).toNat = 1) n)

end

end A333207.P16105998169531318346

/-! ## A333207.P3741395592874605894

`∩[A097218(n+1), A118725(n+1)]`
-/

namespace A333207.P3741395592874605894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097218 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118725 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333207.P3741395592874605894

/-! ## A333207.P18207609581359381465

`∩[A107315(n+1), A118725(n+1)]`
-/

namespace A333207.P18207609581359381465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107315 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118725 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333207.P18207609581359381465

/-!
# A333210: Variation of Van Eck's sequence A181391: a(n+1) = the minimum positive offset m from a(n) such that a(n-m-1)+a(n-m) = a(n-1)+a(n); a(n+1)=0 if no such m exists. Start with a(1) = a(2) = 0.

The programs for A333210, there is no canonical definition to state claims against.
-/

/-! ## A333210.P2978278846533253497

`A086971(∑[A261585(A037955(n))])`
-/

namespace A333210.P2978278846533253497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261585 (A037955 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086971 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A333210.P2978278846533253497

/-! ## A333210.P8239110485336485931

`A211272(A263864(A050118(n+1)))`
-/

namespace A333210.P8239110485336485931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211272 (A263864 (A050118 (n + 1)).toNat).toNat

end

end A333210.P8239110485336485931

/-! ## A333210.P17493431698372294630

`A160166(A103495(A187829(n+1)+n))`
-/

namespace A333210.P17493431698372294630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160166 (A103495 (A187829 (n + 1) + (n : ℤ)).toNat).toNat

end

end A333210.P17493431698372294630

/-! ## A333210.P4086743600488159370

`A300251(n+1)%A055098(A305961(2*(n+1)))`
-/

namespace A333210.P4086743600488159370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A300251 (n + 1)) (A055098 (A305961 (2 * (n + 1))).toNat)

end

end A333210.P4086743600488159370

/-! ## A333210.P7516487039539048534

`A007968(A351884(n+1))`
-/

namespace A333210.P7516487039539048534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007968 (A351884 (n + 1)).toNat

end

end A333210.P7516487039539048534

/-!
# A333211: Variation of Van Eck's sequence A181391: a(n+1) = the minimum positive offset m from a(n) such that a(n-m-1)*a(n-m) = a(n-1)*a(n); a(n+1)=0 if no such m exists. Start with a(1) = a(2) = 0.

The programs for A333211, there is no canonical definition to state claims against.
-/

/-! ## A333211.P17916079080547865443

`A077681(A011782(n))%∑[char[3*n]]`
-/

namespace A333211.P17916079080547865443
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A077681 (A011782 n).toNat) ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A333211.P17916079080547865443

/-! ## A333211.P17171301242521002989

`and(A005704(A024493(n)), A333632(n))`
-/

namespace A333211.P17171301242521002989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A005704 (A024493 n).toNat) (A333632 n)

end

end A333211.P17171301242521002989

/-! ## A333211.P5919534307154311764

`A162613(A187829(n+1)+10)%A008620(n)`
-/

namespace A333211.P5919534307154311764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A162613 (A187829 (n + 1) + 10).toNat) (A008620 n)

end

end A333211.P5919534307154311764

/-! ## A333211.P10869739685981530326

`A124735(A157162(n+2))`
-/

namespace A333211.P10869739685981530326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124735 (A157162 (n + 2)).toNat

end

end A333211.P10869739685981530326

/-! ## A333211.P16904768330897895741

`A224931(n+1)%A246052(A338356(n+1))`
-/

namespace A333211.P16904768330897895741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A224931 (n + 1)) (A246052 (A338356 (n + 1)).toNat)

end

end A333211.P16904768330897895741

/-!
# A333212: Lengths of maximal weakly decreasing subsequences in the sequence of prime gaps (A001223).

The programs for A333212, there is no canonical definition to state claims against.
-/

/-! ## A333212.P5918152383406005926

`Δ[comp[A333231(1+n)]]`
-/

namespace A333212.P5918152383406005926
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333231 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333212.P5918152383406005926

/-! ## A333212.P7415981031980799046

`runs[fp[A258025(n+1)]]`
-/

namespace A333212.P7415981031980799046
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258025 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A333212.P7415981031980799046

/-! ## A333212.P1075853615151516710

`Δ[comp[A046868(n+1)-1]]`
-/

namespace A333212.P1075853615151516710
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046868 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333212.P1075853615151516710

/-! ## A333212.P754496088180528323

`Δ[A000720(A068828(1+n))]`
-/

namespace A333212.P754496088180528323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A068828 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A333212.P754496088180528323

/-! ## A333212.P735522261809021607

`Δ[A003963(2*A068828(n+1))]`
-/

namespace A333212.P735522261809021607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (2 * A068828 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A333212.P735522261809021607

/-! ## A333212.P8683998404150968168

`Δ[A061395(2*A068828(n+1))]`
-/

namespace A333212.P8683998404150968168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (2 * A068828 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A333212.P8683998404150968168

/-! ## A333212.P4623968036900099037

`Δ[∪[A258025(n+1), A000538(n)]]`
-/

namespace A333212.P4623968036900099037
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258025 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000538 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333212.P4623968036900099037

/-! ## A333212.P17613926420121468426

`Δ[∪[A258025(n+1), A016911(n)]]`
-/

namespace A333212.P17613926420121468426
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258025 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016911 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333212.P17613926420121468426

/-! ## A333212.P11510426219997941106

`Δ[∪[A258025(n+1), A075931(n)]]`
-/

namespace A333212.P11510426219997941106
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258025 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075931 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333212.P11510426219997941106

/-! ## A333212.P14482151878941074500

`Δ[lt[A118534(n+1), A008578(n+1)]]`
-/

namespace A333212.P14482151878941074500
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118534 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333212.P14482151878941074500

/-!
# A333213: Triangle read by rows where T(n,k) is the number of compositions of n with k adjacent terms that are equal or increasing (weak ascents) n >= 0, 0 <= k <= n.

The programs for A333213, there is no canonical definition to state claims against.
-/

/-! ## A333213.P960625990607595298

`A285229(n)+A173920(A173917(n))`
-/

namespace A333213.P960625990607595298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285229 n + A173920 (A173917 n).toNat

end

end A333213.P960625990607595298

/-! ## A333213.P4228649810913076427

`A285229(n)+A244415(A157156(n))`
-/

namespace A333213.P4228649810913076427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285229 n + A244415 (A157156 n).toNat

end

end A333213.P4228649810913076427

/-! ## A333213.P7270060839787562740

`A321936(A001263(n+1))+A285229(n)`
-/

namespace A333213.P7270060839787562740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321936 (A001263 (n + 1)).toNat + A285229 n

end

end A333213.P7270060839787562740

/-! ## A333213.P16265411199740956159

`A285229(n)+A010894(A207613(n+1))`
-/

namespace A333213.P16265411199740956159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285229 n + A010894 ((A207613 (n + 1)).toNat + 21)

end

end A333213.P16265411199740956159

/-! ## A333213.P3527249619077215639

`A319071(A194794(n+1))`
-/

namespace A333213.P3527249619077215639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319071 (A194794 (n + 1)).toNat

end

end A333213.P3527249619077215639

/-!
# A333214: Positions of adjacent unequal terms in the sequence of differences between primes.

The programs for A333214, the canonical program `A333214.P5081371776369246504` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A333214 has offset 1).

The definition of A333214 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A333214.P13686429459173458630

`∑[A333254(1+n)]`
-/

namespace A333214.P13686429459173458630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333254 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A333214.P13686429459173458630

namespace A333214

/-- `∑[A333254(1+n)]` -/
def P13686429459173458630.Spec : Prop :=
  ∀ n, P13686429459173458630.a n = A333214 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13686429459173458630.correct : P13686429459173458630.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A333214] [A333214.P13686429459173458630.f1, A333214.P13686429459173458630.a, A333214.P5081371776369246504.f2, A333214.P5081371776369246504.f1, A333214.P5081371776369246504.a] [A001223, A001223.P5034056745985311719.a, A333254, A333254.P514510191837665396.f1, A333254.P514510191837665396.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A333214

/-! ## A333214.P5081371776369246504

`∑[runs[A001223(1+n)]]`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A333214

/-- `∑[runs[A001223(1+n)]]` -/
def P5081371776369246504.Spec : Prop :=
  ∀ n, (P5081371776369246504.a n : ℤ) = A333214 (n + 1)

theorem P5081371776369246504.correct : P5081371776369246504.Spec := by
  intro n
  simp only [A333214, Nat.add_sub_cancel]

end A333214

/-! ## A333214.P6990743762596821711

`∑[runs[A092243(n+1)]]`
-/

namespace A333214.P6990743762596821711
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092243 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A333214.P6990743762596821711

namespace A333214

/-- `∑[runs[A092243(n+1)]]` -/
def P6990743762596821711.Spec : Prop :=
  ∀ n, (P6990743762596821711.a n : ℤ) = A333214 (n + 1)

end A333214

/-! ## A333214.P15426905601350065687

`∑[runs[A140299(n)]]`
-/

namespace A333214.P15426905601350065687
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140299 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A333214.P15426905601350065687

namespace A333214

/-- `∑[runs[A140299(n)]]` -/
def P15426905601350065687.Spec : Prop :=
  ∀ n, (P15426905601350065687.a n : ℤ) = A333214 (n + 1)

end A333214

/-! ## A333214.P133387383386924014

`∑[runs[A046933(n+1)]]`
-/

namespace A333214.P133387383386924014
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046933 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A333214.P133387383386924014

namespace A333214

/-- `∑[runs[A046933(n+1)]]` -/
def P133387383386924014.Spec : Prop :=
  ∀ n, (P133387383386924014.a n : ℤ) = A333214 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P133387383386924014.correct : P133387383386924014.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A333214] [A333214.P133387383386924014.f2, A333214.P133387383386924014.f1, A333214.P133387383386924014.a, A333214.P5081371776369246504.f2, A333214.P5081371776369246504.f1, A333214.P5081371776369246504.a] [A001223, A001223.P5034056745985311719.a, A046933, A046933.P9479947770746769512.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A333214

/-! ## A333214.P5948835546456710452

`∑[runs[A062357(n+1)]]`
-/

namespace A333214.P5948835546456710452
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062357 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A333214.P5948835546456710452

namespace A333214

/-- `∑[runs[A062357(n+1)]]` -/
def P5948835546456710452.Spec : Prop :=
  ∀ n, (P5948835546456710452.a n : ℤ) = A333214 (n + 1)

end A333214

/-! ## A333214.P12230861760723883319

`∑[runs[A074927(n+1)]]`
-/

namespace A333214.P12230861760723883319
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074927 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A333214.P12230861760723883319

namespace A333214

/-- `∑[runs[A074927(n+1)]]` -/
def P12230861760723883319.Spec : Prop :=
  ∀ n, (P12230861760723883319.a n : ℤ) = A333214 (n + 1)

end A333214

/-! ## A333214.P15067922834084783557

`∑[runs[A076821(n+1)]]`
-/

namespace A333214.P15067922834084783557
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076821 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A333214.P15067922834084783557

namespace A333214

/-- `∑[runs[A076821(n+1)]]` -/
def P15067922834084783557.Spec : Prop :=
  ∀ n, (P15067922834084783557.a n : ℤ) = A333214 (n + 1)

end A333214

/-! ## A333214.P3846289478297113269

`∑[runs[A082910(n+1)]]`
-/

namespace A333214.P3846289478297113269
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082910 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A333214.P3846289478297113269

namespace A333214

/-- `∑[runs[A082910(n+1)]]` -/
def P3846289478297113269.Spec : Prop :=
  ∀ n, (P3846289478297113269.a n : ℤ) = A333214 (n + 1)

end A333214

/-! ## A333214.P14234834360955200597

`∑[runs[A100803(n+1)]]`
-/

namespace A333214.P14234834360955200597
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100803 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A333214.P14234834360955200597

namespace A333214

/-- `∑[runs[A100803(n+1)]]` -/
def P14234834360955200597.Spec : Prop :=
  ∀ n, (P14234834360955200597.a n : ℤ) = A333214 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P14234834360955200597.correct : P14234834360955200597.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A333214] [A333214.P14234834360955200597.f2, A333214.P14234834360955200597.f1, A333214.P14234834360955200597.a, A333214.P5081371776369246504.f2, A333214.P5081371776369246504.f1, A333214.P5081371776369246504.a] [A001223, A001223.P5034056745985311719.a, A100803, A100803.P18284078702291543981.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A333214

/-! ## A333214.P4520239145643631919

`∑[runs[A137780(n+1)]]`
-/

namespace A333214.P4520239145643631919
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137780 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A333214.P4520239145643631919

namespace A333214

/-- `∑[runs[A137780(n+1)]]` -/
def P4520239145643631919.Spec : Prop :=
  ∀ n, (P4520239145643631919.a n : ℤ) = A333214 (n + 1)

end A333214

/-! ## A333214.P13997825699380594177

`∑[runs[A167770(n+1)]]`
-/

namespace A333214.P13997825699380594177
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167770 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A333214.P13997825699380594177

namespace A333214

/-- `∑[runs[A167770(n+1)]]` -/
def P13997825699380594177.Spec : Prop :=
  ∀ n, (P13997825699380594177.a n : ℤ) = A333214 (n + 1)

end A333214

/-! ## A333214.P16098921212910450485

`∑[runs[A175038(n+1)]]`
-/

namespace A333214.P16098921212910450485
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175038 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A333214.P16098921212910450485

namespace A333214

/-- `∑[runs[A175038(n+1)]]` -/
def P16098921212910450485.Spec : Prop :=
  ∀ n, (P16098921212910450485.a n : ℤ) = A333214 (n + 1)

end A333214

/-! ## A333214.P6082402373223153516

`∑[runs[A218075(n+1)]]`
-/

namespace A333214.P6082402373223153516
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218075 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A333214.P6082402373223153516

namespace A333214

/-- `∑[runs[A218075(n+1)]]` -/
def P6082402373223153516.Spec : Prop :=
  ∀ n, (P6082402373223153516.a n : ℤ) = A333214 (n + 1)

end A333214

/-! ## A333214.P3829632839442019309

`∑[runs[A075526(n+1)]]`
-/

namespace A333214.P3829632839442019309
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075526 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A333214.P3829632839442019309

namespace A333214

/-- `∑[runs[A075526(n+1)]]` -/
def P3829632839442019309.Spec : Prop :=
  ∀ n, (P3829632839442019309.a n : ℤ) = A333214 (n + 1)

end A333214

/-! ## A333214.P7418439163288346098

`∑[runs[A054541(n+2)]]`
-/

namespace A333214.P7418439163288346098
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A333214.P7418439163288346098

namespace A333214

/-- `∑[runs[A054541(n+2)]]` -/
def P7418439163288346098.Spec : Prop :=
  ∀ n, (P7418439163288346098.a n : ℤ) = A333214 (n + 1)

end A333214

/-! ## A333214.P12671944771544776914

`∑[runs[A076368(n+2)]]`
-/

namespace A333214.P12671944771544776914
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076368 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A333214.P12671944771544776914

namespace A333214

/-- `∑[runs[A076368(n+2)]]` -/
def P12671944771544776914.Spec : Prop :=
  ∀ n, (P12671944771544776914.a n : ℤ) = A333214 (n + 1)

end A333214

/-! ## A333214.P12647226725348613593

`∪[A258025(n+1), A258026(n+1)]`
-/

namespace A333214.P12647226725348613593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258025 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258026 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A333214.P12647226725348613593

namespace A333214

/-- `∪[A258025(n+1), A258026(n+1)]` -/
def P12647226725348613593.Spec : Prop :=
  ∀ n, (P12647226725348613593.a n : ℤ) = A333214 (n + 1)

end A333214

/-! ## A333214.P10015860649050082387

`A033270(A178943(n+2))`
-/

namespace A333214.P10015860649050082387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033270 (A178943 (n + 2)).toNat

end

end A333214.P10015860649050082387

namespace A333214

/-- `A033270(A178943(n+2))` -/
def P10015860649050082387.Spec : Prop :=
  ∀ n, P10015860649050082387.a n = A333214 (n + 1)

end A333214

/-!
# A333215: Lengths of maximal weakly increasing subsequences in the sequence of prime gaps (A001223).

The programs for A333215, the canonical program `A333215.P5189667732100044682` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A333215 has offset 1).

The definition of A333215 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A333215.P5189667732100044682

`Δ[A258026(abs(1-n)+1)%(12*n+1)]`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A333215

/-- `Δ[A258026(abs(1-n)+1)%(12*n+1)]` -/
def P5189667732100044682.Spec : Prop :=
  ∀ n, P5189667732100044682.a n = A333215 (n + 1)

theorem P5189667732100044682.correct : P5189667732100044682.Spec := by
  intro n
  simp only [A333215, Nat.add_sub_cancel]

end A333215

/-! ## A333215.P2993250018224436075

`Δ[comp[A333230(n+1)]]`
-/

namespace A333215.P2993250018224436075
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333230 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333215.P2993250018224436075

namespace A333215

/-- `Δ[comp[A333230(n+1)]]` -/
def P2993250018224436075.Spec : Prop :=
  ∀ n, P2993250018224436075.a n = A333215 (n + 1)

end A333215

/-! ## A333215.P4961012538274099117

`runs[fp[A258026(n+1)]]`
-/

namespace A333215.P4961012538274099117
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258026 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A333215.P4961012538274099117

namespace A333215

/-- `runs[fp[A258026(n+1)]]` -/
def P4961012538274099117.Spec : Prop :=
  ∀ n, (P4961012538274099117.a n : ℤ) = A333215 (n + 1)

end A333215

/-! ## A333215.P3605444934062775768

`Δ[eq[A051701(n+1), A065091(n+1)]]`
-/

namespace A333215.P3605444934062775768
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051701 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333215.P3605444934062775768

namespace A333215

/-- `Δ[eq[A051701(n+1), A065091(n+1)]]` -/
def P3605444934062775768.Spec : Prop :=
  ∀ n, P3605444934062775768.a n = A333215 (n + 1)

end A333215

/-! ## A333215.P2877921604630661312

`Δ[eq[A000040(n+2), A051701(n+1)]]`
-/

namespace A333215.P2877921604630661312
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051701 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333215.P2877921604630661312

namespace A333215

/-- `Δ[eq[A000040(n+2), A051701(n+1)]]` -/
def P2877921604630661312.Spec : Prop :=
  ∀ n, P2877921604630661312.a n = A333215 (n + 1)

end A333215

/-! ## A333215.P7009874046843427759

`Δ[lt[A001223(n+1), A054541(n+1)]]`
-/

namespace A333215.P7009874046843427759
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333215.P7009874046843427759

namespace A333215

/-- `Δ[lt[A001223(n+1), A054541(n+1)]]` -/
def P7009874046843427759.Spec : Prop :=
  ∀ n, P7009874046843427759.a n = A333215 (n + 1)

end A333215

/-! ## A333215.P9933943619923339716

`Δ[lt[A008578(n+1), A051701(n+1)]]`
-/

namespace A333215.P9933943619923339716
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051701 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333215.P9933943619923339716

namespace A333215

/-- `Δ[lt[A008578(n+1), A051701(n+1)]]` -/
def P9933943619923339716.Spec : Prop :=
  ∀ n, P9933943619923339716.a n = A333215 (n + 1)

end A333215

/-! ## A333215.P17950399296304362341

`Δ[eq[A008578(n+3), A051701(n+1)]]`
-/

namespace A333215.P17950399296304362341
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 3)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051701 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333215.P17950399296304362341

namespace A333215

/-- `Δ[eq[A008578(n+3), A051701(n+1)]]` -/
def P17950399296304362341.Spec : Prop :=
  ∀ n, P17950399296304362341.a n = A333215 (n + 1)

end A333215

/-! ## A333215.P1378914137927850436

`Δ[lt[A054541(n+2), A054541(n+1)]]`
-/

namespace A333215.P1378914137927850436
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 2)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333215.P1378914137927850436

namespace A333215

/-- `Δ[lt[A054541(n+2), A054541(n+1)]]` -/
def P1378914137927850436.Spec : Prop :=
  ∀ n, P1378914137927850436.a n = A333215 (n + 1)

end A333215

/-! ## A333215.P3489672627463860405

`Δ[lt[A125266(n+2), A125266(n+1)]]`
-/

namespace A333215.P3489672627463860405
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125266 (n + 2)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125266 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333215.P3489672627463860405

namespace A333215

/-- `Δ[lt[A125266(n+2), A125266(n+1)]]` -/
def P3489672627463860405.Spec : Prop :=
  ∀ n, P3489672627463860405.a n = A333215 (n + 1)

end A333215

/-! ## A333215.P2795595112481873616

`Δ[record[A003963(A225493(n+1))]]`
-/

namespace A333215.P2795595112481873616
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A225493 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A333215.P2795595112481873616

namespace A333215

/-- `Δ[record[A003963(A225493(n+1))]]` -/
def P2795595112481873616.Spec : Prop :=
  ∀ n, P2795595112481873616.a n = A333215 (n + 1)

end A333215

/-!
# A333216: Lengths of maximal subsequences without adjacent equal terms in the sequence of prime gaps.

The programs for A333216, there is no canonical definition to state claims against.
-/

/-! ## A333216.P9771089224175802835

`A066875(n+1)-A173390(n+1)`
-/

namespace A333216.P9771089224175802835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066875 (n + 1) - A173390 (n + 1)

end

end A333216.P9771089224175802835

/-! ## A333216.P2059908652833205482

`Δ[A173390(1+n)]`
-/

namespace A333216.P2059908652833205482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173390 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A333216.P2059908652833205482

/-! ## A333216.P5713809335844253486

`A173390(n+2)-A173390(n+1)`
-/

namespace A333216.P5713809335844253486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173390 (n + 2) - A173390 (n + 1)

end

end A333216.P5713809335844253486

/-! ## A333216.P13640224642061762396

`Δ[record[gcd(n+2, A036263(n+1))]]`
-/

namespace A333216.P13640224642061762396
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 2 : ℤ) (A036263 (n + 1))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333216.P13640224642061762396

/-! ## A333216.P2921396650566620917

`A145024(n+1)-floor(acot(n))`
-/

namespace A333216.P2921396650566620917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145024 (n + 1) - ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A333216.P2921396650566620917

/-! ## A333216.P9036136019696451539

`Δ[A145024(n)+a(n-1)]` with `a(0)=0, a(1)=2`
-/

namespace A333216.P9036136019696451539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  A145024 n + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A333216.P9036136019696451539

/-! ## A333216.P18095481060609160661

`A145024(Δ[n²]-n)-C(2, n+2)`
-/

namespace A333216.P18095481060609160661
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145024 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat - (Nat.choose 2 (n + 2) : ℤ)

end

end A333216.P18095481060609160661

/-! ## A333216.P4298883576958273611

`A145024(n+1)-A000007(n)`
-/

namespace A333216.P4298883576958273611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145024 (n + 1) - A000007 n

end

end A333216.P4298883576958273611

/-! ## A333216.P5928723408054756379

`runs[A037203(n)]`
-/

namespace A333216.P5928723408054756379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037203 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A333216.P5928723408054756379

/-!
# A333217: Numbers k such that the k-th composition in standard order covers an initial interval of positive integers.

The programs for A333217, the canonical program `A333217.P10809682827524773043` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A333217 has offset 1).

The definition of A333217 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8232 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A333217.P15118510624912669012

`eq[1, A079068(A333219(n+1))]`
-/

namespace A333217.P15118510624912669012
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079068 (A333219 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A333217.P15118510624912669012

namespace A333217

/-- `eq[1, A079068(A333219(n+1))]` -/
def P15118510624912669012.Spec : Prop :=
  ∀ n, (P15118510624912669012.a n : ℤ) = A333217 (n + 1)

end A333217

/-! ## A333217.P10809682827524773043

`lt[A079067(A333219(1+n)), 1]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A333217

/-- `lt[A079067(A333219(1+n)), 1]` -/
def P10809682827524773043.Spec : Prop :=
  ∀ n, (P10809682827524773043.a n : ℤ) = A333217 (n + 1)

theorem P10809682827524773043.correct : P10809682827524773043.Spec := by
  intro n
  simp only [A333217, Nat.add_sub_cancel]

end A333217

/-! ## A333217.P1994220989606558845

`eq[A071364(A358506(n+1)), A358506(n+1)]`
-/

namespace A333217.P1994220989606558845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071364 (A358506 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358506 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333217.P1994220989606558845

namespace A333217

/-- `eq[A071364(A358506(n+1)), A358506(n+1)]` -/
def P1994220989606558845.Spec : Prop :=
  ∀ n, (P1994220989606558845.a n : ℤ) = A333217 (n + 1)

end A333217

/-! ## A333217.P2397293952348672197

`eq[A333766(n), A334028(n)]`
-/

namespace A333217.P2397293952348672197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333766 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334028 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333217.P2397293952348672197

namespace A333217

/-- `eq[A333766(n), A334028(n)]` -/
def P2397293952348672197.Spec : Prop :=
  ∀ n, (P2397293952348672197.a n : ℤ) = A333217 (n + 1)

end A333217

/-! ## A333217.P8923371869494637639

`eq[(A087117(n)+1)%(n+1), A001221(A333219(n+1))]`
-/

namespace A333217.P8923371869494637639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A087117 n + 1) (n + 1 : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A333219 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333217.P8923371869494637639

namespace A333217

/-- `eq[(A087117(n)+1)%(n+1), A001221(A333219(n+1))]` -/
def P8923371869494637639.Spec : Prop :=
  ∀ n, (P8923371869494637639.a n : ℤ) = A333217 (n + 1)

end A333217

/-! ## A333217.P12819035200325659717

`eq[A087117(2*n+1), A124760(A233569(n))]`
-/

namespace A333217.P12819035200325659717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087117 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124760 (A233569 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333217.P12819035200325659717

namespace A333217

/-- `eq[A087117(2*n+1), A124760(A233569(n))]` -/
def P12819035200325659717.Spec : Prop :=
  ∀ n, (P12819035200325659717.a n : ℤ) = A333217 (n + 1)

end A333217

/-!
# A333218: Numbers k such that the k-th composition in standard order is a permutation (of an initial interval).

The programs for A333218, there is no canonical definition to state claims against.
-/

/-! ## A333218.P14090296564227803964

`∪[A349051(n+1), A350250(n+1)]`
-/

namespace A333218.P14090296564227803964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350250 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A333218.P14090296564227803964

/-! ## A333218.P5312626712961640967

`∩[A233564(n+1), A333217(n+1)]`
-/

namespace A333218.P5312626712961640967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233564 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333217 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333218.P5312626712961640967

/-! ## A333218.P7708267782918495943

`eq[1, A111701(A333219(n+1))]`
-/

namespace A333218.P7708267782918495943
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111701 (A333219 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A333218.P7708267782918495943

/-! ## A333218.P14865280828085067762

`eq[A260188(n+1), A333219(n+1)]`
-/

namespace A333218.P14865280828085067762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260188 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333219 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333218.P14865280828085067762

/-! ## A333218.P9766522988226468749

`eq[A260188(n+1), A358506(n+1)]`
-/

namespace A333218.P9766522988226468749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260188 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358506 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333218.P9766522988226468749

/-!
# A333219: Heinz number of the n-th composition in standard order.

The programs for A333219, the canonical program `A333219.P12579995974548531049` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A333219 has offset 1).

The definition of A333219 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A333219.P12579995974548531049

`A382255(A006068(n))`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A333219

/-- `A382255(A006068(n))` -/
def P12579995974548531049.Spec : Prop :=
  ∀ n, P12579995974548531049.a n = A333219 (n + 1)

theorem P12579995974548531049.correct : P12579995974548531049.Spec := by
  intro n
  simp only [A333219, Nat.add_sub_cancel]

end A333219

/-! ## A333219.P9951570761814398575

`A325351(A005940(n+1))`
-/

namespace A333219.P9951570761814398575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325351 (A005940 (n + 1)).toNat

end

end A333219.P9951570761814398575

namespace A333219

/-- `A325351(A005940(n+1))` -/
def P9951570761814398575.Spec : Prop :=
  ∀ n, P9951570761814398575.a n = A333219 (n + 1)

end A333219

/-! ## A333219.P10097766503660808706

`∏{e}[A057335(n), A000040(#)]`
-/

namespace A333219.P10097766503660808706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057335 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A000040 (Nat.factorization (f1 n).natAbs p)

end

end A333219.P10097766503660808706

namespace A333219

/-- `∏{e}[A057335(n), A000040(#)]` -/
def P10097766503660808706.Spec : Prop :=
  ∀ n, P10097766503660808706.a n = A333219 (n + 1)

end A333219

/-! ## A333219.P13632152121386176580

`∏{e}[A057335(n), A028905(#)]`
-/

namespace A333219.P13632152121386176580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057335 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A028905 (Nat.factorization (f1 n).natAbs p)

end

end A333219.P13632152121386176580

namespace A333219

/-- `∏{e}[A057335(n), A028905(#)]` -/
def P13632152121386176580.Spec : Prop :=
  ∀ n, P13632152121386176580.a n = A333219 (n + 1)

end A333219

/-! ## A333219.P11682458873888171143

`A325351(A253565(n))`
-/

namespace A333219.P11682458873888171143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325351 (A253565 n).toNat

end

end A333219.P11682458873888171143

namespace A333219

/-- `A325351(A253565(n))` -/
def P11682458873888171143.Spec : Prop :=
  ∀ n, P11682458873888171143.a n = A333219 (n + 1)

end A333219

/-! ## A333219.P17223127755221028796

`A325352(2*A253565(n))`
-/

namespace A333219.P17223127755221028796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325352 (2 * A253565 n).toNat

end

end A333219.P17223127755221028796

namespace A333219

/-- `A325352(2*A253565(n))` -/
def P17223127755221028796.Spec : Prop :=
  ∀ n, P17223127755221028796.a n = A333219 (n + 1)

end A333219

/-! ## A333219.P3335513239510265176

`A246029(A071162(A385889(A071162(n))))`
-/

namespace A333219.P3335513239510265176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246029 (A071162 (A385889 (A071162 n).toNat).toNat).toNat

end

end A333219.P3335513239510265176

namespace A333219

/-- `A246029(A071162(A385889(A071162(n))))` -/
def P3335513239510265176.Spec : Prop :=
  ∀ n, P3335513239510265176.a n = A333219 (n + 1)

end A333219

/-! ## A333219.P3953853810917239956

`A383535(A019565(n))`
-/

namespace A333219.P3953853810917239956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383535 (A019565 n).toNat

end

end A333219.P3953853810917239956

namespace A333219

/-- `A383535(A019565(n))` -/
def P3953853810917239956.Spec : Prop :=
  ∀ n, P3953853810917239956.a n = A333219 (n + 1)

end A333219

/-! ## A333219.P4005576292068526298

`A181819(A057335(n))`
-/

namespace A333219.P4005576292068526298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181819 (A057335 n).toNat

end

end A333219.P4005576292068526298

namespace A333219

/-- `A181819(A057335(n))` -/
def P4005576292068526298.Spec : Prop :=
  ∀ n, P4005576292068526298.a n = A333219 (n + 1)

end A333219

/-! ## A333219.P5477884972622631014

`A358506(A343150(A343150(n+1)))`
-/

namespace A333219.P5477884972622631014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358506 (A343150 (A343150 (n + 1)).toNat).toNat

end

end A333219.P5477884972622631014

namespace A333219

/-- `A358506(A343150(A343150(n+1)))` -/
def P5477884972622631014.Spec : Prop :=
  ∀ n, P5477884972622631014.a n = A333219 (n + 1)

end A333219

/-!
# A333220: The number k such that the k-th composition in standard order consists of the prime indices of n in weakly increasing order.

The programs for A333220, there is no canonical definition to state claims against.
-/

/-! ## A333220.P16666524124838289492

`A334033(A181821(n+1))`
-/

namespace A333220.P16666524124838289492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334033 (A181821 (n + 1)).toNat

end

end A333220.P16666524124838289492

/-! ## A333220.P14845103780639874210

`A030109(A233249(2*(n+1)))`
-/

namespace A333220.P14845103780639874210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030109 (A233249 (2 * (n + 1))).toNat

end

end A333220.P14845103780639874210

/-! ## A333220.P3910357546342143716

`A059893(A233249(2*n+2))-A053644(A233249(2*n+2))`
-/

namespace A333220.P3910357546342143716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059893 (A233249 (2 * n + 2)).toNat - A053644 (A233249 (2 * n + 2)).toNat

end

end A333220.P3910357546342143716

/-! ## A333220.P10619925318014495675

`A233569(A233249(1+n))`
-/

namespace A333220.P10619925318014495675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233569 (A233249 (1 + n)).toNat

end

end A333220.P10619925318014495675

/-! ## A333220.P17861925915017531858

`A334032(A304660(n+1))`
-/

namespace A333220.P17861925915017531858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334032 (A304660 (n + 1)).toNat

end

end A333220.P17861925915017531858

/-!
# A333222: Numbers k such that every restriction of the k-th composition in standard order to a subinterval has a different sum.

The programs for A333222, there is no canonical definition to state claims against.
-/

/-! ## A333222.P15760183256124227687

`∩[A233564(n+1), A333223(n+1)]`
-/

namespace A333222.P15760183256124227687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233564 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333223 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333222.P15760183256124227687

/-! ## A333222.P503645749052152902

`∩[A333223(n+1), A333489(n+1)]`
-/

namespace A333222.P503645749052152902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333223 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333489 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333222.P503645749052152902

/-! ## A333222.P11141873630276774599

`record[2*n/A274036(2*n+1)]`
-/

namespace A333222.P11141873630276774599
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n : ℚ) / (A274036 (2 * n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A333222.P11141873630276774599

/-! ## A333222.P4545610568071013400

`lt[A274036(A145341(n+1)), 3]`
-/

namespace A333222.P4545610568071013400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274036 (A145341 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A333222.P4545610568071013400

/-! ## A333222.P6839663267360318617

`eq[1, A000010(A274036(2*n+1))]`
-/

namespace A333222.P6839663267360318617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A274036 (2 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A333222.P6839663267360318617

/-! ## A333222.P4303014918176491966

`eq[A271518(A274036(n)), A274036(2*n+1)]`
-/

namespace A333222.P4303014918176491966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271518 (A274036 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274036 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333222.P4303014918176491966

/-! ## A333222.P9468533752385512544

`eq[A000032(A332042(2*n+3)), A274036(2*n+1)]`
-/

namespace A333222.P9468533752385512544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (A332042 (2 * n + 3)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274036 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333222.P9468533752385512544

/-!
# A333223: Numbers k such that every distinct consecutive subsequence of the k-th composition in standard order has a different sum.

The programs for A333223, there is no canonical definition to state claims against.
-/

/-! ## A333223.P13865537290223673019

`eq[A124770(n), A333224(n)]`
-/

namespace A333223.P13865537290223673019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124770 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333224 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333223.P13865537290223673019

/-! ## A333223.P16551482550869773434

`eq[A124771(n), A333257(n)]`
-/

namespace A333223.P16551482550869773434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124771 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333257 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333223.P16551482550869773434

/-! ## A333223.P4364274754768639708

`lt[A124770(n), A333257(n)]`
-/

namespace A333223.P4364274754768639708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124770 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333257 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A333223.P4364274754768639708

/-! ## A333223.P985744728816925826

`eq[A124771(n)-1, A333224(n)]`
-/

namespace A333223.P985744728816925826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124771 n - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333224 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333223.P985744728816925826

/-! ## A333223.P10244645489162153697

`eq[A023443(A124771(n)), A333224(n)]`
-/

namespace A333223.P10244645489162153697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A124771 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333224 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333223.P10244645489162153697

/-! ## A333223.P10648477981345991495

`eq[A106466(2*A124770(n)), A333257(n)]`
-/

namespace A333223.P10648477981345991495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106466 (2 * A124770 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333257 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333223.P10648477981345991495

/-! ## A333223.P3571091579745724624

`lt[A124770(n), A000120(A348363(2*n+1))]`
-/

namespace A333223.P3571091579745724624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124770 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A348363 (2 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A333223.P3571091579745724624

/-!
# A333224: Number of distinct positive consecutive subsequence-sums of the k-th composition in standard order.

The programs for A333224, there is no canonical definition to state claims against.
-/

/-! ## A333224.P4682227900801167291

`A333257(n)-1`
-/

namespace A333224.P4682227900801167291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333257 n - 1

end

end A333224.P4682227900801167291

/-! ## A333224.P10259939223051960764

`A070198(n)%A333257(n)`
-/

namespace A333224.P10259939223051960764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070198 n) (A333257 n)

end

end A333224.P10259939223051960764

/-! ## A333224.P15583059638534634549

`A079782(n+1)%A333257(n)`
-/

namespace A333224.P15583059638534634549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A079782 (n + 1)) (A333257 n)

end

end A333224.P15583059638534634549

/-! ## A333224.P11366681679332089065

`A083685(n+1)%A333257(n)`
-/

namespace A333224.P11366681679332089065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083685 (n + 1)) (A333257 n)

end

end A333224.P11366681679332089065

/-! ## A333224.P11941610589520193855

`A121934(n+1)%A333257(n)`
-/

namespace A333224.P11941610589520193855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A121934 (n + 1)) (A333257 n)

end

end A333224.P11941610589520193855

/-! ## A333224.P11622608497940394392

`A030494(n+1)%A333257(n)`
-/

namespace A333224.P11622608497940394392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030494 (n + 1)) (A333257 n)

end

end A333224.P11622608497940394392

/-! ## A333224.P6934142387353458807

`A072828(n+1)%A333257(n)`
-/

namespace A333224.P6934142387353458807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A072828 (n + 1)) (A333257 n)

end

end A333224.P6934142387353458807

/-! ## A333224.P7928834898867503935

`A198277(n)%A333257(n)`
-/

namespace A333224.P7928834898867503935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A198277 n) (A333257 n)

end

end A333224.P7928834898867503935

/-! ## A333224.P10186210091872325341

`A058000(n+1)%A333257(n)`
-/

namespace A333224.P10186210091872325341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A058000 (n + 1)) (A333257 n)

end

end A333224.P10186210091872325341

/-! ## A333224.P14361931752598003303

`A084403(n+1)%A333257(n)`
-/

namespace A333224.P14361931752598003303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A084403 (n + 1)) (A333257 n)

end

end A333224.P14361931752598003303

/-!
# A333225: Position of first appearance of n in A333226 (LCMs of compositions in standard order).

The programs for A333225, there is no canonical definition to state claims against.
-/

/-! ## A333225.P4461574089388257905

`fo[A333226(n+1)-1]+1`
-/

namespace A333225.P4461574089388257905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333226 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A333225.P4461574089388257905

/-! ## A333225.P16455234700190753749

`A395303(A333492(n+1))`
-/

namespace A333225.P16455234700190753749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395303 (A333492 (n + 1)).toNat

end

end A333225.P16455234700190753749

/-! ## A333225.P1277743187219203228

`A335430(∑[n]*∑{p}[n+1, gcd(n, #)])`
-/

namespace A333225.P1277743187219203228
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335430 ((∑ j ∈ Finset.range (n + 1), f1 j) * (∑ p ∈ Nat.primeFactors (f2 n), Nat.gcd n p))

end

end A333225.P1277743187219203228

/-! ## A333225.P9507158402808751626

`A003963(∑{digits}[n, val(#+1, 6)]+3^n)`
-/

namespace A333225.P9507158402808751626
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => SequenceMachineLib.valuation (x + 1) 6).sum + 3 ^ n)

end

end A333225.P9507158402808751626

/-!
# A333226: Least common multiple of the n-th composition in standard order.

The programs for A333226, the canonical program `A333226.P8964881514253165866` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A333226 has offset 1).

The definition of A333226 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A333226.P8964881514253165866

`A290103(A333219(n+2))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A333226

/-- `A290103(A333219(n+2))` -/
def P8964881514253165866.Spec : Prop :=
  ∀ n, P8964881514253165866.a n = A333226 (n + 1)

theorem P8964881514253165866.correct : P8964881514253165866.Spec := by
  intro n
  simp only [A333226, Nat.add_sub_cancel]

end A333226

/-! ## A333226.P7631354562039497715

`A284559(A370762(n))`
-/

namespace A333226.P7631354562039497715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284559 (A370762 n).toNat

end

end A333226.P7631354562039497715

namespace A333226

/-- `A284559(A370762(n))` -/
def P7631354562039497715.Spec : Prop :=
  ∀ n, P7631354562039497715.a n = A333226 (n + 1)

end A333226

/-! ## A333226.P12612584717283898355

`A072411(A057335(n+1))`
-/

namespace A333226.P12612584717283898355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072411 (A057335 (n + 1)).toNat

end

end A333226.P12612584717283898355

namespace A333226

/-- `A072411(A057335(n+1))` -/
def P12612584717283898355.Spec : Prop :=
  ∀ n, P12612584717283898355.a n = A333226 (n + 1)

end A333226

/-! ## A333226.P3434331565568439623

`A052429(A261300(n+1))`
-/

namespace A333226.P3434331565568439623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052429 (A261300 (n + 1)).toNat

end

end A333226.P3434331565568439623

namespace A333226

/-- `A052429(A261300(n+1))` -/
def P3434331565568439623.Spec : Prop :=
  ∀ n, P3434331565568439623.a n = A333226 (n + 1)

end A333226

/-! ## A333226.P4350925667629291026

`A062078(A275536(n+1))`
-/

namespace A333226.P4350925667629291026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062078 (A275536 (n + 1)).toNat

end

end A333226.P4350925667629291026

namespace A333226

/-- `A062078(A275536(n+1))` -/
def P4350925667629291026.Spec : Prop :=
  ∀ n, P4350925667629291026.a n = A333226 (n + 1)

end A333226

/-!
# A333227: Numbers k such that the k-th composition in standard order is pairwise coprime, where a singleton is not coprime unless it is (1).

The programs for A333227, there is no canonical definition to state claims against.
-/

/-! ## A333227.P13844720524988767603

`∩[A333228(n+1), A335235(n+1)]`
-/

namespace A333227.P13844720524988767603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333228 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335235 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333227.P13844720524988767603

/-! ## A333227.P16089462295201283097

`comp[A335239(1+n)]`
-/

namespace A333227.P16089462295201283097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335239 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A333227.P16089462295201283097

/-! ## A333227.P2157684713361104102

`comp[∪[2^(n+1), A335236(n+1)]]`
-/

namespace A333227.P2157684713361104102
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335236 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A333227.P2157684713361104102

/-! ## A333227.P195996568115205966

`comp[record[A335239(A328399(n))]]`
-/

namespace A333227.P195996568115205966
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335239 (A328399 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A333227.P195996568115205966

/-! ## A333227.P15220122008045924645

`comp[record[A335239(A349315(n))]]`
-/

namespace A333227.P15220122008045924645
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335239 (A349315 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A333227.P15220122008045924645

/-! ## A333227.P6457595495217189329

`comp[∪[A335236(n+1), A155559(n)]]`
-/

namespace A333227.P6457595495217189329
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335236 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155559 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A333227.P6457595495217189329

/-! ## A333227.P6490111303508347570

`comp[∪[A335236(n+1), A335238(n+1)]]`
-/

namespace A333227.P6490111303508347570
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335236 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335238 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A333227.P6490111303508347570

/-! ## A333227.P1379104248285708372

`comp[∪[A335236(n+1), A337666(n+1)]]`
-/

namespace A333227.P1379104248285708372
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335236 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337666 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A333227.P1379104248285708372

/-! ## A333227.P18175365951173333218

`∩[A138591(n+1), A335235(n+1)]`
-/

namespace A333227.P18175365951173333218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335235 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333227.P18175365951173333218

/-! ## A333227.P5999831919971109951

`filter[A335235(n+1), A267579(#)]`
-/

namespace A333227.P5999831919971109951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335235 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267579 (f1 j).toNat = 1) n)

end

end A333227.P5999831919971109951

/-! ## A333227.P16981014487673488619

`comp[record[A335239(A133310(n))]]`
-/

namespace A333227.P16981014487673488619
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335239 (A133310 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A333227.P16981014487673488619

/-! ## A333227.P1004233472585056236

`comp[record[A335239(A286622(n))]]`
-/

namespace A333227.P1004233472585056236
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335239 (A286622 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A333227.P1004233472585056236

/-!
# A333228: Numbers k such that the distinct parts of the k-th composition in standard order (A066099) are pairwise coprime, where a singleton is not considered coprime unless it is (1).

The programs for A333228, there is no canonical definition to state claims against.
-/

/-! ## A333228.P5606391314081207321

`comp[A335238(1+n)]`
-/

namespace A333228.P5606391314081207321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335238 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A333228.P5606391314081207321

/-! ## A333228.P14440654487154473825

`comp[∪[A337666(n+1), A337695(n+1)]]`
-/

namespace A333228.P14440654487154473825
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337666 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337695 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A333228.P14440654487154473825

/-! ## A333228.P14322196653867724955

`comp[record[A335238(A116549(n))]]`
-/

namespace A333228.P14322196653867724955
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335238 (A116549 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A333228.P14322196653867724955

/-! ## A333228.P8881274572219244553

`A291166(3^C(a(n-1), 68)+n)` with `a(0)=1`
-/

namespace A333228.P8881274572219244553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A291166 (3 ^ Nat.choose (a (n - 1)).toNat 68 + n)

end

end A333228.P8881274572219244553

/-!
# A333229: First sums of the Kolakoski sequence A000002.

The programs for A333229, the canonical program `A333229.P6279008054827789908` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A333229 has offset 1).

The definition of A333229 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A333229.P6279008054827789908

`A000002(n+1)+A000002(n+2)`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A333229

/-- `A000002(n+1)+A000002(n+2)` -/
def P6279008054827789908.Spec : Prop :=
  ∀ n, P6279008054827789908.a n = A333229 (n + 1)

theorem P6279008054827789908.correct : P6279008054827789908.Spec := by
  intro n
  simp only [A333229, Nat.add_sub_cancel]

end A333229

/-! ## A333229.P341137853326575437

`dr(Δ[A000002(n+1)*(-1)^n])`
-/

namespace A333229.P341137853326575437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000002 (n + 1) * (-1) ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (f1 (n + 1) - f1 n)

end

end A333229.P341137853326575437

namespace A333229

/-- `dr(Δ[A000002(n+1)*(-1)^n])` -/
def P341137853326575437.Spec : Prop :=
  ∀ n, (P341137853326575437.a n : ℤ) = A333229 (n + 1)

end A333229

/-! ## A333229.P7265178169144861118

`A078880(1+n)+A000002(n+1)`
-/

namespace A333229.P7265178169144861118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078880 (1 + n) + A000002 (n + 1)

end

end A333229.P7265178169144861118

namespace A333229

/-- `A078880(1+n)+A000002(n+1)` -/
def P7265178169144861118.Spec : Prop :=
  ∀ n, P7265178169144861118.a n = A333229 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7265178169144861118.correct : P7265178169144861118.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A333229] [A333229.P7265178169144861118.a, A333229.P6279008054827789908.a] [A000002, A000002.P13330532946811820297.a, A078880, A078880.P10962953249147653079.a, A156253, A156253.P16782691293242481478.a]

end A333229

/-! ## A333229.P17638393404427368403

`abs(Δ[(3-A049705(n+1))*(-1)^n])`
-/

namespace A333229.P17638393404427368403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - A049705 (n + 1)) * (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A333229.P17638393404427368403

namespace A333229

/-- `abs(Δ[(3-A049705(n+1))*(-1)^n])` -/
def P17638393404427368403.Spec : Prop :=
  ∀ n, P17638393404427368403.a n = A333229 (n + 1)

end A333229

/-! ## A333229.P94278347167781316

`abs(Δ[gcd(2, A156253(n+1))/(-1)^n])`
-/

namespace A333229.P94278347167781316
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A156253 (n + 1)) : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A333229.P94278347167781316

namespace A333229

/-- `abs(Δ[gcd(2, A156253(n+1))/(-1)^n])` -/
def P94278347167781316.Spec : Prop :=
  ∀ n, P94278347167781316.a n = (A333229 (n + 1) : ℚ)

end A333229

/-! ## A333229.P15725001843375958532

`Δ[A216345(n+1)+A054353(n+1)]`
-/

namespace A333229.P15725001843375958532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216345 (n + 1) + A054353 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A333229.P15725001843375958532

namespace A333229

/-- `Δ[A216345(n+1)+A054353(n+1)]` -/
def P15725001843375958532.Spec : Prop :=
  ∀ n, P15725001843375958532.a n = A333229 (n + 1)

end A333229

/-! ## A333229.P14387409757308429864

`A078880(n+1)+Δ[A216345(n+1)]`
-/

namespace A333229.P14387409757308429864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216345 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078880 (n + 1) + (f1 (n + 1) - f1 n)

end

end A333229.P14387409757308429864

namespace A333229

/-- `A078880(n+1)+Δ[A216345(n+1)]` -/
def P14387409757308429864.Spec : Prop :=
  ∀ n, P14387409757308429864.a n = A333229 (n + 1)

end A333229

/-! ## A333229.P1756635556210871896

`A216345(n+3)-A216345(n+1)`
-/

namespace A333229.P1756635556210871896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216345 (n + 3) - A216345 (n + 1)

end

end A333229.P1756635556210871896

namespace A333229

/-- `A216345(n+3)-A216345(n+1)` -/
def P1756635556210871896.Spec : Prop :=
  ∀ n, P1756635556210871896.a n = A333229 (n + 1)

end A333229

/-! ## A333229.P10222070137689235350

`Δ[A216345(n+2)+A216345(n+1)]`
-/

namespace A333229.P10222070137689235350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216345 (n + 2) + A216345 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A333229.P10222070137689235350

namespace A333229

/-- `Δ[A216345(n+2)+A216345(n+1)]` -/
def P10222070137689235350.Spec : Prop :=
  ∀ n, P10222070137689235350.a n = A333229 (n + 1)

end A333229

/-! ## A333229.P12394905963739608109

`abs(Δ[(A123594(n+3)+1)/(-1)^n])`
-/

namespace A333229.P12394905963739608109
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123594 (n + 3) + 1 : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A333229.P12394905963739608109

namespace A333229

/-- `abs(Δ[(A123594(n+3)+1)/(-1)^n])` -/
def P12394905963739608109.Spec : Prop :=
  ∀ n, P12394905963739608109.a n = (A333229 (n + 1) : ℚ)

end A333229

/-!
# A333230: Positions of weak ascents in the sequence of differences between primes.

The programs for A333230, the canonical program `A333230.P5884877363582196228` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A333230 has offset 1).

The definition of A333230 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A333230.P5884877363582196228

`lt[A079054(n+2), 1]+1`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A333230

/-- `lt[A079054(n+2), 1]+1` -/
def P5884877363582196228.Spec : Prop :=
  ∀ n, (P5884877363582196228.a n : ℤ) = A333230 (n + 1)

theorem P5884877363582196228.correct : P5884877363582196228.Spec := by
  intro n
  simp only [A333230, Nat.add_sub_cancel]

end A333230

/-! ## A333230.P4936637139805464446

`∑[runs[A092243(n+1)+n]]`
-/

namespace A333230.P4936637139805464446
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092243 (n + 1) + (n : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A333230.P4936637139805464446

namespace A333230

/-- `∑[runs[A092243(n+1)+n]]` -/
def P4936637139805464446.Spec : Prop :=
  ∀ n, (P4936637139805464446.a n : ℤ) = A333230 (n + 1)

end A333230

/-! ## A333230.P13918745491372846202

`lt[0, A274263(n+1)]+1`
-/

namespace A333230.P13918745491372846202
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274263 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A333230.P13918745491372846202

namespace A333230

/-- `lt[0, A274263(n+1)]+1` -/
def P13918745491372846202.Spec : Prop :=
  ∀ n, (P13918745491372846202.a n : ℤ) = A333230 (n + 1)

end A333230

/-! ## A333230.P15661073083308862038

`lt[0, A107599(n+2)]+1`
-/

namespace A333230.P15661073083308862038
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107599 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A333230.P15661073083308862038

namespace A333230

/-- `lt[0, A107599(n+2)]+1` -/
def P15661073083308862038.Spec : Prop :=
  ∀ n, (P15661073083308862038.a n : ℤ) = A333230 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15661073083308862038.correct : P15661073083308862038.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A333230] [A333230.P15661073083308862038.f1, A333230.P15661073083308862038.f2, A333230.P15661073083308862038.a, A333230.P5884877363582196228.f1, A333230.P5884877363582196228.f2, A333230.P5884877363582196228.a] [A079054, A079054.P3239053489452715767.a, A107599, A107599.P10982236979352156713.a, A001223, A001223.P5034056745985311719.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A333230

/-! ## A333230.P3591345071414326160

`lt[A073272(1+n), 2]+1`
-/

namespace A333230.P3591345071414326160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073272 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A333230.P3591345071414326160

namespace A333230

/-- `lt[A073272(1+n), 2]+1` -/
def P3591345071414326160.Spec : Prop :=
  ∀ n, (P3591345071414326160.a n : ℤ) = A333230 (n + 1)

end A333230

/-! ## A333230.P8652789889362004633

`lt[A073274(n+1), 2]+1`
-/

namespace A333230.P8652789889362004633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073274 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A333230.P8652789889362004633

namespace A333230

/-- `lt[A073274(n+1), 2]+1` -/
def P8652789889362004633.Spec : Prop :=
  ∀ n, (P8652789889362004633.a n : ℤ) = A333230 (n + 1)

end A333230

/-! ## A333230.P4807139316074927996

`lt[3, Δ[A048852(n)]]`
-/

namespace A333230.P4807139316074927996
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048852 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A333230.P4807139316074927996

namespace A333230

/-- `lt[3, Δ[A048852(n)]]` -/
def P4807139316074927996.Spec : Prop :=
  ∀ n, (P4807139316074927996.a n : ℤ) = A333230 (n + 1)

end A333230

/-! ## A333230.P6507836270283694466

`lt[0, A137174(n+1)]`
-/

namespace A333230.P6507836270283694466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137174 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A333230.P6507836270283694466

namespace A333230

/-- `lt[0, A137174(n+1)]` -/
def P6507836270283694466.Spec : Prop :=
  ∀ n, (P6507836270283694466.a n : ℤ) = A333230 (n + 1)

end A333230

/-! ## A333230.P6614358289195164064

`lt[1, Δ[A050216(n)]+n]`
-/

namespace A333230.P6614358289195164064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050216 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n + (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A333230.P6614358289195164064

namespace A333230

/-- `lt[1, Δ[A050216(n)]+n]` -/
def P6614358289195164064.Spec : Prop :=
  ∀ n, (P6614358289195164064.a n : ℤ) = A333230 (n + 1)

end A333230

/-! ## A333230.P13835338632132053736

`lt[A108415(n+2), 3]+1`
-/

namespace A333230.P13835338632132053736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108415 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A333230.P13835338632132053736

namespace A333230

/-- `lt[A108415(n+2), 3]+1` -/
def P13835338632132053736.Spec : Prop :=
  ∀ n, (P13835338632132053736.a n : ℤ) = A333230 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P13835338632132053736.correct : P13835338632132053736.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A333230] [A333230.P13835338632132053736.f1, A333230.P13835338632132053736.f2, A333230.P13835338632132053736.a, A333230.P5884877363582196228.f1, A333230.P5884877363582196228.f2, A333230.P5884877363582196228.a] [A079054, A079054.P3239053489452715767.a, A108415, A108415.P2840327006876639433.a, A001223, A001223.P5034056745985311719.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A333230

/-! ## A333230.P10331986018897063750

`eq[A008578(n+1), A051701(n+1)]`
-/

namespace A333230.P10331986018897063750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051701 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333230.P10331986018897063750

namespace A333230

/-- `eq[A008578(n+1), A051701(n+1)]` -/
def P10331986018897063750.Spec : Prop :=
  ∀ n, (P10331986018897063750.a n : ℤ) = A333230 (n + 1)

end A333230

/-! ## A333230.P1368271856453116270

`eq[A051702(n+1), A054541(n+1)]`
-/

namespace A333230.P1368271856453116270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051702 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333230.P1368271856453116270

namespace A333230

/-- `eq[A051702(n+1), A054541(n+1)]` -/
def P1368271856453116270.Spec : Prop :=
  ∀ n, (P1368271856453116270.a n : ℤ) = A333230 (n + 1)

end A333230

/-! ## A333230.P12063986847029825294

`eq[A051702(n+1), A125266(n+1)]`
-/

namespace A333230.P12063986847029825294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051702 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125266 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333230.P12063986847029825294

namespace A333230

/-- `eq[A051702(n+1), A125266(n+1)]` -/
def P12063986847029825294.Spec : Prop :=
  ∀ n, (P12063986847029825294.a n : ℤ) = A333230 (n + 1)

end A333230

/-! ## A333230.P17695548835117731429

`eq[A051701(n+1), A182986(n+1)]`
-/

namespace A333230.P17695548835117731429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051701 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333230.P17695548835117731429

namespace A333230

/-- `eq[A051701(n+1), A182986(n+1)]` -/
def P17695548835117731429.Spec : Prop :=
  ∀ n, (P17695548835117731429.a n : ℤ) = A333230 (n + 1)

end A333230

/-! ## A333230.P5995528891323769816

`A000720(A147813(n+1))`
-/

namespace A333230.P5995528891323769816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A147813 (n + 1)).toNat

end

end A333230.P5995528891323769816

namespace A333230

/-- `A000720(A147813(n+1))` -/
def P5995528891323769816.Spec : Prop :=
  ∀ n, P5995528891323769816.a n = A333230 (n + 1)

end A333230

/-! ## A333230.P3953289620629731413

`∪[A064113(n+1), A258025(n+1)]`
-/

namespace A333230.P3953289620629731413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064113 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258025 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A333230.P3953289620629731413

namespace A333230

/-- `∪[A064113(n+1), A258025(n+1)]` -/
def P3953289620629731413.Spec : Prop :=
  ∀ n, (P3953289620629731413.a n : ℤ) = A333230 (n + 1)

end A333230

/-!
# A333231: Positions of weak descents in the sequence of differences between primes.

The programs for A333231, the canonical program `A333231.P1466666047713681796` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A333231 has offset 1).

The definition of A333231 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A333231.P1466666047713681796

`A046868(1+n)-1`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A333231

/-- `A046868(1+n)-1` -/
def P1466666047713681796.Spec : Prop :=
  ∀ n, P1466666047713681796.a n = A333231 (n + 1)

theorem P1466666047713681796.correct : P1466666047713681796.Spec := by
  intro n
  simp only [A333231, Nat.add_sub_cancel]

end A333231

/-! ## A333231.P10792013455217047594

`lt[A036263(1+n), 1]+1`
-/

namespace A333231.P10792013455217047594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036263 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A333231.P10792013455217047594

namespace A333231

/-- `lt[A036263(1+n), 1]+1` -/
def P10792013455217047594.Spec : Prop :=
  ∀ n, (P10792013455217047594.a n : ℤ) = A333231 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10792013455217047594.correct : P10792013455217047594.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A333231] [A333231.P10792013455217047594.f1, A333231.P10792013455217047594.f2, A333231.P10792013455217047594.a, A333231.P1466666047713681796.a] [A036263, A036263.P14888342997651084870.a, A046868, A046868.P3478574669204923049.f1, A046868.P3478574669204923049.f2, A046868.P3478574669204923049.a, A001223, A001223.P5034056745985311719.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A333231

/-! ## A333231.P7530542190900758960

`∪[A064113(n+1), A258026(n+1)]`
-/

namespace A333231.P7530542190900758960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064113 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258026 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A333231.P7530542190900758960

namespace A333231

/-- `∪[A064113(n+1), A258026(n+1)]` -/
def P7530542190900758960.Spec : Prop :=
  ∀ n, (P7530542190900758960.a n : ℤ) = A333231 (n + 1)

end A333231

/-! ## A333231.P248120313582896194

`lt[Δ[A050216(n)], n]`
-/

namespace A333231.P248120313582896194
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050216 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A333231.P248120313582896194

namespace A333231

/-- `lt[Δ[A050216(n)], n]` -/
def P248120313582896194.Spec : Prop :=
  ∀ n, (P248120313582896194.a n : ℤ) = A333231 (n + 1)

end A333231

/-! ## A333231.P237668937578111259

`lt[Δ[A076368(n+1)], 1]`
-/

namespace A333231.P237668937578111259
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076368 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A333231.P237668937578111259

namespace A333231

/-- `lt[Δ[A076368(n+1)], 1]` -/
def P237668937578111259.Spec : Prop :=
  ∀ n, (P237668937578111259.a n : ℤ) = A333231 (n + 1)

end A333231

/-! ## A333231.P9247176233584223239

`lt[0, A056221(n+1)]+1`
-/

namespace A333231.P9247176233584223239
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056221 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A333231.P9247176233584223239

namespace A333231

/-- `lt[0, A056221(n+1)]+1` -/
def P9247176233584223239.Spec : Prop :=
  ∀ n, (P9247176233584223239.a n : ℤ) = A333231 (n + 1)

end A333231

/-! ## A333231.P566313911700117717

`lt[0, A073272(n+1)]+1`
-/

namespace A333231.P566313911700117717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073272 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A333231.P566313911700117717

namespace A333231

/-- `lt[0, A073272(n+1)]+1` -/
def P566313911700117717.Spec : Prop :=
  ∀ n, (P566313911700117717.a n : ℤ) = A333231 (n + 1)

end A333231

/-! ## A333231.P4801730566164645072

`lt[1, A228098(n+1)]+1`
-/

namespace A333231.P4801730566164645072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228098 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A333231.P4801730566164645072

namespace A333231

/-- `lt[1, A228098(n+1)]+1` -/
def P4801730566164645072.Spec : Prop :=
  ∀ n, (P4801730566164645072.a n : ℤ) = A333231 (n + 1)

end A333231

/-! ## A333231.P14818210607060854943

`lt[1, A108415(n+2)]+1`
-/

namespace A333231.P14818210607060854943
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108415 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A333231.P14818210607060854943

namespace A333231

/-- `lt[1, A108415(n+2)]+1` -/
def P14818210607060854943.Spec : Prop :=
  ∀ n, (P14818210607060854943.a n : ℤ) = A333231 (n + 1)

end A333231

/-! ## A333231.P18394715866378253555

`lt[A320146(n+2), n]+1`
-/

namespace A333231.P18394715866378253555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320146 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A333231.P18394715866378253555

namespace A333231

/-- `lt[A320146(n+2), n]+1` -/
def P18394715866378253555.Spec : Prop :=
  ∀ n, (P18394715866378253555.a n : ℤ) = A333231 (n + 1)

end A333231

/-! ## A333231.P2446099363221067417

`A023443(A046868(n+1))`
-/

namespace A333231.P2446099363221067417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A046868 (n + 1)).toNat

end

end A333231.P2446099363221067417

namespace A333231

/-- `A023443(A046868(n+1))` -/
def P2446099363221067417.Spec : Prop :=
  ∀ n, P2446099363221067417.a n = A333231 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2446099363221067417.correct : P2446099363221067417.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A333231] [A333231.P2446099363221067417.a, A333231.P1466666047713681796.a] [A023443, A023443.P2966051066474347068.a, A046868, A046868.P3478574669204923049.f1, A046868.P3478574669204923049.f2, A046868.P3478574669204923049.a, A036263, A036263.P14888342997651084870.a, A001223, A001223.P5034056745985311719.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A333231

/-! ## A333231.P12079788354753528470

`A000720(A372209(n+1))`
-/

namespace A333231.P12079788354753528470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A372209 (n + 1)).toNat

end

end A333231.P12079788354753528470

namespace A333231

/-- `A000720(A372209(n+1))` -/
def P12079788354753528470.Spec : Prop :=
  ∀ n, P12079788354753528470.a n = A333231 (n + 1)

end A333231

/-! ## A333231.P13856587480641816889

`A258025(n+1)-A391658(n+1)`
-/

namespace A333231.P13856587480641816889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258025 (n + 1) - A391658 (n + 1)

end

end A333231.P13856587480641816889

namespace A333231

/-- `A258025(n+1)-A391658(n+1)` -/
def P13856587480641816889.Spec : Prop :=
  ∀ n, P13856587480641816889.a n = A333231 (n + 1)

end A333231

/-! ## A333231.P8988604052385222271

`A033270(A046869(n+1))`
-/

namespace A333231.P8988604052385222271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033270 (A046869 (n + 1)).toNat

end

end A333231.P8988604052385222271

namespace A333231

/-- `A033270(A046869(n+1))` -/
def P8988604052385222271.Spec : Prop :=
  ∀ n, P8988604052385222271.a n = A333231 (n + 1)

end A333231

/-!
# A333233: Number of free Tangles of size n.

The programs for A333233, there is no canonical definition to state claims against.
-/

/-! ## A333233.P5967325709046434129

`A026834(A150238(n))`
-/

namespace A333233.P5967325709046434129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026834 (A150238 n).toNat

end

end A333233.P5967325709046434129

/-! ## A333233.P2403767886506802374

`A108141(A148424(n))`
-/

namespace A333233.P2403767886506802374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108141 (A148424 n).toNat

end

end A333233.P2403767886506802374

/-! ## A333233.P16764378195220657933

`A316997(A148915(n))`
-/

namespace A333233.P16764378195220657933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316997 (A148915 n).toNat

end

end A333233.P16764378195220657933

/-!
# A333235: a(n) is the product of indices of unitary prime power divisors of n.

The programs for A333235, there is no canonical definition to state claims against.
-/

/-! ## A333235.P16490438390292145360

`∏{p}[A338224(1+n), A000720(#)]`
-/

namespace A333235.P16490438390292145360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338224 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A000720 p

end

end A333235.P16490438390292145360

/-! ## A333235.P589164823626855568

`∏{p}[A338224(n+1), A058933(#)]`
-/

namespace A333235.P589164823626855568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338224 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A058933 p

end

end A333235.P589164823626855568

/-! ## A333235.P8200649643861345078

`∏{p}[A338224(n+1), A065770(#)]`
-/

namespace A333235.P8200649643861345078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338224 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A065770 p

end

end A333235.P8200649643861345078

/-! ## A333235.P752440042233676514

`∏{p}[A338224(n+1), A055396(#)]`
-/

namespace A333235.P752440042233676514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338224 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A055396 p

end

end A333235.P752440042233676514

/-! ## A333235.P13768595924599573438

`∏{p}[A338224(n+1), A056239(#)]`
-/

namespace A333235.P13768595924599573438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338224 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A056239 p

end

end A333235.P13768595924599573438

/-! ## A333235.P2181199043454484535

`∏{p}[A338224(n+1), A003977(#)-1]`
-/

namespace A333235.P2181199043454484535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338224 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (A003977 p - 1)

end

end A333235.P2181199043454484535

/-! ## A333235.P14360983273136594242

`∏{p}[A338224(n+1), A036234(#-1)]`
-/

namespace A333235.P14360983273136594242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338224 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A036234 (p - 1)

end

end A333235.P14360983273136594242

/-! ## A333235.P5936829383313096345

`∏{p}[A338224(n+1), A064553(#)-1]`
-/

namespace A333235.P5936829383313096345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338224 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (A064553 p - 1)

end

end A333235.P5936829383313096345

/-! ## A333235.P10648229961475235791

`∏{p}[A338224(n+1), A318994(#)-1]`
-/

namespace A333235.P10648229961475235791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338224 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (A318994 p - 1)

end

end A333235.P10648229961475235791

/-! ## A333235.P2899071910536101808

`A003963(A338224(n+1))`
-/

namespace A333235.P2899071910536101808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A338224 (n + 1)).toNat

end

end A333235.P2899071910536101808

/-! ## A333235.P12859856041941561971

`A156061(2*A338224(n+1))`
-/

namespace A333235.P12859856041941561971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156061 (2 * A338224 (n + 1)).toNat

end

end A333235.P12859856041941561971

/-!
# A333237: Numbers k such that 1/k contains at least one '9' in its decimal expansion.

The programs for A333237, there is no canonical definition to state claims against.
-/

/-! ## A333237.P5137235471755507527

`lt[8, A333236(n+1)]+1`
-/

namespace A333237.P5137235471755507527
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333236 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A333237.P5137235471755507527

/-! ## A333237.P7535272191354067298

`eq[9, A333236(n+2)]+2`
-/

namespace A333237.P7535272191354067298
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333236 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A333237.P7535272191354067298

/-! ## A333237.P15852890694862566945

`lt[8, A333236(A028310(n))]`
-/

namespace A333237.P15852890694862566945
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333236 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A333237.P15852890694862566945

/-! ## A333237.P18108321537653407870

`A020725(lt[8, A333236(n+1)])`
-/

namespace A333237.P18108321537653407870
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333236 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A333237.P18108321537653407870

/-! ## A333237.P7323841007851765540

`A063660(lt[8, A333236(n+1)])`
-/

namespace A333237.P7323841007851765540
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333236 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063660 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A333237.P7323841007851765540

/-! ## A333237.P16180071691135461121

`A065475(eq[9, A333236(n+1)])`
-/

namespace A333237.P16180071691135461121
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333236 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A333237.P16180071691135461121

/-! ## A333237.P5445940616793899540

`A114637(eq[9, A333236(n+1)])`
-/

namespace A333237.P5445940616793899540
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333236 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114637 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A333237.P5445940616793899540

/-! ## A333237.P7402123435137913516

`A153152(eq[9, A333236(n+1)])`
-/

namespace A333237.P7402123435137913516
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333236 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A333237.P7402123435137913516

/-!
# A333238: Irregular table where row n lists the distinct smallest primes p of prime partitions of n.

The programs for A333238, there is no canonical definition to state claims against.
-/

/-! ## A333238.P2786849277065563611

`A020639(A221880(n+1)+A027423(n))`
-/

namespace A333238.P2786849277065563611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A221880 (n + 1) + A027423 n).toNat

end

end A333238.P2786849277065563611

/-! ## A333238.P4304368947453433206

`A326810(A326178(n)^A298642(n))`
-/

namespace A333238.P4304368947453433206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326810 (SequenceMachineLib.roundAway ((A326178 n : ℚ) ^ (A298642 n : ℤ))).toNat

end

end A333238.P4304368947453433206

/-! ## A333238.P11515601136060424879

`A240755((A371088(n+1)+A098578(n))²)`
-/

namespace A333238.P11515601136060424879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240755 ((A371088 (n + 1) + A098578 n) ^ 2).toNat

end

end A333238.P11515601136060424879

/-! ## A333238.P4822167405682297050

`A301987(A175488(n+2)%A213321(3*n+2))`
-/

namespace A333238.P4822167405682297050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301987 (Int.tmod (A175488 (n + 2)) (A213321 (3 * n + 2))).toNat

end

end A333238.P4822167405682297050

/-! ## A333238.P15778616731356364741

`A089993(A227571(n))`
-/

namespace A333238.P15778616731356364741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089993 (A227571 n).toNat

end

end A333238.P15778616731356364741

/-!
# A333241: Numbers k such that the number of primes p with k < p < (9/8) * k increases to a new record.

The programs for A333241, there is no canonical definition to state claims against.
-/

/-! ## A333241.P2587453463793605028

`fo[A327802(n+1)]+1`
-/

namespace A333241.P2587453463793605028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327802 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A333241.P2587453463793605028

/-!
# A333242: Prime numbers with an odd number of steps in their prime index chain.

The programs for A333242, the canonical program `A333242.P7039414772818827549` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A333242 has offset 1).

The definition of A333242 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A262275, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A333242.P7039414772818827549

`A000720(A262275(n+1))`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A333242

/-- `A000720(A262275(n+1))` -/
def P7039414772818827549.Spec : Prop :=
  ∀ n, P7039414772818827549.a n = A333242 (n + 1)

theorem P7039414772818827549.correct : P7039414772818827549.Spec := by
  intro n
  simp only [A333242, Nat.add_sub_cancel]

end A333242

/-! ## A333242.P4075940603119040531

`∪[A007821(n+1), A333243(n+1)]`
-/

namespace A333242.P4075940603119040531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007821 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333243 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A333242.P4075940603119040531

namespace A333242

/-- `∪[A007821(n+1), A333243(n+1)]` -/
def P4075940603119040531.Spec : Prop :=
  ∀ n, (P4075940603119040531.a n : ℤ) = A333242 (n + 1)

end A333242

/-! ## A333242.P14130362610084705985

`A000040(A121543(1+n))`
-/

namespace A333242.P14130362610084705985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A121543 (1 + n)).toNat

end

end A333242.P14130362610084705985

namespace A333242

/-- `A000040(A121543(1+n))` -/
def P14130362610084705985.Spec : Prop :=
  ∀ n, P14130362610084705985.a n = A333242 (n + 1)

end A333242

/-! ## A333242.P4993727691030154616

`A182986(A121543(n+1)+1)`
-/

namespace A333242.P4993727691030154616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A121543 (n + 1) + 1).toNat

end

end A333242.P4993727691030154616

namespace A333242

/-- `A182986(A121543(n+1)+1)` -/
def P4993727691030154616.Spec : Prop :=
  ∀ n, P4993727691030154616.a n = A333242 (n + 1)

end A333242

/-! ## A333242.P16203585937537678293

`filter[A260442(n), A373338(#)]`
-/

namespace A333242.P16203585937537678293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260442 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373338 (f1 j).toNat = 1) n)

end

end A333242.P16203585937537678293

namespace A333242

/-- `filter[A260442(n), A373338(#)]` -/
def P16203585937537678293.Spec : Prop :=
  ∀ n, P16203585937537678293.a n = A333242 (n + 1)

end A333242

/-! ## A333242.P9966346674164575706

`filter[A000040(n+1), A373338(#)]`
-/

namespace A333242.P9966346674164575706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373338 (f1 j).toNat = 1) n)

end

end A333242.P9966346674164575706

namespace A333242

/-- `filter[A000040(n+1), A373338(#)]` -/
def P9966346674164575706.Spec : Prop :=
  ∀ n, P9966346674164575706.a n = A333242 (n + 1)

end A333242

/-! ## A333242.P13014957443390170959

`filter[A000430(n+1), A373338(#)]`
-/

namespace A333242.P13014957443390170959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000430 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373338 (f1 j).toNat = 1) n)

end

end A333242.P13014957443390170959

namespace A333242

/-- `filter[A000430(n+1), A373338(#)]` -/
def P13014957443390170959.Spec : Prop :=
  ∀ n, P13014957443390170959.a n = A333242 (n + 1)

end A333242

/-! ## A333242.P13458612932183185689

`filter[A000961(n+1), A373338(#)]`
-/

namespace A333242.P13458612932183185689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373338 (f1 j).toNat = 1) n)

end

end A333242.P13458612932183185689

namespace A333242

/-- `filter[A000961(n+1), A373338(#)]` -/
def P13458612932183185689.Spec : Prop :=
  ∀ n, P13458612932183185689.a n = A333242 (n + 1)

end A333242

/-! ## A333242.P9248462034203011602

`filter[A008578(n+1), A373338(#)]`
-/

namespace A333242.P9248462034203011602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373338 (f1 j).toNat = 1) n)

end

end A333242.P9248462034203011602

namespace A333242

/-- `filter[A008578(n+1), A373338(#)]` -/
def P9248462034203011602.Spec : Prop :=
  ∀ n, P9248462034203011602.a n = A333242 (n + 1)

end A333242

/-! ## A333242.P1958611355891261267

`filter[A009087(n+1), A373338(#)]`
-/

namespace A333242.P1958611355891261267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009087 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373338 (f1 j).toNat = 1) n)

end

end A333242.P1958611355891261267

namespace A333242

/-- `filter[A009087(n+1), A373338(#)]` -/
def P1958611355891261267.Spec : Prop :=
  ∀ n, P1958611355891261267.a n = A333242 (n + 1)

end A333242

/-! ## A333242.P8764043885203392698

`filter[A015919(n+1), A373338(#)]`
-/

namespace A333242.P8764043885203392698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015919 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373338 (f1 j).toNat = 1) n)

end

end A333242.P8764043885203392698

namespace A333242

/-- `filter[A015919(n+1), A373338(#)]` -/
def P8764043885203392698.Spec : Prop :=
  ∀ n, P8764043885203392698.a n = A333242 (n + 1)

end A333242

/-! ## A333242.P14150378742571985981

`filter[A033946(n+1), A373338(#)]`
-/

namespace A333242.P14150378742571985981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373338 (f1 j).toNat = 1) n)

end

end A333242.P14150378742571985981

namespace A333242

/-- `filter[A033946(n+1), A373338(#)]` -/
def P14150378742571985981.Spec : Prop :=
  ∀ n, P14150378742571985981.a n = A333242 (n + 1)

end A333242

/-! ## A333242.P15672258517052965880

`filter[A045344(n+1), A373338(#)]`
-/

namespace A333242.P15672258517052965880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373338 (f1 j).toNat = 1) n)

end

end A333242.P15672258517052965880

namespace A333242

/-- `filter[A045344(n+1), A373338(#)]` -/
def P15672258517052965880.Spec : Prop :=
  ∀ n, P15672258517052965880.a n = A333242 (n + 1)

end A333242

/-! ## A333242.P6235585566587460184

`filter[A046022(n+1), A373338(#)]`
-/

namespace A333242.P6235585566587460184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373338 (f1 j).toNat = 1) n)

end

end A333242.P6235585566587460184

namespace A333242

/-- `filter[A046022(n+1), A373338(#)]` -/
def P6235585566587460184.Spec : Prop :=
  ∀ n, P6235585566587460184.a n = A333242 (n + 1)

end A333242

/-! ## A333242.P15223217537412631431

`filter[A050376(n+1), A373338(#)]`
-/

namespace A333242.P15223217537412631431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050376 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373338 (f1 j).toNat = 1) n)

end

end A333242.P15223217537412631431

namespace A333242

/-- `filter[A050376(n+1), A373338(#)]` -/
def P15223217537412631431.Spec : Prop :=
  ∀ n, P15223217537412631431.a n = A333242 (n + 1)

end A333242

/-! ## A333242.P15058492334086134399

`filter[A051948(n+1), A373338(#)]`
-/

namespace A333242.P15058492334086134399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373338 (f1 j).toNat = 1) n)

end

end A333242.P15058492334086134399

namespace A333242

/-- `filter[A051948(n+1), A373338(#)]` -/
def P15058492334086134399.Spec : Prop :=
  ∀ n, P15058492334086134399.a n = A333242 (n + 1)

end A333242

/-! ## A333242.P8419516033617715206

`filter[A053577(n+1), A373338(#)]`
-/

namespace A333242.P8419516033617715206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053577 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373338 (f1 j).toNat = 1) n)

end

end A333242.P8419516033617715206

namespace A333242

/-- `filter[A053577(n+1), A373338(#)]` -/
def P8419516033617715206.Spec : Prop :=
  ∀ n, P8419516033617715206.a n = A333242 (n + 1)

end A333242

/-! ## A333242.P15143457879881056433

`filter[A053813(n+1), A373338(#)]`
-/

namespace A333242.P15143457879881056433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373338 (f1 j).toNat = 1) n)

end

end A333242.P15143457879881056433

namespace A333242

/-- `filter[A053813(n+1), A373338(#)]` -/
def P15143457879881056433.Spec : Prop :=
  ∀ n, P15143457879881056433.a n = A333242 (n + 1)

end A333242

/-! ## A333242.P1910488527679490084

`filter[A055977(n+1), A373338(#)]`
-/

namespace A333242.P1910488527679490084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055977 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373338 (f1 j).toNat = 1) n)

end

end A333242.P1910488527679490084

namespace A333242

/-- `filter[A055977(n+1), A373338(#)]` -/
def P1910488527679490084.Spec : Prop :=
  ∀ n, P1910488527679490084.a n = A333242 (n + 1)

end A333242

/-! ## A333242.P11634365947279719910

`filter[A081998(n), A373338(#)]`
-/

namespace A333242.P11634365947279719910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081998 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373338 (f1 j).toNat = 1) n)

end

end A333242.P11634365947279719910

namespace A333242

/-- `filter[A081998(n), A373338(#)]` -/
def P11634365947279719910.Spec : Prop :=
  ∀ n, P11634365947279719910.a n = A333242 (n + 1)

end A333242

/-!
# A333243: Prime numbers with prime indices in A262275.

The programs for A333243, the canonical program `A333243.P1594209930039266344` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A333243 has offset 1).

The definition of A333243 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A262275, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A333243.P1594209930039266344

`A000040(A262275(n+1))`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A333243

/-- `A000040(A262275(n+1))` -/
def P1594209930039266344.Spec : Prop :=
  ∀ n, P1594209930039266344.a n = A333243 (n + 1)

theorem P1594209930039266344.correct : P1594209930039266344.Spec := by
  intro n
  simp only [A333243, Nat.add_sub_cancel]

end A333243

/-! ## A333243.P66947992704787418

`∪[A049079(n+1), A358179(n+1)]`
-/

namespace A333243.P66947992704787418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049079 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358179 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A333243.P66947992704787418

namespace A333243

/-- `∪[A049079(n+1), A358179(n+1)]` -/
def P66947992704787418.Spec : Prop :=
  ∀ n, (P66947992704787418.a n : ℤ) = A333243 (n + 1)

end A333243

/-! ## A333243.P13259804304534413841

`A038580(A121543(1+n))`
-/

namespace A333243.P13259804304534413841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038580 (A121543 (1 + n)).toNat

end

end A333243.P13259804304534413841

namespace A333243

/-- `A038580(A121543(1+n))` -/
def P13259804304534413841.Spec : Prop :=
  ∀ n, P13259804304534413841.a n = A333243 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13259804304534413841.correct : P13259804304534413841.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A333243] [A333243.P13259804304534413841.a, A333243.P1594209930039266344.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A038580, A038580.P18310898613718582429.a, A121543, A121543.P10944832784654695596.f1, A121543.P10944832784654695596.f2, A121543.P10944832784654695596.a, A262275, A262275.P16352779062524655968.a, A006450, A006450.P16445646407241112379.a, A049084, A049084.P10934933317972537770.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a]

end A333243

/-! ## A333243.P7693159868503684355

`A006450(A333242(n+1))`
-/

namespace A333243.P7693159868503684355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (A333242 (n + 1)).toNat

end

end A333243.P7693159868503684355

namespace A333243

/-- `A006450(A333242(n+1))` -/
def P7693159868503684355.Spec : Prop :=
  ∀ n, P7693159868503684355.a n = A333243 (n + 1)

end A333243

/-! ## A333243.P10128542922254778193

`∩[A038580(n+1), A333242(n+1)]`
-/

namespace A333243.P10128542922254778193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038580 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333242 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333243.P10128542922254778193

namespace A333243

/-- `∩[A038580(n+1), A333242(n+1)]` -/
def P10128542922254778193.Spec : Prop :=
  ∀ n, (P10128542922254778193.a n : ℤ) = A333243 (n + 1)

end A333243

/-! ## A333243.P17873843534887918914

`∩[A076610(n+1), A333242(n+1)]`
-/

namespace A333243.P17873843534887918914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333242 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333243.P17873843534887918914

namespace A333243

/-- `∩[A076610(n+1), A333242(n+1)]` -/
def P17873843534887918914.Spec : Prop :=
  ∀ n, (P17873843534887918914.a n : ℤ) = A333243 (n + 1)

end A333243

/-! ## A333243.P7084091234512193601

`∩[A117483(n+1), A333242(n+1)]`
-/

namespace A333243.P7084091234512193601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117483 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333242 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333243.P7084091234512193601

namespace A333243

/-- `∩[A117483(n+1), A333242(n+1)]` -/
def P7084091234512193601.Spec : Prop :=
  ∀ n, (P7084091234512193601.a n : ℤ) = A333243 (n + 1)

end A333243

/-! ## A333243.P14325330738317961761

`∩[A302590(n+1), A333242(n+1)]`
-/

namespace A333243.P14325330738317961761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302590 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333242 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333243.P14325330738317961761

namespace A333243

/-- `∩[A302590(n+1), A333242(n+1)]` -/
def P14325330738317961761.Spec : Prop :=
  ∀ n, (P14325330738317961761.a n : ℤ) = A333243 (n + 1)

end A333243

/-! ## A333243.P1086102333297303633

`∩[A302596(n+1), A333242(n+1)]`
-/

namespace A333243.P1086102333297303633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302596 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333242 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333243.P1086102333297303633

namespace A333243

/-- `∩[A302596(n+1), A333242(n+1)]` -/
def P1086102333297303633.Spec : Prop :=
  ∀ n, (P1086102333297303633.a n : ℤ) = A333243 (n + 1)

end A333243

/-! ## A333243.P11859445715663496046

`∩[A316092(n+1), A333242(n+1)]`
-/

namespace A333243.P11859445715663496046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333242 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333243.P11859445715663496046

namespace A333243

/-- `∩[A316092(n+1), A333242(n+1)]` -/
def P11859445715663496046.Spec : Prop :=
  ∀ n, (P11859445715663496046.a n : ℤ) = A333243 (n + 1)

end A333243

/-! ## A333243.P14786549302992061387

`∩[A316151(n+1), A333242(n+1)]`
-/

namespace A333243.P14786549302992061387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316151 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333242 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333243.P14786549302992061387

namespace A333243

/-- `∩[A316151(n+1), A333242(n+1)]` -/
def P14786549302992061387.Spec : Prop :=
  ∀ n, (P14786549302992061387.a n : ℤ) = A333243 (n + 1)

end A333243

/-! ## A333243.P2408873645021666891

`∩[A316520(n+1), A333242(n+1)]`
-/

namespace A333243.P2408873645021666891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316520 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333242 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333243.P2408873645021666891

namespace A333243

/-- `∩[A316520(n+1), A333242(n+1)]` -/
def P2408873645021666891.Spec : Prop :=
  ∀ n, (P2408873645021666891.a n : ℤ) = A333243 (n + 1)

end A333243

/-! ## A333243.P13415810894329069437

`∩[A333242(n+1), A368101(n+1)]`
-/

namespace A333243.P13415810894329069437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333242 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368101 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333243.P13415810894329069437

namespace A333243

/-- `∩[A333242(n+1), A368101(n+1)]` -/
def P13415810894329069437.Spec : Prop :=
  ∀ n, (P13415810894329069437.a n : ℤ) = A333243 (n + 1)

end A333243

/-! ## A333243.P1518027088731061922

`∩[A333242(n+1), A371165(n+1)]`
-/

namespace A333243.P1518027088731061922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333242 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371165 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333243.P1518027088731061922

namespace A333243

/-- `∩[A333242(n+1), A371165(n+1)]` -/
def P1518027088731061922.Spec : Prop :=
  ∀ n, (P1518027088731061922.a n : ℤ) = A333243 (n + 1)

end A333243

/-! ## A333243.P11167261288743168339

`∩[A333242(n+1), A353395(n+1)]`
-/

namespace A333243.P11167261288743168339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333242 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353395 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333243.P11167261288743168339

namespace A333243

/-- `∩[A333242(n+1), A353395(n+1)]` -/
def P11167261288743168339.Spec : Prop :=
  ∀ n, (P11167261288743168339.a n : ℤ) = A333243 (n + 1)

end A333243

/-! ## A333243.P3895839029068328607

`A182986(∩[A121543(n+1), A182986(n+1)]+1)`
-/

namespace A333243.P3895839029068328607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121543 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1)

end

end A333243.P3895839029068328607

namespace A333243

/-- `A182986(∩[A121543(n+1), A182986(n+1)]+1)` -/
def P3895839029068328607.Spec : Prop :=
  ∀ n, P3895839029068328607.a n = A333243 (n + 1)

end A333243

/-! ## A333243.P4175798953136360643

`A065091(∩[A065091(n+1), A121543(n+1)]-1)`
-/

namespace A333243.P4175798953136360643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121543 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n - 1)

end

end A333243.P4175798953136360643

namespace A333243

/-- `A065091(∩[A065091(n+1), A121543(n+1)]-1)` -/
def P4175798953136360643.Spec : Prop :=
  ∀ n, P4175798953136360643.a n = A333243 (n + 1)

end A333243

/-! ## A333243.P8294614617478232939

`∩[A333242(n+1), A359486(n+1)]`
-/

namespace A333243.P8294614617478232939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333242 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359486 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333243.P8294614617478232939

namespace A333243

/-- `∩[A333242(n+1), A359486(n+1)]` -/
def P8294614617478232939.Spec : Prop :=
  ∀ n, (P8294614617478232939.a n : ℤ) = A333243 (n + 1)

end A333243

/-! ## A333243.P4467813929995633476

`filter[A006450(n+1), A373338(#)]`
-/

namespace A333243.P4467813929995633476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373338 (f1 j).toNat = 1) n)

end

end A333243.P4467813929995633476

namespace A333243

/-- `filter[A006450(n+1), A373338(#)]` -/
def P4467813929995633476.Spec : Prop :=
  ∀ n, P4467813929995633476.a n = A333243 (n + 1)

end A333243

/-! ## A333243.P12379595454530258098

`filter[A038580(n+1), A373338(#)]`
-/

namespace A333243.P12379595454530258098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038580 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373338 (f1 j).toNat = 1) n)

end

end A333243.P12379595454530258098

namespace A333243

/-- `filter[A038580(n+1), A373338(#)]` -/
def P12379595454530258098.Spec : Prop :=
  ∀ n, P12379595454530258098.a n = A333243 (n + 1)

end A333243

/-!
# A333244: Prime numbers with prime indices in A333243.

The programs for A333244, the canonical program `A333244.P8270922417689406728` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A333244 has offset 1).

The definition of A333244 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A333243, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A333244.P8270922417689406728

`A000040(A333243(n+1))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A333244

/-- `A000040(A333243(n+1))` -/
def P8270922417689406728.Spec : Prop :=
  ∀ n, P8270922417689406728.a n = A333244 (n + 1)

theorem P8270922417689406728.correct : P8270922417689406728.Spec := by
  intro n
  simp only [A333244, Nat.add_sub_cancel]

end A333244

/-! ## A333244.P8233365564291189630

`A049090(A121543(n+1))`
-/

namespace A333244.P8233365564291189630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049090 (A121543 (n + 1)).toNat

end

end A333244.P8233365564291189630

namespace A333244

/-- `A049090(A121543(n+1))` -/
def P8233365564291189630.Spec : Prop :=
  ∀ n, P8233365564291189630.a n = A333244 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8233365564291189630.correct : P8233365564291189630.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A333244] [A333244.P8233365564291189630.a, A333244.P8270922417689406728.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A049090, A049090.P1203215937391654981.a, A121543, A121543.P10944832784654695596.f1, A121543.P10944832784654695596.f2, A121543.P10944832784654695596.a, A333243, A333243.P1594209930039266344.a, A006450, A006450.P16445646407241112379.a, A049084, A049084.P10934933317972537770.a, A262275, A262275.P16352779062524655968.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a]

end A333244

/-! ## A333244.P3697874789655133749

`A038580(A333242(n+1))`
-/

namespace A333244.P3697874789655133749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038580 (A333242 (n + 1)).toNat

end

end A333244.P3697874789655133749

namespace A333244

/-- `A038580(A333242(n+1))` -/
def P3697874789655133749.Spec : Prop :=
  ∀ n, P3697874789655133749.a n = A333244 (n + 1)

end A333244

/-! ## A333244.P12107996979038577092

`A006450(A262275(1+n))`
-/

namespace A333244.P12107996979038577092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (A262275 (1 + n)).toNat

end

end A333244.P12107996979038577092

namespace A333244

/-- `A006450(A262275(1+n))` -/
def P12107996979038577092.Spec : Prop :=
  ∀ n, P12107996979038577092.a n = A333244 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12107996979038577092.correct : P12107996979038577092.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A333244] [A333244.P12107996979038577092.a, A333244.P8270922417689406728.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006450, A006450.P16445646407241112379.a, A262275, A262275.P16352779062524655968.a, A333243, A333243.P1594209930039266344.a, A121543, A121543.P10944832784654695596.f1, A121543.P10944832784654695596.f2, A121543.P10944832784654695596.a, A049084, A049084.P10934933317972537770.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a]

end A333244

/-! ## A333244.P2006939936528578280

`∏{p}[A006450(A121543(n+1)), A006450(#)]`
-/

namespace A333244.P2006939936528578280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (A121543 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A006450 p

end

end A333244.P2006939936528578280

namespace A333244

/-- `∏{p}[A006450(A121543(n+1)), A006450(#)]` -/
def P2006939936528578280.Spec : Prop :=
  ∀ n, P2006939936528578280.a n = A333244 (n + 1)

end A333244

/-! ## A333244.P11532440383066917072

`∩[A038580(n+1), A262275(n+1)]`
-/

namespace A333244.P11532440383066917072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038580 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262275 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333244.P11532440383066917072

namespace A333244

/-- `∩[A038580(n+1), A262275(n+1)]` -/
def P11532440383066917072.Spec : Prop :=
  ∀ n, (P11532440383066917072.a n : ℤ) = A333244 (n + 1)

end A333244

/-! ## A333244.P15872607006524277344

`∩[A049090(n+1), A262275(n+1)]`
-/

namespace A333244.P15872607006524277344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049090 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262275 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333244.P15872607006524277344

namespace A333244

/-- `∩[A049090(n+1), A262275(n+1)]` -/
def P15872607006524277344.Spec : Prop :=
  ∀ n, (P15872607006524277344.a n : ℤ) = A333244 (n + 1)

end A333244

/-!
# A333246: Number of self-avoiding closed paths on an n X n grid which pass through NW corner.

The programs for A333246, there is no canonical definition to state claims against.
-/

/-! ## A333246.P15747218964034366943

`A333439(n+2)-1`
-/

namespace A333246.P15747218964034366943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333439 (n + 2) - 1

end

end A333246.P15747218964034366943

/-! ## A333246.P15483818504651062015

`floor(sinh(log(A333438(n+2))))`
-/

namespace A333246.P15483818504651062015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sinh (Real.log (A333438 (n + 2) : ℝ))⌋

end

end A333246.P15483818504651062015

/-! ## A333246.P15155121629857609536

`A333438(n+2)/A020639(2*(n+1))-1`
-/

namespace A333246.P15155121629857609536
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A333438 (n + 2) : ℚ) / (A020639 (2 * (n + 1)) : ℚ) - 1

end

end A333246.P15155121629857609536

/-! ## A333246.P3461935059410452666

`A364957(A007641(n+1))+A333439(n+2)`
-/

namespace A333246.P3461935059410452666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364957 (A007641 (n + 1)).toNat + A333439 (n + 2)

end

end A333246.P3461935059410452666

/-!
# A333248: Triangle read by rows: Row n is the periodic part of the inverse of the n-th cyclotomic polynomial.

The programs for A333248, there is no canonical definition to state claims against.
-/

/-! ## A333248.P987735673519277487

`A054525((A000038(n)+n)^A120263(n+1))`
-/

namespace A333248.P987735673519277487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054525 (SequenceMachineLib.roundAway ((A000038 n + (n : ℤ) : ℚ) ^ (A120263 (n + 1) : ℤ))).toNat

end

end A333248.P987735673519277487

/-! ## A333248.P3810654322103692793

`(A004061(n+1)*A174295(abs(A024000(n))))%2`
-/

namespace A333248.P3810654322103692793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004061 (n + 1) * A174295 |A024000 n|.toNat) 2

end

end A333248.P3810654322103692793

/-! ## A333248.P6877317524043580821

`Δ[A131963(∑[A219326(n+1)])]`
-/

namespace A333248.P6877317524043580821
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219326 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131963 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A333248.P6877317524043580821

/-! ## A333248.P1072243226631995242

`A015624(A361527(n)%A028273(n))`
-/

namespace A333248.P1072243226631995242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015624 (Int.tmod (A361527 n) (A028273 n)).toNat

end

end A333248.P1072243226631995242

/-! ## A333248.P14226608331145611139

`A015624(A361527(n))`
-/

namespace A333248.P14226608331145611139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015624 (A361527 n).toNat

end

end A333248.P14226608331145611139

/-!
# A333249: Number of one-sided Tangles of size n.

The programs for A333249, there is no canonical definition to state claims against.
-/

/-! ## A333249.P5372365904724545487

`A220658(A035298(∑[n]))`
-/

namespace A333249.P5372365904724545487
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220658 (A035298 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A333249.P5372365904724545487

/-! ## A333249.P16364617689828128585

`A226190(2*A049137(n+1))`
-/

namespace A333249.P16364617689828128585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226190 (2 * A049137 (n + 1)).toNat

end

end A333249.P16364617689828128585

/-! ## A333249.P7439974215996114364

`A199247(n)+A025659(A255906(n))`
-/

namespace A333249.P7439974215996114364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199247 n + A025659 (A255906 n).toNat

end

end A333249.P7439974215996114364

/-!
# A333250: a(n) = concatenate(n-1, a(n-1)) mod n, with initial condition a(0) = 0.

The programs for A333250, there is no canonical definition to state claims against.
-/

/-! ## A333250.P2893707136113209235

`A336917(A336940(n)²*A336927(n+1))`
-/

namespace A333250.P2893707136113209235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336917 (A336940 n ^ 2 * A336927 (n + 1)).toNat

end

end A333250.P2893707136113209235

/-!
# A333251: Tropical version of Somos-5 sequence A006721.

The programs for A333251, the canonical program `A333251.P6639932197280921516` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A333251 has offset 0).

The definition of A333251 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A333251.P6639932197280921516

`ogf((-1+x+x^2-x^3+x^5)/(1-x-x^2+x^3-x^7+x^8+x^9-x^10))`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A333251

/-- `ogf((-1+x+x^2-x^3+x^5)/(1-x-x^2+x^3-x^7+x^8+x^9-x^10))` -/
def P6639932197280921516.Spec : Prop :=
  ∀ n, P6639932197280921516.a n = A333251 n

theorem P6639932197280921516.correct : P6639932197280921516.Spec := by
  intro n
  simp only [A333251]

end A333251

/-! ## A333251.P10374298270753584320

`max(a(n-1)+a(n-4), a(n-2)+a(n-3))-a(n-5)` with `a(0)=-1, a(1)=0, a(2)=0, a(3)=0, a(4)=0`
-/

namespace A333251.P10374298270753584320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1, 0, 0, 0, 0] fun n a =>
  max (a (n - 1) + a (n - 4)) (a (n - 2) + a (n - 3)) - a (n - 5)

end

end A333251.P10374298270753584320

namespace A333251

/-- `max(a(n-1)+a(n-4), a(n-2)+a(n-3))-a(n-5)` -/
def P10374298270753584320.Spec : Prop :=
  ∀ n, P10374298270753584320.a n = A333251 n

/-- Found by the tactic `generating_function`. -/
theorem P10374298270753584320.correct : P10374298270753584320.Spec := by
  sequence_tactic Tactics.generating_function [A333251] [A333251.P10374298270753584320.a, A333251.P6639932197280921516.a] [] {numerator := [-1, 1, 1, -1, 0, 1], denominator := [1, -1, -1, 1, 0, 0, 0, -1, 1, 1, -1], expansion := "canonical", seeds := 5, shifts := [1, 2, 3, 4, 5], features := []}

end A333251

/-! ## A333251.P2005521403059794652

`A011867(2*(2+n))-∑[A008619(n)]`
-/

namespace A333251.P2005521403059794652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011867 (2 * (2 + n)) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A333251.P2005521403059794652

namespace A333251

/-- `A011867(2*(2+n))-∑[A008619(n)]` -/
def P2005521403059794652.Spec : Prop :=
  ∀ n, P2005521403059794652.a n = A333251 n

end A333251

/-! ## A333251.P3265468392724190057

`A174738(2*(n+3))-∑[A008619(n)]`
-/

namespace A333251.P3265468392724190057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174738 (2 * (n + 3)) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A333251.P3265468392724190057

namespace A333251

/-- `A174738(2*(n+3))-∑[A008619(n)]` -/
def P3265468392724190057.Spec : Prop :=
  ∀ n, P3265468392724190057.a n = A333251 n

end A333251

/-! ## A333251.P2026090434552722589

`A174738(A005843(n+3))-∑[A065033(n+1)]`
-/

namespace A333251.P2026090434552722589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174738 (A005843 (n + 3)).toNat - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A333251.P2026090434552722589

namespace A333251

/-- `A174738(A005843(n+3))-∑[A065033(n+1)]` -/
def P2026090434552722589.Spec : Prop :=
  ∀ n, P2026090434552722589.a n = A333251 n

end A333251

/-! ## A333251.P8699487013525528147

`A057356(A036406(n))-A082784(n)`
-/

namespace A333251.P8699487013525528147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057356 (A036406 n).toNat - A082784 n

end

end A333251.P8699487013525528147

namespace A333251

/-- `A057356(A036406(n))-A082784(n)` -/
def P8699487013525528147.Spec : Prop :=
  ∀ n, P8699487013525528147.a n = A333251 n

end A333251

/-! ## A333251.P5961241647082846443

`A002265(A321324(n))-A082784(n)`
-/

namespace A333251.P5961241647082846443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A321324 n).toNat - A082784 n

end

end A333251.P5961241647082846443

namespace A333251

/-- `A002265(A321324(n))-A082784(n)` -/
def P5961241647082846443.Spec : Prop :=
  ∀ n, P5961241647082846443.a n = A333251 n

end A333251

/-! ## A333251.P15713637803498738992

`∑[A110654(n)]-A008619(A033439(n)+n)`
-/

namespace A333251.P15713637803498738992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A008619 (A033439 n + (n : ℤ)).toNat

end

end A333251.P15713637803498738992

namespace A333251

/-- `∑[A110654(n)]-A008619(A033439(n)+n)` -/
def P15713637803498738992.Spec : Prop :=
  ∀ n, P15713637803498738992.a n = A333251 n

end A333251

/-! ## A333251.P13931689684349699189

`A002620(n+3)-A057357(A000124(n+3))`
-/

namespace A333251.P13931689684349699189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (n + 3) - A057357 (A000124 (n + 3)).toNat

end

end A333251.P13931689684349699189

namespace A333251

/-- `A002620(n+3)-A057357(A000124(n+3))` -/
def P13931689684349699189.Spec : Prop :=
  ∀ n, P13931689684349699189.a n = A333251 n

end A333251

/-! ## A333251.P7541116105984304260

`A331952(n)-A057359(n²)`
-/

namespace A333251.P7541116105984304260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331952 n - A057359 (n ^ 2)

end

end A333251.P7541116105984304260

namespace A333251

/-- `A331952(n)-A057359(n²)` -/
def P7541116105984304260.Spec : Prop :=
  ∀ n, P7541116105984304260.a n = A333251 n

end A333251

/-! ## A333251.P2457815902976274470

`A057356(A117950(n))-A033638(n)`
-/

namespace A333251.P2457815902976274470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057356 (A117950 n).toNat - A033638 n

end

end A333251.P2457815902976274470

namespace A333251

/-- `A057356(A117950(n))-A033638(n)` -/
def P2457815902976274470.Spec : Prop :=
  ∀ n, P2457815902976274470.a n = A333251 n

end A333251

/-! ## A333251.P9679936934739151324

`A057356(A117950(n))-∑[A123108(n)]`
-/

namespace A333251.P9679936934739151324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057356 (A117950 n).toNat - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A333251.P9679936934739151324

namespace A333251

/-- `A057356(A117950(n))-∑[A123108(n)]` -/
def P9679936934739151324.Spec : Prop :=
  ∀ n, P9679936934739151324.a n = A333251 n

end A333251

/-!
# A333252: Lengths of maximal strictly decreasing subsequences in the sequence of prime gaps (A001223).

The programs for A333252, there is no canonical definition to state claims against.
-/

/-! ## A333252.P1460301165210517910

`Δ[comp[A258026(1+n)]]`
-/

namespace A333252.P1460301165210517910
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258026 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333252.P1460301165210517910

/-! ## A333252.P14316548533183264647

`runs[fp[A333230(n+1)]]`
-/

namespace A333252.P14316548533183264647
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333230 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A333252.P14316548533183264647

/-! ## A333252.P12431406404152040975

`runs[A092243(1+n)+n]`
-/

namespace A333252.P12431406404152040975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092243 (1 + n) + (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A333252.P12431406404152040975

/-! ## A333252.P9577930707917607978

`Δ[comp[∑[A333215(1+n)]]]`
-/

namespace A333252.P9577930707917607978
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333215 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333252.P9577930707917607978

/-! ## A333252.P9723914941358095340

`Δ[lt[A048852(n), A048852(n+1)]]`
-/

namespace A333252.P9723914941358095340
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048852 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048852 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333252.P9723914941358095340

/-! ## A333252.P6009030740697141317

`A333230(n+1)-comp[A258026(n+1)]`
-/

namespace A333252.P6009030740697141317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258026 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333230 (n + 1) - (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ)

end

end A333252.P6009030740697141317

/-! ## A333252.P16155337275937017859

`Δ[lt[A118534(n+1), A008578(n+1)+1]]`
-/

namespace A333252.P16155337275937017859
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118534 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1) + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333252.P16155337275937017859

/-! ## A333252.P5100136338230451145

`Δ[lt[A054541(n+1), A001223(n+1)+2]]`
-/

namespace A333252.P5100136338230451145
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1) + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333252.P5100136338230451145

/-! ## A333252.P1657902110056799236

`Δ[lt[A054541(n+1), A054541(n+2)+2]]`
-/

namespace A333252.P1657902110056799236
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 2) + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333252.P1657902110056799236

/-! ## A333252.P15138204953056348754

`lt[A073274(n+1), 2]+1-comp[A258026(n+1)]`
-/

namespace A333252.P15138204953056348754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073274 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258026 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1 : ℤ) - (SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n : ℤ)

end

end A333252.P15138204953056348754

/-!
# A333253: Lengths of maximal strictly increasing subsequences in the sequence of prime gaps (A001223).

The programs for A333253, there is no canonical definition to state claims against.
-/

/-! ## A333253.P6675603424096636762

`Δ[comp[A258025(1+n)]]`
-/

namespace A333253.P6675603424096636762
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258025 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333253.P6675603424096636762

/-! ## A333253.P997204838329150893

`runs[fp[A333231(n+1)]]`
-/

namespace A333253.P997204838329150893
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333231 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A333253.P997204838329150893

/-! ## A333253.P6437787449202451837

`runs[n-A092243(1+n)]`
-/

namespace A333253.P6437787449202451837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A092243 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A333253.P6437787449202451837

/-! ## A333253.P15905810206620891282

`Δ[comp[A233671(n+1)-1]]`
-/

namespace A333253.P15905810206620891282
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233671 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333253.P15905810206620891282

/-! ## A333253.P2036232971812372404

`Δ[lt[Δ[A050216(n)], n+1]]`
-/

namespace A333253.P2036232971812372404
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050216 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f4 j : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333253.P2036232971812372404

/-! ## A333253.P12733825025191120902

`abs(Δ[A046868(abs(1-n)+1)])`
-/

namespace A333253.P12733825025191120902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046868 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A333253.P12733825025191120902

/-! ## A333253.P1431628830684600271

`Δ[∪[(n+1)²², A046868(n+1)]]`
-/

namespace A333253.P1431628830684600271
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2) ^ 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046868 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333253.P1431628830684600271

/-! ## A333253.P12073722418920618636

`Δ[eq[n, A000720(A062234(n+1))]]`
-/

namespace A333253.P12073722418920618636
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A062234 (n + 1)).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333253.P12073722418920618636

/-! ## A333253.P6567002854608553332

`Δ[eq[A001223(n+1), A051702(n+1)]]`
-/

namespace A333253.P6567002854608553332
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051702 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333253.P6567002854608553332

/-! ## A333253.P1367579922626686025

`Δ[eq[A046929(n+1), A046933(n+1)]]`
-/

namespace A333253.P1367579922626686025
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046929 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046933 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333253.P1367579922626686025

/-!
# A333254: Lengths of maximal runs in the sequence of prime gaps (A001223).

The programs for A333254, the canonical program `A333254.P514510191837665396` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A333254 has offset 1).

The definition of A333254 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A333254.P514510191837665396

`runs[A001223(1+n)]`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A333254

/-- `runs[A001223(1+n)]` -/
def P514510191837665396.Spec : Prop :=
  ∀ n, (P514510191837665396.a n : ℤ) = A333254 (n + 1)

theorem P514510191837665396.correct : P514510191837665396.Spec := by
  intro n
  simp only [A333254, Nat.add_sub_cancel]

end A333254

/-! ## A333254.P16117287636429988547

`runs[A092243(n+1)]`
-/

namespace A333254.P16117287636429988547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092243 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A333254.P16117287636429988547

namespace A333254

/-- `runs[A092243(n+1)]` -/
def P16117287636429988547.Spec : Prop :=
  ∀ n, (P16117287636429988547.a n : ℤ) = A333254 (n + 1)

end A333254

/-! ## A333254.P14203514733133933447

`Δ[comp[A064113(n+1)]]`
-/

namespace A333254.P14203514733133933447
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064113 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A333254.P14203514733133933447

namespace A333254

/-- `Δ[comp[A064113(n+1)]]` -/
def P14203514733133933447.Spec : Prop :=
  ∀ n, P14203514733133933447.a n = A333254 (n + 1)

end A333254

/-! ## A333254.P17984724545773357473

`runs[A140299(n)]`
-/

namespace A333254.P17984724545773357473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140299 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A333254.P17984724545773357473

namespace A333254

/-- `runs[A140299(n)]` -/
def P17984724545773357473.Spec : Prop :=
  ∀ n, (P17984724545773357473.a n : ℤ) = A333254 (n + 1)

end A333254

/-! ## A333254.P13891228905616785875

`runs[A046933(n+1)]`
-/

namespace A333254.P13891228905616785875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046933 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A333254.P13891228905616785875

namespace A333254

/-- `runs[A046933(n+1)]` -/
def P13891228905616785875.Spec : Prop :=
  ∀ n, (P13891228905616785875.a n : ℤ) = A333254 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P13891228905616785875.correct : P13891228905616785875.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A333254] [A333254.P13891228905616785875.f1, A333254.P13891228905616785875.a, A333254.P514510191837665396.f1, A333254.P514510191837665396.a] [A001223, A001223.P5034056745985311719.a, A046933, A046933.P9479947770746769512.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A333254

/-! ## A333254.P11275740047090251769

`runs[A062357(n+1)]`
-/

namespace A333254.P11275740047090251769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062357 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A333254.P11275740047090251769

namespace A333254

/-- `runs[A062357(n+1)]` -/
def P11275740047090251769.Spec : Prop :=
  ∀ n, (P11275740047090251769.a n : ℤ) = A333254 (n + 1)

end A333254

/-! ## A333254.P16010762943092354407

`runs[A074927(n+1)]`
-/

namespace A333254.P16010762943092354407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074927 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A333254.P16010762943092354407

namespace A333254

/-- `runs[A074927(n+1)]` -/
def P16010762943092354407.Spec : Prop :=
  ∀ n, (P16010762943092354407.a n : ℤ) = A333254 (n + 1)

end A333254

/-! ## A333254.P7454669326367162183

`runs[A076821(n+1)]`
-/

namespace A333254.P7454669326367162183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076821 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A333254.P7454669326367162183

namespace A333254

/-- `runs[A076821(n+1)]` -/
def P7454669326367162183.Spec : Prop :=
  ∀ n, (P7454669326367162183.a n : ℤ) = A333254 (n + 1)

end A333254

/-! ## A333254.P7749496564418732679

`runs[A082910(n+1)]`
-/

namespace A333254.P7749496564418732679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082910 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A333254.P7749496564418732679

namespace A333254

/-- `runs[A082910(n+1)]` -/
def P7749496564418732679.Spec : Prop :=
  ∀ n, (P7749496564418732679.a n : ℤ) = A333254 (n + 1)

end A333254

/-! ## A333254.P15646872937541734431

`runs[A100803(n+1)]`
-/

namespace A333254.P15646872937541734431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100803 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A333254.P15646872937541734431

namespace A333254

/-- `runs[A100803(n+1)]` -/
def P15646872937541734431.Spec : Prop :=
  ∀ n, (P15646872937541734431.a n : ℤ) = A333254 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P15646872937541734431.correct : P15646872937541734431.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A333254] [A333254.P15646872937541734431.f1, A333254.P15646872937541734431.a, A333254.P514510191837665396.f1, A333254.P514510191837665396.a] [A001223, A001223.P5034056745985311719.a, A100803, A100803.P18284078702291543981.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A333254

/-! ## A333254.P10798654449792480573

`runs[A137780(n+1)]`
-/

namespace A333254.P10798654449792480573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137780 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A333254.P10798654449792480573

namespace A333254

/-- `runs[A137780(n+1)]` -/
def P10798654449792480573.Spec : Prop :=
  ∀ n, (P10798654449792480573.a n : ℤ) = A333254 (n + 1)

end A333254

/-! ## A333254.P15061693357553612672

`runs[A167770(n+1)]`
-/

namespace A333254.P15061693357553612672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167770 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A333254.P15061693357553612672

namespace A333254

/-- `runs[A167770(n+1)]` -/
def P15061693357553612672.Spec : Prop :=
  ∀ n, (P15061693357553612672.a n : ℤ) = A333254 (n + 1)

end A333254

/-! ## A333254.P8301826428740210113

`runs[A175038(n+1)]`
-/

namespace A333254.P8301826428740210113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175038 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A333254.P8301826428740210113

namespace A333254

/-- `runs[A175038(n+1)]` -/
def P8301826428740210113.Spec : Prop :=
  ∀ n, (P8301826428740210113.a n : ℤ) = A333254 (n + 1)

end A333254

/-! ## A333254.P15054184064369727228

`runs[A218075(n+1)]`
-/

namespace A333254.P15054184064369727228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218075 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A333254.P15054184064369727228

namespace A333254

/-- `runs[A218075(n+1)]` -/
def P15054184064369727228.Spec : Prop :=
  ∀ n, (P15054184064369727228.a n : ℤ) = A333254 (n + 1)

end A333254

/-! ## A333254.P12204624993995315171

`runs[n-A037203(n)]`
-/

namespace A333254.P12204624993995315171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A037203 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A333254.P12204624993995315171

namespace A333254

/-- `runs[n-A037203(n)]` -/
def P12204624993995315171.Spec : Prop :=
  ∀ n, (P12204624993995315171.a n : ℤ) = A333254 (n + 1)

end A333254

/-! ## A333254.P7891333058634088326

`runs[Δ[A001748(n+1)]]`
-/

namespace A333254.P7891333058634088326
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001748 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A333254.P7891333058634088326

namespace A333254

/-- `runs[Δ[A001748(n+1)]]` -/
def P7891333058634088326.Spec : Prop :=
  ∀ n, (P7891333058634088326.a n : ℤ) = A333254 (n + 1)

end A333254

/-! ## A333254.P2224201032275831237

`runs[Δ[A001749(n+1)]]`
-/

namespace A333254.P2224201032275831237
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001749 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A333254.P2224201032275831237

namespace A333254

/-- `runs[Δ[A001749(n+1)]]` -/
def P2224201032275831237.Spec : Prop :=
  ∀ n, (P2224201032275831237.a n : ℤ) = A333254 (n + 1)

end A333254

/-! ## A333254.P9843423076427333224

`runs[Δ[A055670(n+1)]]`
-/

namespace A333254.P9843423076427333224
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055670 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A333254.P9843423076427333224

namespace A333254

/-- `runs[Δ[A055670(n+1)]]` -/
def P9843423076427333224.Spec : Prop :=
  ∀ n, (P9843423076427333224.a n : ℤ) = A333254 (n + 1)

end A333254

/-! ## A333254.P17423561794101745718

`runs[A075526(n+1)]`
-/

namespace A333254.P17423561794101745718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075526 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A333254.P17423561794101745718

namespace A333254

/-- `runs[A075526(n+1)]` -/
def P17423561794101745718.Spec : Prop :=
  ∀ n, (P17423561794101745718.a n : ℤ) = A333254 (n + 1)

end A333254

/-! ## A333254.P18126513022182100527

`runs[A054541(n+2)]`
-/

namespace A333254.P18126513022182100527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A333254.P18126513022182100527

namespace A333254

/-- `runs[A054541(n+2)]` -/
def P18126513022182100527.Spec : Prop :=
  ∀ n, (P18126513022182100527.a n : ℤ) = A333254 (n + 1)

end A333254

/-!
# A333255: Numbers k such that the k-th composition in standard order is strictly increasing.

The programs for A333255, there is no canonical definition to state claims against.
-/

/-! ## A333255.P7654404575068270849

`∩[A233564(n+1), A374685(n+1)]`
-/

namespace A333255.P7654404575068270849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233564 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374685 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333255.P7654404575068270849

/-! ## A333255.P13015195238613423683

`∩[A374685(n+1), A374698(n+1)]`
-/

namespace A333255.P13015195238613423683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374685 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374698 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333255.P13015195238613423683

/-! ## A333255.P7756066572797684920

`∩[A233564(n+1), A374633(n+1)]`
-/

namespace A333255.P7756066572797684920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233564 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374633 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333255.P7756066572797684920

/-! ## A333255.P6251644610901468414

`eq[log2(A001316(n)), A124765(n)]`
-/

namespace A333255.P6251644610901468414
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A001316 n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124765 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℝ)) n

end

end A333255.P6251644610901468414

/-! ## A333255.P9925475632734310817

`eq[A001222(A268444(n)), A124765(n)]`
-/

namespace A333255.P9925475632734310817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A268444 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124765 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333255.P9925475632734310817

/-! ## A333255.P17675310448651202642

`record[A375124(n)]`
-/

namespace A333255.P17675310448651202642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375124 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A333255.P17675310448651202642

/-! ## A333255.P12438474855419509733

`eq[0, A124763(n)]`
-/

namespace A333255.P12438474855419509733
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124763 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A333255.P12438474855419509733

/-! ## A333255.P14248489989447190676

`eq[A000120(n), A124765(n)]`
-/

namespace A333255.P14248489989447190676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124765 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333255.P14248489989447190676

/-! ## A333255.P3129600181531486744

`eq[A019425(n), A124768(n)]`
-/

namespace A333255.P3129600181531486744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019425 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124768 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333255.P3129600181531486744

/-! ## A333255.P7747573917446960592

`eq[A057427(n), A124768(n)]`
-/

namespace A333255.P7747573917446960592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124768 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333255.P7747573917446960592

/-!
# A333256: Numbers k such that the k-th composition in standard order is strictly decreasing.

The programs for A333256, there is no canonical definition to state claims against.
-/

/-! ## A333256.P14438419352091873867

`∩[A233564(1+n), A114994(n)]`
-/

namespace A333256.P14438419352091873867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233564 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114994 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333256.P14438419352091873867

/-! ## A333256.P18277537041909433450

`∩[A233564(n+1), A374759(n+1)]`
-/

namespace A333256.P18277537041909433450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233564 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374759 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333256.P18277537041909433450

/-! ## A333256.P2100936704816946069

`∩[A374698(n+1), A114994(n)]`
-/

namespace A333256.P2100936704816946069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374698 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114994 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333256.P2100936704816946069

/-! ## A333256.P15280318258169962881

`∩[A233564(n+1), A374744(n+1)]`
-/

namespace A333256.P15280318258169962881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233564 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374744 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333256.P15280318258169962881

/-! ## A333256.P1467636645378697260

`∩[A392708(n+1), A114994(n)]`
-/

namespace A333256.P1467636645378697260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392708 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114994 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333256.P1467636645378697260

/-! ## A333256.P2823792948011781983

`∩[A333489(n+1), A114994(n)]`
-/

namespace A333256.P2823792948011781983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333489 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114994 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333256.P2823792948011781983

/-! ## A333256.P8970638479406278479

`∩[A374759(n+1), A374767(n+1)]`
-/

namespace A333256.P8970638479406278479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374759 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374767 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333256.P8970638479406278479

/-! ## A333256.P15569953075223461566

`record[A375123(n)]`
-/

namespace A333256.P15569953075223461566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375123 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A333256.P15569953075223461566

/-! ## A333256.P13062474119755170725

`eq[0, A124764(n)]`
-/

namespace A333256.P13062474119755170725
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124764 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A333256.P13062474119755170725

/-! ## A333256.P1010693518784746682

`A395303(A395306(n))`
-/

namespace A333256.P1010693518784746682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395303 (A395306 n).toNat

end

end A333256.P1010693518784746682

/-! ## A333256.P2989131668862619099

`eq[A000120(n), A124766(n)]`
-/

namespace A333256.P2989131668862619099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124766 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333256.P2989131668862619099

/-! ## A333256.P3369673802859339138

`eq[A007302(n), A124766(n)]`
-/

namespace A333256.P3369673802859339138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007302 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124766 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333256.P3369673802859339138

/-! ## A333256.P4626035793028806358

`eq[A057427(n), A124769(n)]`
-/

namespace A333256.P4626035793028806358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124769 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333256.P4626035793028806358

/-! ## A333256.P13279609274916396942

`eq[A112347(n), A124769(n)]`
-/

namespace A333256.P13279609274916396942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112347 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124769 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333256.P13279609274916396942

/-! ## A333256.P2325610033534808471

`eq[A065120(n), A374758(n)]`
-/

namespace A333256.P2325610033534808471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065120 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333256.P2325610033534808471

/-! ## A333256.P14582538015135168330

`eq[A124766(n), A324466(n)]`
-/

namespace A333256.P14582538015135168330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124766 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324466 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333256.P14582538015135168330

/-! ## A333256.P16090493013453050705

`eq[A124766(n), A335474(n)]`
-/

namespace A333256.P16090493013453050705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124766 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335474 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333256.P16090493013453050705

/-! ## A333256.P5398839710867477804

`eq[A140201(n), A375123(n)]`
-/

namespace A333256.P5398839710867477804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140201 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375123 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333256.P5398839710867477804

/-!
# A333257: Number of distinct consecutive subsequence-sums of the k-th composition in standard order.

The programs for A333257, there is no canonical definition to state claims against.
-/

/-! ## A333257.P16611708519382322061

`A333224(n)+1`
-/

namespace A333257.P16611708519382322061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333224 n + 1

end

end A333257.P16611708519382322061

/-! ## A333257.P12613571784042073435

`A005496(A333224(n))`
-/

namespace A333257.P12613571784042073435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005496 (A333224 n).toNat

end

end A333257.P12613571784042073435

/-! ## A333257.P8534943551076610006

`n-A023443(n-A333224(n))`
-/

namespace A333257.P8534943551076610006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A023443 ((n : ℤ) - A333224 n).toNat

end

end A333257.P8534943551076610006

/-! ## A333257.P9128224207032623257

`A000124(n)-(∑[n]-A333224(n))`
-/

namespace A333257.P9128224207032623257
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n - (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A333224 n)

end

end A333257.P9128224207032623257

/-! ## A333257.P8776353252678325184

`1-(A000007(n)-1)*A333224(n)`
-/

namespace A333257.P8776353252678325184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (A000007 n - 1) * A333224 n

end

end A333257.P8776353252678325184

/-! ## A333257.P9024417838903128763

`A333224(n)-(n-1)-A001489(n)`
-/

namespace A333257.P9024417838903128763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333224 n - ((n : ℤ) - 1) - A001489 n

end

end A333257.P9024417838903128763

/-! ## A333257.P13610159441192446900

`A062050(or(A001316(n), A333224(n)))`
-/

namespace A333257.P13610159441192446900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062050 (Int.lor (A001316 n) (A333224 n)).toNat

end

end A333257.P13610159441192446900

/-! ## A333257.P7148099159647777400

`A000120(A348363(1+2*n))`
-/

namespace A333257.P7148099159647777400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A348363 (1 + 2 * n)).toNat

end

end A333257.P7148099159647777400

/-!
# A333259: a(n) = Sum_{p in L(n)} 2^(pi(p) - 1) where L(n) is the set of all least primes in partitions of n into prime parts.

The programs for A333259, there is no canonical definition to state claims against.
-/

/-! ## A333259.P994287752770016021

`∑{p}[A333129(n), A048675(#)]`
-/

namespace A333259.P994287752770016021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333129 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A048675 p

end

end A333259.P994287752770016021

/-! ## A333259.P18143819683154096724

`∑{p}[A333129(n), A087207(#)]`
-/

namespace A333259.P18143819683154096724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333129 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A087207 p

end

end A333259.P18143819683154096724

/-! ## A333259.P3945672917212961593

`∑{p}[A333129(n), A156552(#)]`
-/

namespace A333259.P3945672917212961593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333129 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A156552 p

end

end A333259.P3945672917212961593

/-! ## A333259.P13605514552897206382

`∑{p}[A333129(n), A233249(#)]`
-/

namespace A333259.P13605514552897206382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333129 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A233249 p

end

end A333259.P13605514552897206382

/-! ## A333259.P1245652678813846727

`∑{d}[A333129(n), A048675(A014963(#))]`
-/

namespace A333259.P1245652678813846727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333129 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A048675 (A014963 d).toNat

end

end A333259.P1245652678813846727

/-!
# A333260: Number of terms in polynomial sequence s(n) = (x*s(n-1)*s(n-4) + y*s(n-2)*s(n-3))/s(n-5), with s(k) = 1 for k = 0..4.

The programs for A333260, there is no canonical definition to state claims against.
-/

/-! ## A333260.P8733188467544538796

`A029129(eq[1, A091885(n+1)])`
-/

namespace A333260.P8733188467544538796
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091885 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029129 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A333260.P8733188467544538796

/-! ## A333260.P16300258586892008511

`A111660(∑[A308823(n+1)])+1`
-/

namespace A333260.P16300258586892008511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308823 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111660 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + 1

end

end A333260.P16300258586892008511

/-! ## A333260.P8639836249002500815

`∑[∑[A037821(A316473(n+1)+1)]]+1`
-/

namespace A333260.P8639836249002500815
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037821 (A316473 (n + 1) + 1).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A333260.P8639836249002500815

/-!
# A333261: Numbers k such that A071324(k) = A071324(k+1).

The programs for A333261, there is no canonical definition to state claims against.
-/

/-! ## A333261.P3947307336860028481

`eq[A071324(n+1), A071324(n+2)]+1`
-/

namespace A333261.P3947307336860028481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071324 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071324 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A333261.P3947307336860028481

/-! ## A333261.P14434924308032126647

`eq[A071323(n+1), A071323(round(acot(n)+n))]`
-/

namespace A333261.P14434924308032126647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071323 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071323 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333261.P14434924308032126647

/-! ## A333261.P2401432268833804265

`eq[A071323(n+1), A071323(A233583(n+1))]`
-/

namespace A333261.P2401432268833804265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071323 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071323 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333261.P2401432268833804265

/-!
# A333262: Number of steps to reach 1 by iterating the alternating sum of divisors function A071324 starting from n.

The programs for A333262, there is no canonical definition to state claims against.
-/

/-! ## A333262.P960919952468584709

`a(A071324(n+1)-1)+1` with `a(0)=0`
-/

namespace A333262.P960919952468584709
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (A071324 (n + 1) - 1).toNat + 1

end

end A333262.P960919952468584709

/-! ## A333262.P967884419648640342

`a(abs(A071323(1+n))-1)+1` with `a(0)=0`
-/

namespace A333262.P967884419648640342
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (|A071323 (1 + n)| - 1).toNat + 1

end

end A333262.P967884419648640342

/-! ## A333262.P5084363268689484382

`a(A345060(n+1)+A344441(n+1)-A061020(n+1)-1)+1` with `a(0)=0`
-/

namespace A333262.P5084363268689484382
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (A345060 (n + 1) + (A344441 (n + 1) - A061020 (n + 1)) - 1).toNat + 1

end

end A333262.P5084363268689484382

/-! ## A333262.P15854177981695538162

`n-A001951(A046660(A182522(n)))`
-/

namespace A333262.P15854177981695538162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A001951 (A046660 (A182522 n).toNat).toNat

end

end A333262.P15854177981695538162

/-! ## A333262.P3931866964763222406

`A075167(A068911(n))`
-/

namespace A333262.P3931866964763222406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075167 (A068911 n).toNat

end

end A333262.P3931866964763222406

/-!
# A333264: Least number k that reaches 1 after n iterations of A206369.

The programs for A333264, there is no canonical definition to state claims against.
-/

/-! ## A333264.P17082777057973045275

`fo[A330786(n+1)]+1`
-/

namespace A333264.P17082777057973045275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330786 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A333264.P17082777057973045275

/-! ## A333264.P2789241098870418511

`eq[A303837(n+1), A303841(A366263(n))]`
-/

namespace A333264.P2789241098870418511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303837 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303841 (A366263 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A333264.P2789241098870418511

/-! ## A333264.P6562278880555006751

`∑[A049809(A067453(3*n))+A026812(n)]`
-/

namespace A333264.P6562278880555006751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049809 (A067453 (3 * n)).toNat + A026812 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A333264.P6562278880555006751

/-! ## A333264.P11504362106723728237

`A004736(A173093(n+1)+n*A011972(n))`
-/

namespace A333264.P11504362106723728237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (A173093 (n + 1) + (n : ℤ) * A011972 n).toNat

end

end A333264.P11504362106723728237

/-!
# A333265: Least number k that reaches 1 after n iterations of A071324.

The programs for A333265, there is no canonical definition to state claims against.
-/

/-! ## A333265.P12926570709223515036

`fo[A333262(n+1)]+1`
-/

namespace A333265.P12926570709223515036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333262 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A333265.P12926570709223515036

/-! ## A333265.P8493596008956107764

`lt[A000010(A000010(n+1)), A002636(3*n)]`
-/

namespace A333265.P8493596008956107764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A000010 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002636 (3 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A333265.P8493596008956107764

/-! ## A333265.P8245494453227296157

`lt[∏{d}[n, #]/4+n-∑{digits}[n, #], n]`
-/

namespace A333265.P8245494453227296157
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ d ∈ Nat.divisors (f2 n), d : ℕ) : ℚ) / 4 + ((n : ℤ) - ((((SequenceMachineLib.digits10 (f3 n)).map fun (x : ℕ) => x).sum : ℕ) : ℤ) : ℚ)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f4 j : ℚ)) n

end

end A333265.P8245494453227296157

/-! ## A333265.P6875615897298940342

`record[A140271(∑[A124778(n)])]`
-/

namespace A333265.P6875615897298940342
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124778 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140271 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A333265.P6875615897298940342

/-! ## A333265.P12743050268813047163

`∩[A067126(n+1), ∑[A124778(n)]]`
-/

namespace A333265.P12743050268813047163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124778 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A333265.P12743050268813047163

/-!
# A333266: a(n) is the smallest number k such that for all m >= k there is at least one prime partition of m with prime(n) as least part.

The programs for A333266, there is no canonical definition to state claims against.
-/

/-! ## A333266.P2846304512601837276

`A180306(n+1)+A008864(n+1)`
-/

namespace A333266.P2846304512601837276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180306 (n + 1) + A008864 (n + 1)

end

end A333266.P2846304512601837276

/-! ## A333266.P4001899731221058585

`A180306(n+1)+A028815(n+1)`
-/

namespace A333266.P4001899731221058585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180306 (n + 1) + A028815 (n + 1)

end

end A333266.P4001899731221058585

/-! ## A333266.P7152092123726364596

`A000040(n+1)+A180306(n+1)+1`
-/

namespace A333266.P7152092123726364596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + (A180306 (n + 1) + 1)

end

end A333266.P7152092123726364596

/-! ## A333266.P17760918657366984850

`A180306(n+1)+A008578(n+2)+1`
-/

namespace A333266.P17760918657366984850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180306 (n + 1) + (A008578 (n + 2) + 1)

end

end A333266.P17760918657366984850

/-! ## A333266.P7056286028780695728

`record[A000010(n+1)]+A180306(n+1)+2`
-/

namespace A333266.P7056286028780695728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (A180306 (n + 1) + 2)

end

end A333266.P7056286028780695728

/-! ## A333266.P17978711859341287167

`A180306(n+1)+record[A006530(n+2)+1]`
-/

namespace A333266.P17978711859341287167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180306 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A333266.P17978711859341287167

/-! ## A333266.P1597009122441521527

`record[A020639(n+2)]+A180306(n+1)+1`
-/

namespace A333266.P1597009122441521527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (A180306 (n + 1) + 1)

end

end A333266.P1597009122441521527

/-! ## A333266.P10004272216159843545

`eq[1, A001222(n+1)]+A180306(n+1)+2`
-/

namespace A333266.P10004272216159843545
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) + (A180306 (n + 1) + 2)

end

end A333266.P10004272216159843545

/-! ## A333266.P10567763182167460554

`A180306(n+1)+A000203(Δ[A007504(n)])`
-/

namespace A333266.P10567763182167460554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180306 (n + 1) + A000203 (f1 (n + 1) - f1 n).toNat

end

end A333266.P10567763182167460554

/-! ## A333266.P18042260904491092762

`A180306(n+1)+A000203(record[A051698(n)])`
-/

namespace A333266.P18042260904491092762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051698 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180306 (n + 1) + A000203 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A333266.P18042260904491092762

/-!
# A333267: If n = Product (p_j^k_j) then a(n) = Product (a(pi(p_j)) * k_j), where pi = A000720.

The programs for A333267, there is no canonical definition to state claims against.
-/

/-! ## A333267.P7083105731532531850

`A155895(A206497(n+1))`
-/

namespace A333267.P7083105731532531850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155895 (A206497 (n + 1)).toNat

end

end A333267.P7083105731532531850

/-! ## A333267.P7016188865080169407

`∏{e}[(2*n+1)^4+n, #]`
-/

namespace A333267.P7016188865080169407
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) ^ 4 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p

end

end A333267.P7016188865080169407

/-! ## A333267.P10812477262895031621

`dr(∏{e}[(2*n+1)²²+n, #])`
-/

namespace A333267.P10812477262895031621
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1) ^ 2) ^ 2 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot ((∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ)

end

end A333267.P10812477262895031621

/-! ## A333267.P4084218255037558131

`A331181(A347379(n+1))`
-/

namespace A333267.P4084218255037558131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331181 (A347379 (n + 1)).toNat

end

end A333267.P4084218255037558131

/-! ## A333267.P17133558733607899975

`A338428(A243225(n+2))`
-/

namespace A333267.P17133558733607899975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338428 (A243225 (n + 2)).toNat

end

end A333267.P17133558733607899975

/-!
# A333270: Irregular triangle read by rows: coefficients of the s-inflated Eulerian polynomial Q^(s)_n(x) where s is the sequence (1,2,3,...n).

The programs for A333270, there is no canonical definition to state claims against.
-/

/-! ## A333270.P3635418200102099926

`A333272(n+2)-A101637(A130755(n))`
-/

namespace A333270.P3635418200102099926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333272 (n + 2) - A101637 (A130755 n).toNat

end

end A333270.P3635418200102099926

/-! ## A333270.P4335659582064274668

`A333272(A032951(n+2))`
-/

namespace A333270.P4335659582064274668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333272 (A032951 (n + 2)).toNat

end

end A333270.P4335659582064274668

/-!
# A333272: Irregular triangle read by rows: coefficients of the s-inflated Eulerian polynomial Q^(s)_n(x) where s is the Fibonacci sequence (1,1,2,3,5,8,...).

The programs for A333272, there is no canonical definition to state claims against.
-/

/-! ## A333272.P2577231036628772652

`A333270(n*a(a(n-1)))` with `a(0)=1, a(1)=1`
-/

namespace A333272.P2577231036628772652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A333270 ((n : ℤ) * a (a (n - 1)).toNat).toNat

end

end A333272.P2577231036628772652

/-!
# A333275: Irregular triangle read by rows: consider the graph defined in A306302 formed from a row of n adjacent congruent rectangles by drawing the diagonals of all visible rectangles; T(n,k) (n >= 1, 2 <= k <= 2n+2) is the number of non-boundary vertices in the graph at which k polygons meet.

The programs for A333275, there is no canonical definition to state claims against.
-/

/-! ## A333275.P17254923119308447166

`A322838(A007694(n+1)+char[A000712(n)])`
-/

namespace A333275.P17254923119308447166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000712 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322838 (A007694 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)).toNat

end

end A333275.P17254923119308447166

/-!
# A333276: a(n) = Sum_k k*A333274(n,k).

The programs for A333276, there is no canonical definition to state claims against.
-/

/-! ## A333276.P1866064069305913803

`2*(A290132(n+2)+n)`
-/

namespace A333276.P1866064069305913803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A290132 (n + 2) + (n : ℤ))

end

end A333276.P1866064069305913803

/-! ## A333276.P13969503149959839685

`2*(A331757(1+n)-(n+2))`
-/

namespace A333276.P13969503149959839685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A331757 (1 + n) - (n + 2 : ℤ))

end

end A333276.P13969503149959839685

/-! ## A333276.P13242621238067745335

`A333277(n+1)+A008574(∑[n+2])`
-/

namespace A333276.P13242621238067745335
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333277 (n + 1) + A008574 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A333276.P13242621238067745335

/-! ## A333276.P10927305927737390545

`A324043(n+1)+3*A306302(n+1)`
-/

namespace A333276.P10927305927737390545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324043 (n + 1) + 3 * A306302 (n + 1)

end

end A333276.P10927305927737390545

/-! ## A333276.P1442964207190093040

`4*A306302(n+1)-A324042(n+1)`
-/

namespace A333276.P1442964207190093040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A306302 (n + 1) - A324042 (n + 1)

end

end A333276.P1442964207190093040

/-! ## A333276.P12890572220119330117

`3*A324042(n+1)+4*A324043(n+1)`
-/

namespace A333276.P12890572220119330117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A324042 (n + 1) + 4 * A324043 (n + 1)

end

end A333276.P12890572220119330117

/-! ## A333276.P10797311941589368165

`A290132(n+2)+A290132(n+2)+A005843(n)`
-/

namespace A333276.P10797311941589368165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290132 (n + 2) + (A290132 (n + 2) + A005843 n)

end

end A333276.P10797311941589368165

/-!
# A333277: a(n) = Sum_k k*A333275(n,k).

The programs for A333277, there is no canonical definition to state claims against.
-/

/-! ## A333277.P6836713482633691657

`A333276(n+1)-∑[4*(n+2)]`
-/

namespace A333277.P6836713482633691657
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333276 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A333277.P6836713482633691657

/-! ## A333277.P14219069910805437527

`2*(A159065(n+2)+A115004(n+1))`
-/

namespace A333277.P14219069910805437527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A159065 (n + 2) + A115004 (n + 1))

end

end A333277.P14219069910805437527

/-! ## A333277.P11646685972350553146

`A088658(n+2)-2*A331761(n+1)`
-/

namespace A333277.P11646685972350553146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088658 (n + 2) - 2 * A331761 (n + 1)

end

end A333277.P11646685972350553146

/-! ## A333277.P18146882460272008783

`A331761(2*n+3)-2*A331761(n+1)`
-/

namespace A333277.P18146882460272008783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331761 (2 * n + 3) - 2 * A331761 (n + 1)

end

end A333277.P18146882460272008783

/-! ## A333277.P6887618752551777632

`A347751(n+1)-A347758(A347758(2*(n+2)))`
-/

namespace A333277.P6887618752551777632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347751 (n + 1) - A347758 (A347758 (2 * (n + 2))).toNat

end

end A333277.P6887618752551777632

/-!
# A333278: Triangle read by rows: T(n,m) (n >= m >= 1) = number of edges in the graph formed by drawing the line segments connecting any two of the (n+1) X (m+1) lattice points in an n X m grid of squares.

The programs for A333278, there is no canonical definition to state claims against.
-/

/-! ## A333278.P3338250244773532972

`A288180(n+1)+A288187(n+1)-1`
-/

namespace A333278.P3338250244773532972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288180 (n + 1) + (A288187 (n + 1) - 1)

end

end A333278.P3338250244773532972

/-! ## A333278.P16256712354507830059

`A288187(n+1)+A185048(A288180(n+1))`
-/

namespace A333278.P16256712354507830059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288187 (n + 1) + A185048 (A288180 (n + 1)).toNat

end

end A333278.P16256712354507830059

/-! ## A333278.P6779045227782999681

`A004442(A288187(n+1)+A288180(n+1))`
-/

namespace A333278.P6779045227782999681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A288187 (n + 1) + A288180 (n + 1)).toNat

end

end A333278.P6779045227782999681

/-! ## A333278.P2806845774492794899

`A023443(A288187(n+1)+A288180(n+1))`
-/

namespace A333278.P2806845774492794899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A288187 (n + 1) + A288180 (n + 1)).toNat

end

end A333278.P2806845774492794899

/-! ## A333278.P10353729228009246893

`A029578(A288187(n+1)+A288180(n+1))`
-/

namespace A333278.P10353729228009246893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029578 (A288187 (n + 1) + A288180 (n + 1)).toNat

end

end A333278.P10353729228009246893

/-!
# A333279: Column 2 of triangle in A288187.

The programs for A333279, there is no canonical definition to state claims against.
-/

/-! ## A333279.P15198271294524923221

`A333280(n+1)+1-A333281(n+1)`
-/

namespace A333279.P15198271294524923221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333280 (n + 1) + (1 - A333281 (n + 1))

end

end A333279.P15198271294524923221

/-! ## A333279.P6734997011049008811

`A288187(∑[n]+2)`
-/

namespace A333279.P6734997011049008811
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288187 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A333279.P6734997011049008811

/-! ## A333279.P17974841796995896970

`record[A010054(n)*A288187(n+2)]`
-/

namespace A333279.P17974841796995896970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A288187 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A333279.P17974841796995896970

/-! ## A333279.P13406498880477825916

`record[A288187(n+2)/A142460(n+1)]`
-/

namespace A333279.P13406498880477825916
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A288187 (n + 2) : ℚ) / (A142460 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A333279.P13406498880477825916

/-! ## A333279.P4955378159723479119

`A333280(n+1)+1-A288180(∑[n]+2)`
-/

namespace A333279.P4955378159723479119
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333280 (n + 1) + 1 - A288180 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A333279.P4955378159723479119

/-!
# A333280: Column 2 of triangle in A333278.

The programs for A333280, there is no canonical definition to state claims against.
-/

/-! ## A333280.P13195967889253743120

`A333279(n+1)+A333281(n+1)-1`
-/

namespace A333280.P13195967889253743120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333279 (n + 1) + (A333281 (n + 1) - 1)

end

end A333280.P13195967889253743120

/-! ## A333280.P6315510009383435349

`A333279(n+1)+record[A010054(n)*A288180(n+2)]-1`
-/

namespace A333280.P6315510009383435349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A288180 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333279 (n + 1) + (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - 1)

end

end A333280.P6315510009383435349

/-! ## A333280.P4502698909476559503

`A333279(n+1)+A185048(A333281(n+1))`
-/

namespace A333280.P4502698909476559503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333279 (n + 1) + A185048 (A333281 (n + 1)).toNat

end

end A333280.P4502698909476559503

/-! ## A333280.P7639019004038781765

`A333279(n+1)+A185048(A288180(∑[n]+2))`
-/

namespace A333280.P7639019004038781765
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333279 (n + 1) + A185048 (A288180 (∑ j ∈ Finset.range (n + 1), f1 j + 2)).toNat

end

end A333280.P7639019004038781765

/-! ## A333280.P12348048117429481314

`A288187(∑[n]+2)+A185048(A333281(n+1))`
-/

namespace A333280.P12348048117429481314
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288187 (∑ j ∈ Finset.range (n + 1), f1 j + 2) + A185048 (A333281 (n + 1)).toNat

end

end A333280.P12348048117429481314

/-!
# A333281: Column 2 of triangle in A288180.

The programs for A333281, there is no canonical definition to state claims against.
-/

/-! ## A333281.P2402437548692275384

`A333280(n+1)+1-A333279(n+1)`
-/

namespace A333281.P2402437548692275384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333280 (n + 1) + (1 - A333279 (n + 1))

end

end A333281.P2402437548692275384

/-! ## A333281.P5204109229729204990

`A288180(∑[n]+2)`
-/

namespace A333281.P5204109229729204990
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288180 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A333281.P5204109229729204990

/-! ## A333281.P14921314359860440963

`record[A010054(n)*A288180(n+2)]`
-/

namespace A333281.P14921314359860440963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A288180 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A333281.P14921314359860440963

/-! ## A333281.P6094583836320269386

`record[A288180(n+2)/A144447(n+1)]`
-/

namespace A333281.P6094583836320269386
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A288180 (n + 2) : ℚ) / (A144447 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A333281.P6094583836320269386

/-! ## A333281.P10950009619327300355

`A333280(n+1)+1-A288187(∑[n]+2)`
-/

namespace A333281.P10950009619327300355
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333280 (n + 1) + 1 - A288187 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A333281.P10950009619327300355

/-!
# A333282: Triangle read by rows: T(m,n) (m >= n >= 1) = number of regions formed by drawing the line segments connecting any two of the (m+1) X (n+1) lattice points in an m X n grid of squares and extending them to the boundary of the grid.

The programs for A333282, there is no canonical definition to state claims against.
-/

/-! ## A333282.P11424845314530916239

`A333283(n+1)+1-A333284(n+1)`
-/

namespace A333282.P11424845314530916239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333283 (n + 1) + (1 - A333284 (n + 1))

end

end A333282.P11424845314530916239

/-! ## A333282.P3460872009369928608

`A092486(A333283(n+1)-A333284(n+1))`
-/

namespace A333282.P3460872009369928608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092486 (A333283 (n + 1) - A333284 (n + 1)).toNat

end

end A333282.P3460872009369928608

/-! ## A333282.P15955215192456171573

`A014681(A333283(n+1)-A333284(n+1))`
-/

namespace A333282.P15955215192456171573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (A333283 (n + 1) - A333284 (n + 1)).toNat

end

end A333282.P15955215192456171573

/-! ## A333282.P17110206873457163230

`A015906(A333283(n+1)-A333284(n+1))`
-/

namespace A333282.P17110206873457163230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015906 (A333283 (n + 1) - A333284 (n + 1)).toNat

end

end A333282.P17110206873457163230

/-! ## A333282.P6448825563297768148

`A020725(A333283(n+1)-A333284(n+1))`
-/

namespace A333282.P6448825563297768148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A333283 (n + 1) - A333284 (n + 1)).toNat

end

end A333282.P6448825563297768148

/-!
# A333283: Triangle read by rows: T(m,n) (m >= n >= 1) = number of edges formed by drawing the line segments connecting any two of the (m+1) X (n+1) lattice points in an m X n grid of squares and extending them to the boundary of the grid.

The programs for A333283, there is no canonical definition to state claims against.
-/

/-! ## A333283.P3029507184370805067

`A333282(n+1)+A333284(n+1)-1`
-/

namespace A333283.P3029507184370805067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333282 (n + 1) + (A333284 (n + 1) - 1)

end

end A333283.P3029507184370805067

/-! ## A333283.P1814304920674845191

`A333282(n+1)+A185048(A333284(n+1))`
-/

namespace A333283.P1814304920674845191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333282 (n + 1) + A185048 (A333284 (n + 1)).toNat

end

end A333283.P1814304920674845191

/-! ## A333283.P7463523924217802163

`A333282(n+1)+A023443(A333284(n+1))`
-/

namespace A333283.P7463523924217802163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333282 (n + 1) + A023443 (A333284 (n + 1)).toNat

end

end A333283.P7463523924217802163

/-! ## A333283.P6285501536926309557

`A004442(A333284(n+1)+A333282(n+1))`
-/

namespace A333283.P6285501536926309557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A333284 (n + 1) + A333282 (n + 1)).toNat

end

end A333283.P6285501536926309557

/-! ## A333283.P16306524868624924166

`A029578(A333284(n+1)+A333282(n+1))`
-/

namespace A333283.P16306524868624924166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029578 (A333284 (n + 1) + A333282 (n + 1)).toNat

end

end A333283.P16306524868624924166

/-!
# A333284: Triangle read by rows: T(m,n) (m >= n >= 1) = number of vertices formed by drawing the line segments connecting any two of the (m+1) X (n+1) lattice points in an m X n grid of squares and extending them to the boundary of the grid.

The programs for A333284, there is no canonical definition to state claims against.
-/

/-! ## A333284.P10112804389042060727

`A333283(n+1)+1-A333282(n+1)`
-/

namespace A333284.P10112804389042060727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333283 (n + 1) + (1 - A333282 (n + 1))

end

end A333284.P10112804389042060727

/-! ## A333284.P4740300815939761689

`A141310(A333283(n+1)-A333282(n+1))`
-/

namespace A333284.P4740300815939761689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 (A333283 (n + 1) - A333282 (n + 1)).toNat

end

end A333284.P4740300815939761689

/-! ## A333284.P14016536821516739592

`A004442(A333283(n+1)-A333282(n+1))`
-/

namespace A333284.P14016536821516739592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A333283 (n + 1) - A333282 (n + 1)).toNat

end

end A333284.P14016536821516739592

/-! ## A333284.P16345903263530877924

`A020725(A333283(n+1)-A333282(n+1))`
-/

namespace A333284.P16345903263530877924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A333283 (n + 1) - A333282 (n + 1)).toNat

end

end A333284.P16345903263530877924

/-! ## A333284.P7851819961552527927

`A065475(A333283(n+1)-A333282(n+1))`
-/

namespace A333284.P7851819961552527927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (A333283 (n + 1) - A333282 (n + 1)).toNat

end

end A333284.P7851819961552527927

/-!
# A333285: The main diagonal of the triangular array A333284.

The programs for A333285, there is no canonical definition to state claims against.
-/

/-! ## A333285.P4325922824538302751

`A333284(∑[n+1])`
-/

namespace A333285.P4325922824538302751
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333284 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A333285.P4325922824538302751

/-! ## A333285.P9602002039996032153

`record[A333284(A133825(n))]`
-/

namespace A333285.P9602002039996032153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333284 (A133825 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A333285.P9602002039996032153

/-!
# A333286: Triangle read by rows: consider a figure made up of a row of n congruent rectangles and the diagonals of all visible rectangles; T(n,k) (1 <= k <= n) is the number of triangular regions in the k-th rectangle.

The programs for A333286, there is no canonical definition to state claims against.
-/

/-! ## A333286.P11658811704272302795

`A333288(1+n)-A333287(n+1)`
-/

namespace A333286.P11658811704272302795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333288 (1 + n) - A333287 (n + 1)

end

end A333286.P11658811704272302795

/-! ## A333286.P1144267282094161011

`A333288(n+1)+A057428(n)*A333287(n+1)`
-/

namespace A333286.P1144267282094161011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333288 (n + 1) + A057428 n * A333287 (n + 1)

end

end A333286.P1144267282094161011

/-! ## A333286.P5550838482272402214

`A333288(n+1)+A001489(A333287(n+1))`
-/

namespace A333286.P5550838482272402214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333288 (n + 1) + A001489 (A333287 (n + 1)).toNat

end

end A333286.P5550838482272402214

/-!
# A333287: Triangle read by rows: consider a figure made up of a row of n congruent rectangles and the diagonals of all visible rectangles; T(n,k) (1 <= k <= n) is the number of quadrilateral regions in the k-th rectangle.

The programs for A333287, there is no canonical definition to state claims against.
-/

/-! ## A333287.P8742075379013239922

`A333288(n+1)-A333286(n+1)`
-/

namespace A333287.P8742075379013239922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333288 (n + 1) - A333286 (n + 1)

end

end A333287.P8742075379013239922

/-! ## A333287.P16987266120069225990

`A333288(A000027(n+1))+A001478(A333286(n+1))`
-/

namespace A333287.P16987266120069225990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333288 (A000027 (n + 1)).toNat + A001478 (A333286 (n + 1)).toNat

end

end A333287.P16987266120069225990

/-! ## A333287.P14818402346274788289

`A333288(A038722(n+1))+A001478(A333286(n+1))`
-/

namespace A333287.P14818402346274788289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333288 (A038722 (n + 1)).toNat + A001478 (A333286 (n + 1)).toNat

end

end A333287.P14818402346274788289

/-! ## A333287.P16696085360682761494

`A333288(A061579(n)+1)+A001478(A333286(n+1))`
-/

namespace A333287.P16696085360682761494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333288 (A061579 n + 1).toNat + A001478 (A333286 (n + 1)).toNat

end

end A333287.P16696085360682761494

/-! ## A333287.P7972230918799884027

`A333288(A060681(2*(n+1)))+A001478(A333286(n+1))`
-/

namespace A333287.P7972230918799884027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333288 (A060681 (2 * (n + 1))).toNat + A001478 (A333286 (n + 1)).toNat

end

end A333287.P7972230918799884027

/-!
# A333288: Triangle read by rows: consider a figure made up of a row of n congruent rectangles and the diagonals of all visible rectangles; T(n,k) (1 <= k <= n) is the number of regions in the k-th rectangle.

The programs for A333288, there is no canonical definition to state claims against.
-/

/-! ## A333288.P16917039500425839382

`A333287(1+n)+A333286(n+1)`
-/

namespace A333288.P16917039500425839382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333287 (1 + n) + A333286 (n + 1)

end

end A333288.P16917039500425839382

/-!
# A333289: Irregular triangle read by rows: coefficients a_{r,j} (r>=1, j>=0) arising from an expansion of the partition function.

The programs for A333289, there is no canonical definition to state claims against.
-/

/-! ## A333289.P732404664056510980

`Δ[Δ[A238468(A191590(n+2))]]`
-/

namespace A333289.P732404664056510980
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238468 (A191590 (n + 2)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A333289.P732404664056510980

/-! ## A333289.P14099229172010759057

`Δ[A191336(record[A141530(n)])]`
-/

namespace A333289.P14099229172010759057
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141530 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191336 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A333289.P14099229172010759057

/-! ## A333289.P3487391455092458493

`Δ[A259024(∑[A094792(n)])]`
-/

namespace A333289.P3487391455092458493
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094792 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259024 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A333289.P3487391455092458493

/-! ## A333289.P6561067590663171353

`Δ[A099917(Δ[A122746(n)])]`
-/

namespace A333289.P6561067590663171353
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122746 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099917 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A333289.P6561067590663171353

/-! ## A333289.P12349725461083100519

`Δ[A191329(record[A195841(n+1)])]`
-/

namespace A333289.P12349725461083100519
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195841 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191329 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A333289.P12349725461083100519

/-!
# A333290: Irregular triangle read by rows: coefficients b_{r,j} (r>=1, j>=0) arising from an expansion of the partition function.

The programs for A333290, there is no canonical definition to state claims against.
-/

/-! ## A333290.P7757962820561681958

`A231599(n)%3`
-/

namespace A333290.P7757962820561681958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A231599 n) 3

end

end A333290.P7757962820561681958

/-! ## A333290.P10914495367469717706

`A231599(xor(n, char[n!-1]))`
-/

namespace A333290.P10914495367469717706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231599 (Nat.xor n (if ∃ j, f1 j = (n : ℤ) then 1 else 0))

end

end A333290.P10914495367469717706

/-! ## A333290.P6010119356080346837

`A231599(n)^A178334(n)`
-/

namespace A333290.P6010119356080346837
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A231599 n : ℚ) ^ (A178334 n : ℤ)

end

end A333290.P6010119356080346837

/-! ## A333290.P14318575270444281325

`or(char[A000108(n)], A231599(n))`
-/

namespace A333290.P14318575270444281325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A231599 n)

end

end A333290.P14318575270444281325

/-! ## A333290.P13143594295999882949

`or(char[A000142(n)], A231599(n))`
-/

namespace A333290.P13143594295999882949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A231599 n)

end

end A333290.P13143594295999882949

/-! ## A333290.P9776425348022513946

`or(char[A000230(n)], A231599(n))`
-/

namespace A333290.P9776425348022513946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000230 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A231599 n)

end

end A333290.P9776425348022513946

/-! ## A333290.P15199736782583644019

`or(char[A000244(n)], A231599(n))`
-/

namespace A333290.P15199736782583644019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A231599 n)

end

end A333290.P15199736782583644019

/-! ## A333290.P12331249607872215062

`or(char[A000295(n)], A231599(n))`
-/

namespace A333290.P12331249607872215062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000295 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A231599 n)

end

end A333290.P12331249607872215062

/-! ## A333290.P12647841376700563019

`or(char[A000326(n)], A231599(n))`
-/

namespace A333290.P12647841376700563019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000326 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A231599 n)

end

end A333290.P12647841376700563019

/-! ## A333290.P9128568623470395753

`or(char[A000578(n)], A231599(n))`
-/

namespace A333290.P9128568623470395753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A231599 n)

end

end A333290.P9128568623470395753

/-! ## A333290.P13798723656725391729

`A007318(∑{p}[n+1, gcd(n, #)])*A231599(n)`
-/

namespace A333290.P13798723656725391729
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (∑ p ∈ Nat.primeFactors (f1 n), Nat.gcd n p) * A231599 n

end

end A333290.P13798723656725391729

/-!
# A333291: a(n) = Sum_{i=1..n, gcd(i,n)=1} i*phi(i) where phi is Euler's totient function A000010.

The programs for A333291, there is no canonical definition to state claims against.
-/

/-! ## A333291.P14466418739677381806

`2*A307997(n+1)-1`
-/

namespace A333291.P14466418739677381806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A307997 (n + 1) - 1

end

end A333291.P14466418739677381806

/-! ## A333291.P289493538298434226

`A057428(n)+A040000(n)*A307997(n+1)`
-/

namespace A333291.P289493538298434226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n + A040000 n * A307997 (n + 1)

end

end A333291.P289493538298434226

/-! ## A333291.P15169774447041634215

`A004273(A307997(n+1))`
-/

namespace A333291.P15169774447041634215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A307997 (n + 1)).toNat

end

end A333291.P15169774447041634215

/-!
# A333293: a(n) = Sum_{k=1..n-1} k^2*phi(k) + n^2*phi(n)/2, where phi = A000010.

The programs for A333293, the canonical program `A333293.P15015957038887528182` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A333293 has offset 2).

The definition of A333293 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A333293.P15015957038887528182

`(A319087(n+1)+A319087(n+2))/2`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A333293

/-- `(A319087(n+1)+A319087(n+2))/2` -/
def P15015957038887528182.Spec : Prop :=
  ∀ n, P15015957038887528182.a n = (A333293 (n + 2) : ℚ)

end A333293

/-! ## A333293.P10856545420594456533

`∑[A053191(n+1)]+A053191(n+2)/2`
-/

namespace A333293.P10856545420594456533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053191 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) + (A053191 (n + 2) : ℚ) / 2

end

end A333293.P10856545420594456533

namespace A333293

/-- `∑[A053191(n+1)]+A053191(n+2)/2` -/
def P10856545420594456533.Spec : Prop :=
  ∀ n, P10856545420594456533.a n = (A333293 (n + 2) : ℚ)

end A333293

/-! ## A333293.P8217224397384888333

`A333292(∑[2+n])`
-/

namespace A333293.P8217224397384888333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333292 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A333293.P8217224397384888333

namespace A333293

/-- `A333292(∑[2+n])` -/
def P8217224397384888333.Spec : Prop :=
  ∀ n, P8217224397384888333.a n = A333293 (n + 2)

end A333293

/-! ## A333293.P12626790995422987784

`record[A333292(A000096(A003602(n+1)))]`
-/

namespace A333293.P12626790995422987784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333292 (A000096 (A003602 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A333293.P12626790995422987784

namespace A333293

/-- `record[A333292(A000096(A003602(n+1)))]` -/
def P12626790995422987784.Spec : Prop :=
  ∀ n, P12626790995422987784.a n = A333293 (n + 2)

end A333293

/-! ## A333293.P17303796272484442486

`record[A333292(A000096(A003963(n+1)))]`
-/

namespace A333293.P17303796272484442486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333292 (A000096 (A003963 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A333293.P17303796272484442486

namespace A333293

/-- `record[A333292(A000096(A003963(n+1)))]` -/
def P17303796272484442486.Spec : Prop :=
  ∀ n, P17303796272484442486.a n = A333293 (n + 2)

end A333293

/-! ## A333293.P11752859585240430481

`record[A333292(A000096(A032742(n+1)))]`
-/

namespace A333293.P11752859585240430481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333292 (A000096 (A032742 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A333293.P11752859585240430481

namespace A333293

/-- `record[A333292(A000096(A032742(n+1)))]` -/
def P11752859585240430481.Spec : Prop :=
  ∀ n, P11752859585240430481.a n = A333293 (n + 2)

end A333293

/-! ## A333293.P3920374586529168196

`record[A333292(A000096(A026238(n+2)))]`
-/

namespace A333293.P3920374586529168196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333292 (A000096 (A026238 (n + 2)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A333293.P3920374586529168196

namespace A333293

/-- `record[A333292(A000096(A026238(n+2)))]` -/
def P3920374586529168196.Spec : Prop :=
  ∀ n, P3920374586529168196.a n = A333293 (n + 2)

end A333293

/-!
# A333294: Main diagonal of triangle in A333282.

The programs for A333294, there is no canonical definition to state claims against.
-/

/-! ## A333294.P7058418888509501775

`A333282(∑[1+n])`
-/

namespace A333294.P7058418888509501775
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333282 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A333294.P7058418888509501775

/-! ## A333294.P18033239001227273552

`record[A333282(abs(A145063(n)))]`
-/

namespace A333294.P18033239001227273552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333282 |A145063 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A333294.P18033239001227273552

/-! ## A333294.P121865275878707953

`record[A333282(A038722(n+1))]`
-/

namespace A333294.P121865275878707953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333282 (A038722 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A333294.P121865275878707953

/-!
# A333295: Triangle read by rows: T(m,n) = Sum_{1 <= i <= m, 1 <= j <= n, gcd{i,j}=1} 1, where m >= n >= 1.

The programs for A333295, there is no canonical definition to state claims against.
-/

/-! ## A333295.P8234164836263580299

`A135646(A245300(n)+1)`
-/

namespace A333295.P8234164836263580299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135646 (A245300 n + 1).toNat

end

end A333295.P8234164836263580299

/-! ## A333295.P14489501753623144235

`A049695(A245300(comp[∑[n]]))-1`
-/

namespace A333295.P14489501753623144235
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049695 (A245300 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)).toNat - 1

end

end A333295.P14489501753623144235

/-! ## A333295.P9665133607985053100

`A049687(A001283(n+2)-A193974(n))-2`
-/

namespace A333295.P9665133607985053100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049687 (A001283 (n + 2) - A193974 n).toNat - 2

end

end A333295.P9665133607985053100

/-! ## A333295.P16994879094326315387

`A300778(n+1)-2`
-/

namespace A333295.P16994879094326315387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300778 (n + 1) - 2

end

end A333295.P16994879094326315387

/-! ## A333295.P5338053681752278411

`A331781(comp[∑[n]]+1)`
-/

namespace A333295.P5338053681752278411
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331781 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1)

end

end A333295.P5338053681752278411

/-! ## A333295.P3905975069381071437

`A023444(A300778(n+1))`
-/

namespace A333295.P3905975069381071437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A300778 (n + 1)).toNat

end

end A333295.P3905975069381071437

/-! ## A333295.P18226199177850123041

`A023448(A300778(n+1)+4)`
-/

namespace A333295.P18226199177850123041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023448 (A300778 (n + 1) + 4).toNat

end

end A333295.P18226199177850123041

/-!
# A333296: Largest number of non-congruent integer-sided bricks that can be assembled into an n X n X n cube.

The programs for A333296, there is no canonical definition to state claims against.
-/

/-! ## A333296.P16412300493950396537

`∑[a(floor(a(n-1)/7))+n]` with `a(0)=1, a(1)=0, a(2)=5`
-/

namespace A333296.P16412300493950396537
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 5] fun n f1 =>
  f1 ⌊(f1 (n - 1) : ℚ) / 7⌋.toNat + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A333296.P16412300493950396537

/-! ## A333296.P5533941169398546159

`floor((n+2)/(π-2)+a(n-1))` with `a(0)=1, a(1)=1, a(2)=6`
-/

namespace A333296.P5533941169398546159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 6] fun n a =>
  ⌊(n + 2 : ℝ) / (Real.pi - 2) + (a (n - 1) : ℝ)⌋

end

end A333296.P5533941169398546159

/-! ## A333296.P6453439848929999296

`fp[log(A032303(n+2))]`
-/

namespace A333296.P6453439848929999296
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A032303 (n + 2) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A333296.P6453439848929999296

/-! ## A333296.P12954643340170288132

`∑[A124808(n)]^(1-char[1])`
-/

namespace A333296.P12954643340170288132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124808 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) ^ (1 - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) : ℤ)

end

end A333296.P12954643340170288132

/-! ## A333296.P18254509114043667366

`∑[A271490(n+1)]^floor(atan(n))`
-/

namespace A333296.P18254509114043667366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271490 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) ^ (⌊Real.arctan (n : ℝ)⌋ : ℤ)

end

end A333296.P18254509114043667366

/-!
# A333297: a(n) = Sum_{i=1..n, j=1..n, gcd(i,j)=1} i.

The programs for A333297, the canonical program `A333297.P31369607069577586` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A333297 has offset 1).

The definition of A333297 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023896, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A333297.P31369607069577586

`a(n-1)+3*A023896(n+1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A333297

/-- `a(n-1)+3*A023896(n+1)` -/
def P31369607069577586.Spec : Prop :=
  ∀ n, P31369607069577586.a n = A333297 (n + 1)

theorem P31369607069577586.correct : P31369607069577586.Spec := by
  intro n
  simp only [A333297, Nat.add_sub_cancel]

end A333297

/-! ## A333297.P8191326867950591572

`a(n-1)+3*(n+1)*A000010(n+1)/2` with `a(0)=1`
-/

namespace A333297.P8191326867950591572
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + ((3 * (n + 1) : ℤ) * A000010 (n + 1) : ℚ) / 2

end

end A333297.P8191326867950591572

namespace A333297

/-- `a(n-1)+3*(n+1)*A000010(n+1)/2` -/
def P8191326867950591572.Spec : Prop :=
  ∀ n, P8191326867950591572.a n = (A333297 (n + 1) : ℚ)

end A333297

/-! ## A333297.P2212686776357001138

`3*A213544(n+1)-2`
-/

namespace A333297.P2212686776357001138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A213544 (n + 1) - 2

end

end A333297.P2212686776357001138

namespace A333297

/-- `3*A213544(n+1)-2` -/
def P2212686776357001138.Spec : Prop :=
  ∀ n, P2212686776357001138.a n = A333297 (n + 1)

end A333297

/-! ## A333297.P3279338392635097592

`∑[floor(A064400(n+1)/2)]`
-/

namespace A333297.P3279338392635097592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A064400 (n + 1) : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A333297.P3279338392635097592

namespace A333297

/-- `∑[floor(A064400(n+1)/2)]` -/
def P3279338392635097592.Spec : Prop :=
  ∀ n, P3279338392635097592.a n = A333297 (n + 1)

end A333297

/-! ## A333297.P14741337176026979620

`3*∑[A023896(n+1)]-2`
-/

namespace A333297.P14741337176026979620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023896 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (∑ j ∈ Finset.range (n + 1), f1 j) - 2

end

end A333297.P14741337176026979620

namespace A333297

/-- `3*∑[A023896(n+1)]-2` -/
def P14741337176026979620.Spec : Prop :=
  ∀ n, P14741337176026979620.a n = A333297 (n + 1)

end A333297

/-! ## A333297.P13859908625289481662

`3*(A011755(n+1)+1)/2-2`
-/

namespace A333297.P13859908625289481662
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 * ((A011755 (n + 1) + 1 : ℚ) / 2) - 2

end

end A333297.P13859908625289481662

namespace A333297

/-- `3*(A011755(n+1)+1)/2-2` -/
def P13859908625289481662.Spec : Prop :=
  ∀ n, P13859908625289481662.a n = (A333297 (n + 1) : ℚ)

end A333297

/-! ## A333297.P72536999612816760

`∑[A023896(n+1)*A122553(n)]`
-/

namespace A333297.P72536999612816760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023896 (n + 1) * A122553 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A333297.P72536999612816760

namespace A333297

/-- `∑[A023896(n+1)*A122553(n)]` -/
def P72536999612816760.Spec : Prop :=
  ∀ n, P72536999612816760.a n = A333297 (n + 1)

end A333297

/-! ## A333297.P11348497813994584845

`A011755(n+1)+A213544(n+1)-1`
-/

namespace A333297.P11348497813994584845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011755 (n + 1) + (A213544 (n + 1) - 1)

end

end A333297.P11348497813994584845

namespace A333297

/-- `A011755(n+1)+A213544(n+1)-1` -/
def P11348497813994584845.Spec : Prop :=
  ∀ n, P11348497813994584845.a n = A333297 (n + 1)

end A333297

/-! ## A333297.P9955271658266783080

`3*∑[ceil(A000010((n+1)²)/2)]-2`
-/

namespace A333297.P9955271658266783080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A000010 ((n + 1) ^ 2) : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (∑ j ∈ Finset.range (n + 1), f1 j) - 2

end

end A333297.P9955271658266783080

namespace A333297

/-- `3*∑[ceil(A000010((n+1)²)/2)]-2` -/
def P9955271658266783080.Spec : Prop :=
  ∀ n, P9955271658266783080.a n = A333297 (n + 1)

end A333297

/-! ## A333297.P14137335226786334804

`A173467(A206350(n+2)-2)`
-/

namespace A333297.P14137335226786334804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173467 (A206350 (n + 2) - 2).toNat

end

end A333297.P14137335226786334804

namespace A333297

/-- `A173467(A206350(n+2)-2)` -/
def P14137335226786334804.Spec : Prop :=
  ∀ n, P14137335226786334804.a n = A333297 (n + 1)

end A333297

/-! ## A333297.P6076958091827655885

`A173509(A206350(n+2)-2)`
-/

namespace A333297.P6076958091827655885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173509 (A206350 (n + 2) - 2).toNat

end

end A333297.P6076958091827655885

namespace A333297

/-- `A173509(A206350(n+2)-2)` -/
def P6076958091827655885.Spec : Prop :=
  ∀ n, P6076958091827655885.a n = A333297 (n + 1)

end A333297

/-! ## A333297.P4457847977330374142

`∑[A025480(A002618(n+1))+A002618(n+1)]`
-/

namespace A333297.P4457847977330374142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A002618 (n + 1)).toNat + A002618 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A333297.P4457847977330374142

namespace A333297

/-- `∑[A025480(A002618(n+1))+A002618(n+1)]` -/
def P4457847977330374142.Spec : Prop :=
  ∀ n, P4457847977330374142.a n = A333297 (n + 1)

end A333297

/-!
# A333298: Number of canonical sequences of moves of length n for the Rubik cube puzzle using the half-turn metric.

The programs for A333298, the canonical program `A333298.P18341790025917198464` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A333298 has offset 0).

The definition of A333298 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A333298.P16417650056454101637

`ogf((1+6x+9x^2)/(1-12x-18x^2))`
-/

namespace A333298.P16417650056454101637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, 9] [1, -12, -18] n

end

end A333298.P16417650056454101637

namespace A333298

/-- `ogf((1+6x+9x^2)/(1-12x-18x^2))` -/
def P16417650056454101637.Spec : Prop :=
  ∀ n, P16417650056454101637.a n = A333298 n

/-- Found by the tactic `generating_function`. -/
theorem P16417650056454101637.correct : P16417650056454101637.Spec := by
  sequence_tactic Tactics.generating_function [A333298] [A333298.P16417650056454101637.a, A333298.P18341790025917198464.a] [] {numerator := [1, 6, 9], denominator := [1, -12, -18], expansion := "program", seeds := 3, shifts := [1, 2], features := []}

end A333298

/-! ## A333298.P18341790025917198464

`12*a(n-1)+18*a(n-2)` with `a(0)=1, a(1)=18, a(2)=243`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A333298

/-- `12*a(n-1)+18*a(n-2)` -/
def P18341790025917198464.Spec : Prop :=
  ∀ n, (P18341790025917198464.a n : ℤ) = A333298 n

theorem P18341790025917198464.correct : P18341790025917198464.Spec := by
  intro n
  simp only [A333298]

end A333298

/-! ## A333298.P13004623138681423803

`3^n*floor(A123348(n+1)/2)`
-/

namespace A333298.P13004623138681423803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * ⌊(A123348 (n + 1) : ℚ) / 2⌋

end

end A333298.P13004623138681423803

namespace A333298

/-- `3^n*floor(A123348(n+1)/2)` -/
def P13004623138681423803.Spec : Prop :=
  ∀ n, P13004623138681423803.a n = A333298 n

end A333298

/-!
# A333299: Number of canonical sequences of moves of length n for the Rubik's cube puzzle using the quarter-turn metric.

The programs for A333299, the canonical program `A333299.P7666856941899253900` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A333299 has offset 0).

The definition of A333299 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 103 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A333299.P7666856941899253900

`ogf((1+4x+6x^2+4x^3+x^4)/(1-8x-12x^2-8x^3-2x^4))`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A333299

/-- `ogf((1+4x+6x^2+4x^3+x^4)/(1-8x-12x^2-8x^3-2x^4))` -/
def P7666856941899253900.Spec : Prop :=
  ∀ n, P7666856941899253900.a n = A333299 n

theorem P7666856941899253900.correct : P7666856941899253900.Spec := by
  intro n
  simp only [A333299]

end A333299

