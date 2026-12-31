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
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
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
import Seq.B008.C001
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
import Tactics.Generated.keepers_merged
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.unfold_grind_references
import Tactics.generating_function
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A365800: Dirichlet inverse of the characteristic function of triangular numbers (A010054).

The programs for A365800, there is no canonical definition to state claims against.
-/

/-! ## A365800.P17280359576687351484

`(∑[A107102(3*(n+1))]-1)%2`
-/

namespace A365800.P17280359576687351484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107102 (3 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j - 1) 2

end

end A365800.P17280359576687351484

/-! ## A365800.P5450927472419245292

`(-A308264(n+1))^A303814(n)`
-/

namespace A365800.P5450927472419245292
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-A308264 (n + 1) : ℚ) ^ (A303814 n : ℤ)

end

end A365800.P5450927472419245292

/-! ## A365800.P17360628781402732123

`A000038(n)-A014828(A270882(n+1))`
-/

namespace A365800.P17360628781402732123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n - A014828 (A270882 (n + 1)).toNat

end

end A365800.P17360628781402732123

/-! ## A365800.P10478980894945271534

`A014016(A283052(n+1)-A014016(n))`
-/

namespace A365800.P10478980894945271534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014016 (A283052 (n + 1) - A014016 n).toNat

end

end A365800.P10478980894945271534

/-! ## A365800.P8370169722023540682

`A240328(A188647(n)%A280184(n+1))`
-/

namespace A365800.P8370169722023540682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240328 (Int.tmod (A188647 n) (A280184 (n + 1))).toNat

end

end A365800.P8370169722023540682

/-!
# A365801: Numbers k such that A163511(k) is a cube.

The programs for A365801, there is no canonical definition to state claims against.
-/

/-! ## A365801.P3729297768884826731

`eq[1, A014750(A365805(n))]`
-/

namespace A365801.P3729297768884826731
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014750 (A365805 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A365801.P3729297768884826731

/-! ## A365801.P548768793000794072

`eq[1, A050985(A278531(n))]`
-/

namespace A365801.P548768793000794072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050985 (A278531 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A365801.P548768793000794072

/-! ## A365801.P9377470145508241946

`eq[1, A010057(A364297(n))]`
-/

namespace A365801.P9377470145508241946
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010057 (A364297 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A365801.P9377470145508241946

/-! ## A365801.P651736231854926152

`lt[A010057(n+3), A010057(A364297(n))]`
-/

namespace A365801.P651736231854926152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010057 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010057 (A364297 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A365801.P651736231854926152

/-!
# A365802: Numbers k such that A163511(k) is a fifth power.

The programs for A365802, there is no canonical definition to state claims against.
-/

/-! ## A365802.P13222748137581871403

`eq[0, A117444(A365805(n))]`
-/

namespace A365802.P13222748137581871403
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117444 (A365805 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A365802.P13222748137581871403

/-! ## A365802.P2213348571923807284

`eq[A344005(n+1)², A171443(n)]`
-/

namespace A365802.P2213348571923807284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344005 (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171443 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A365802.P2213348571923807284

/-!
# A365803: Dirichlet inverse of bijective base-3 reverse of n (A263273).

The programs for A365803, there is no canonical definition to state claims against.
-/

/-! ## A365803.P14594522300614357514

`A365804(1+n)-A263273(n+1)`
-/

namespace A365803.P14594522300614357514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365804 (1 + n) - A263273 (n + 1)

end

end A365803.P14594522300614357514

/-!
# A365804: Sum of bijective base-3 reverse of n (A263273) and its Dirichlet inverse.

The programs for A365804, there is no canonical definition to state claims against.
-/

/-! ## A365804.P6384521089424676595

`A263273(n+1)+A365803(n+1)`
-/

namespace A365804.P6384521089424676595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263273 (n + 1) + A365803 (n + 1)

end

end A365804.P6384521089424676595

/-!
# A365805: a(n) = largest exponent m for which a representation of the form A163511(n) = k^m exists (for some k). a(0) = 0 by convention.

The programs for A365805, the canonical program `A365805.P12560475463864652643` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365805 has offset 0).

The definition of A365805 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A052409, A163511, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A365805.P12560475463864652643

`A052409(A163511(n))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A365805

/-- `A052409(A163511(n))` -/
def P12560475463864652643.Spec : Prop :=
  ∀ n, P12560475463864652643.a n = A365805 n

theorem P12560475463864652643.correct : P12560475463864652643.Spec := by
  intro n
  simp only [A365805]

end A365805

/-! ## A365805.P11089418545485725264

`A366281(A057889(n))`
-/

namespace A365805.P11089418545485725264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366281 (A057889 n).toNat

end

end A365805.P11089418545485725264

namespace A365805

/-- `A366281(A057889(n))` -/
def P11089418545485725264.Spec : Prop :=
  ∀ n, P11089418545485725264.a n = A365805 n

end A365805

/-! ## A365805.P4601378045038503712

`A289508(A253565(n))`
-/

namespace A365805.P4601378045038503712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289508 (A253565 n).toNat

end

end A365805.P4601378045038503712

namespace A365805

/-- `A289508(A253565(n))` -/
def P4601378045038503712.Spec : Prop :=
  ∀ n, P4601378045038503712.a n = A365805 n

end A365805

/-! ## A365805.P16834523218794825279

`A158378(A332214(n))`
-/

namespace A365805.P16834523218794825279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158378 (A332214 n).toNat

end

end A365805.P16834523218794825279

namespace A365805

/-- `A158378(A332214(n))` -/
def P16834523218794825279.Spec : Prop :=
  ∀ n, P16834523218794825279.a n = A365805 n

end A365805

/-! ## A365805.P13425733169163172060

`A382759(A082208(n+1))`
-/

namespace A365805.P13425733169163172060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382759 (A082208 (n + 1)).toNat

end

end A365805.P13425733169163172060

namespace A365805

/-- `A382759(A082208(n+1))` -/
def P13425733169163172060.Spec : Prop :=
  ∀ n, P13425733169163172060.a n = A365805 n

end A365805

/-!
# A365807: a(n) = 1 if A163511(n) is a square, 0 otherwise.

The programs for A365807, the canonical program `A365807.P7768995048888628650` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365807 has offset 0).

The definition of A365807 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A163511, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A365807.P17040403882932829141

`A059841(A365805(n))`
-/

namespace A365807.P17040403882932829141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A365805 n).toNat

end

end A365807.P17040403882932829141

namespace A365807

/-- `A059841(A365805(n))` -/
def P17040403882932829141.Spec : Prop :=
  ∀ n, P17040403882932829141.a n = A365807 n

end A365807

/-! ## A365807.P7768995048888628650

`A010052(A163511(n))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A365807

/-- `A010052(A163511(n))` -/
def P7768995048888628650.Spec : Prop :=
  ∀ n, P7768995048888628650.a n = A365807 n

theorem P7768995048888628650.correct : P7768995048888628650.Spec := by
  intro n
  simp only [A365807]

end A365807

/-! ## A365807.P16829010871914490699

`A324183(n)%2`
-/

namespace A365807.P16829010871914490699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A324183 n) 2

end

end A365807.P16829010871914490699

namespace A365807

/-- `A324183(n)%2` -/
def P16829010871914490699.Spec : Prop :=
  ∀ n, P16829010871914490699.a n = A365807 n

end A365807

/-! ## A365807.P10484736665553079742

`log2(gcd(2, A365805(n)))`
-/

namespace A365807.P10484736665553079742
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Int.gcd 2 (A365805 n) : ℝ)

end

end A365807.P10484736665553079742

namespace A365807

/-- `log2(gcd(2, A365805(n)))` -/
def P10484736665553079742.Spec : Prop :=
  ∀ n, P10484736665553079742.a n = (A365807 n : ℝ)

end A365807

/-! ## A365807.P3678336381927144812

`char[A365808(n+1)]`
-/

namespace A365807.P3678336381927144812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A365807.P3678336381927144812

namespace A365807

/-- `char[A365808(n+1)]` -/
def P3678336381927144812.Spec : Prop :=
  ∀ n, (P3678336381927144812.a n : ℤ) = A365807 n

end A365807

/-! ## A365807.P8838253451463908786

`A085405(A180200(n))`
-/

namespace A365807.P8838253451463908786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085405 (A180200 n).toNat

end

end A365807.P8838253451463908786

namespace A365807

/-- `A085405(A180200(n))` -/
def P8838253451463908786.Spec : Prop :=
  ∀ n, P8838253451463908786.a n = A365807 n

end A365807

/-! ## A365807.P12561702237998596329

`A000035(A324183(n))`
-/

namespace A365807.P12561702237998596329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A324183 n).toNat

end

end A365807.P12561702237998596329

namespace A365807

/-- `A000035(A324183(n))` -/
def P12561702237998596329.Spec : Prop :=
  ∀ n, P12561702237998596329.a n = A365807 n

end A365807

/-! ## A365807.P1916902413811460353

`A014707(2*A324183(n))`
-/

namespace A365807.P1916902413811460353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014707 (2 * A324183 n).toNat

end

end A365807.P1916902413811460353

namespace A365807

/-- `A014707(2*A324183(n))` -/
def P1916902413811460353.Spec : Prop :=
  ∀ n, P1916902413811460353.a n = A365807 n

end A365807

/-! ## A365807.P1389365212642784947

`A324184(2*n+1)%2`
-/

namespace A365807.P1389365212642784947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A324184 (2 * n + 1)) 2

end

end A365807.P1389365212642784947

namespace A365807

/-- `A324184(2*n+1)%2` -/
def P1389365212642784947.Spec : Prop :=
  ∀ n, P1389365212642784947.a n = A365807 n

end A365807

/-! ## A365807.P16176959553643235199

`A324186(2*n+1)%2`
-/

namespace A365807.P16176959553643235199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A324186 (2 * n + 1)) 2

end

end A365807.P16176959553643235199

namespace A365807

/-- `A324186(2*n+1)%2` -/
def P16176959553643235199.Spec : Prop :=
  ∀ n, P16176959553643235199.a n = A365807 n

end A365807

/-! ## A365807.P2179507298820128147

`A324188(2*n+1)%2`
-/

namespace A365807.P2179507298820128147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A324188 (2 * n + 1)) 2

end

end A365807.P2179507298820128147

namespace A365807

/-- `A324188(2*n+1)%2` -/
def P2179507298820128147.Spec : Prop :=
  ∀ n, P2179507298820128147.a n = A365807 n

end A365807

/-! ## A365807.P16007923790284859975

`A366797(2*n+1)%2`
-/

namespace A365807.P16007923790284859975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A366797 (2 * n + 1)) 2

end

end A365807.P16007923790284859975

namespace A365807

/-- `A366797(2*n+1)%2` -/
def P16007923790284859975.Spec : Prop :=
  ∀ n, P16007923790284859975.a n = A365807 n

end A365807

/-! ## A365807.P14602265366411431213

`C(A332995(2*n+1), 2*n+1)`
-/

namespace A365807.P14602265366411431213
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A332995 (2 * n + 1)).toNat (2 * n + 1)

end

end A365807.P14602265366411431213

namespace A365807

/-- `C(A332995(2*n+1), 2*n+1)` -/
def P14602265366411431213.Spec : Prop :=
  ∀ n, (P14602265366411431213.a n : ℤ) = A365807 n

end A365807

/-! ## A365807.P3901307666939246130

`A037011(A337909(n+1))`
-/

namespace A365807.P3901307666939246130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037011 (A337909 (n + 1)).toNat

end

end A365807.P3901307666939246130

namespace A365807

/-- `A037011(A337909(n+1))` -/
def P3901307666939246130.Spec : Prop :=
  ∀ n, P3901307666939246130.a n = A365807 n

end A365807

/-! ## A365807.P5376438139985259103

`A086747(A004761(n+2))`
-/

namespace A365807.P5376438139985259103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086747 (A004761 (n + 2)).toNat

end

end A365807.P5376438139985259103

namespace A365807

/-- `A086747(A004761(n+2))` -/
def P5376438139985259103.Spec : Prop :=
  ∀ n, P5376438139985259103.a n = A365807 n

end A365807

/-! ## A365807.P14026788498556758684

`C(A292271(2*n+1), 2*n+1)`
-/

namespace A365807.P14026788498556758684
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A292271 (2 * n + 1)).toNat (2 * n + 1)

end

end A365807.P14026788498556758684

namespace A365807

/-- `C(A292271(2*n+1), 2*n+1)` -/
def P14026788498556758684.Spec : Prop :=
  ∀ n, (P14026788498556758684.a n : ℤ) = A365807 n

end A365807

/-! ## A365807.P14341714160860269393

`A000007(A292274(2*n+1))`
-/

namespace A365807.P14341714160860269393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A292274 (2 * n + 1)).toNat

end

end A365807.P14341714160860269393

namespace A365807

/-- `A000007(A292274(2*n+1))` -/
def P14341714160860269393.Spec : Prop :=
  ∀ n, P14341714160860269393.a n = A365807 n

end A365807

/-! ## A365807.P10602117921988857411

`A302052(A252755(n))`
-/

namespace A365807.P10602117921988857411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302052 (A252755 n).toNat

end

end A365807.P10602117921988857411

namespace A365807

/-- `A302052(A252755(n))` -/
def P10602117921988857411.Spec : Prop :=
  ∀ n, P10602117921988857411.a n = A365807 n

end A365807

/-! ## A365807.P16213541047268454011

`C(A292593(2*n+1), 2*n+1)`
-/

namespace A365807.P16213541047268454011
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A292593 (2 * n + 1)).toNat (2 * n + 1)

end

end A365807.P16213541047268454011

namespace A365807

/-- `C(A292593(2*n+1), 2*n+1)` -/
def P16213541047268454011.Spec : Prop :=
  ∀ n, (P16213541047268454011.a n : ℤ) = A365807 n

end A365807

/-! ## A365807.P8141375072204729951

`A317542(A346303(n+1))`
-/

namespace A365807.P8141375072204729951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317542 (A346303 (n + 1)).toNat

end

end A365807.P8141375072204729951

namespace A365807

/-- `A317542(A346303(n+1))` -/
def P8141375072204729951.Spec : Prop :=
  ∀ n, P8141375072204729951.a n = A365807 n

end A365807

/-!
# A365808: Numbers k such that A163511(k) is a square.

The programs for A365808, the canonical program `A365808.P18059643760552441775` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365808 has offset 1).

The definition of A365808 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1597 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A365808.P18059643760552441775

`eq[1, A365807(n)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A365808

/-- `eq[1, A365807(n)]` -/
def P18059643760552441775.Spec : Prop :=
  ∀ n, (P18059643760552441775.a n : ℤ) = A365808 (n + 1)

theorem P18059643760552441775.correct : P18059643760552441775.Spec := by
  intro n
  simp only [A365808, Nat.add_sub_cancel]

end A365808

/-! ## A365808.P12322554923273789637

`filter[A059009(n), A365807(#)]`
-/

namespace A365808.P12322554923273789637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059009 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365807 (f1 j).toNat = 1) n)

end

end A365808.P12322554923273789637

namespace A365808

/-- `filter[A059009(n), A365807(#)]` -/
def P12322554923273789637.Spec : Prop :=
  ∀ n, P12322554923273789637.a n = A365808 (n + 1)

end A365808

/-! ## A365808.P15010289253828727547

`eq[0, A332998(2*n+1)]`
-/

namespace A365808.P15010289253828727547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332998 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A365808.P15010289253828727547

namespace A365808

/-- `eq[0, A332998(2*n+1)]` -/
def P15010289253828727547.Spec : Prop :=
  ∀ n, (P15010289253828727547.a n : ℤ) = A365808 (n + 1)

end A365808

/-! ## A365808.P18210487674232560680

`filter[A063946(n), A365807(#)]`
-/

namespace A365808.P18210487674232560680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063946 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365807 (f1 j).toNat = 1) n)

end

end A365808.P18210487674232560680

namespace A365808

/-- `filter[A063946(n), A365807(#)]` -/
def P18210487674232560680.Spec : Prop :=
  ∀ n, P18210487674232560680.a n = A365808 (n + 1)

end A365808

/-! ## A365808.P9974135184582227620

`filter[A174438(n+1), A365807(#)]`
-/

namespace A365808.P9974135184582227620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174438 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365807 (f1 j).toNat = 1) n)

end

end A365808.P9974135184582227620

namespace A365808

/-- `filter[A174438(n+1), A365807(#)]` -/
def P9974135184582227620.Spec : Prop :=
  ∀ n, P9974135184582227620.a n = A365808 (n + 1)

end A365808

/-! ## A365808.P2195482635479427621

`filter[A047267(n+1), A365807(#)]`
-/

namespace A365808.P2195482635479427621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047267 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365807 (f1 j).toNat = 1) n)

end

end A365808.P2195482635479427621

namespace A365808

/-- `filter[A047267(n+1), A365807(#)]` -/
def P2195482635479427621.Spec : Prop :=
  ∀ n, P2195482635479427621.a n = A365808 (n + 1)

end A365808

/-! ## A365808.P8391934482936363073

`filter[A004761(n+1), A365807(#)]`
-/

namespace A365808.P8391934482936363073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004761 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365807 (f1 j).toNat = 1) n)

end

end A365808.P8391934482936363073

namespace A365808

/-- `filter[A004761(n+1), A365807(#)]` -/
def P8391934482936363073.Spec : Prop :=
  ∀ n, P8391934482936363073.a n = A365808 (n + 1)

end A365808

/-! ## A365808.P17151792201355274872

`filter[A340615(n), A365807(#)]`
-/

namespace A365808.P17151792201355274872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340615 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365807 (f1 j).toNat = 1) n)

end

end A365808.P17151792201355274872

namespace A365808

/-- `filter[A340615(n), A365807(#)]` -/
def P17151792201355274872.Spec : Prop :=
  ∀ n, P17151792201355274872.a n = A365808 (n + 1)

end A365808

/-! ## A365808.P17649551885750536969

`filter[A083028(n+1), A365807(#)]`
-/

namespace A365808.P17649551885750536969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083028 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365807 (f1 j).toNat = 1) n)

end

end A365808.P17649551885750536969

namespace A365808

/-- `filter[A083028(n+1), A365807(#)]` -/
def P17649551885750536969.Spec : Prop :=
  ∀ n, P17649551885750536969.a n = A365808 (n + 1)

end A365808

/-! ## A365808.P1236251722868860697

`filter[A072756(n), A365807(#)]`
-/

namespace A365808.P1236251722868860697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072756 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365807 (f1 j).toNat = 1) n)

end

end A365808.P1236251722868860697

namespace A365808

/-- `filter[A072756(n), A365807(#)]` -/
def P1236251722868860697.Spec : Prop :=
  ∀ n, P1236251722868860697.a n = A365808 (n + 1)

end A365808

/-! ## A365808.P7598835620690933870

`A047262(A385890(n+1))`
-/

namespace A365808.P7598835620690933870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047262 (A385890 (n + 1)).toNat

end

end A365808.P7598835620690933870

namespace A365808

/-- `A047262(A385890(n+1))` -/
def P7598835620690933870.Spec : Prop :=
  ∀ n, P7598835620690933870.a n = A365808 (n + 1)

end A365808

/-! ## A365808.P1405791565605656988

`filter[A007494(n), A365807(#)]`
-/

namespace A365808.P1405791565605656988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365807 (f1 j).toNat = 1) n)

end

end A365808.P1405791565605656988

namespace A365808

/-- `filter[A007494(n), A365807(#)]` -/
def P1405791565605656988.Spec : Prop :=
  ∀ n, P1405791565605656988.a n = A365808 (n + 1)

end A365808

/-! ## A365808.P11304993881424366748

`filter[A028966(n), A365807(#)]`
-/

namespace A365808.P11304993881424366748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028966 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365807 (f1 j).toNat = 1) n)

end

end A365808.P11304993881424366748

namespace A365808

/-- `filter[A028966(n), A365807(#)]` -/
def P11304993881424366748.Spec : Prop :=
  ∀ n, P11304993881424366748.a n = A365808 (n + 1)

end A365808

/-! ## A365808.P1951220265081121483

`filter[A107750(n), A365807(#)]`
-/

namespace A365808.P1951220265081121483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107750 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365807 (f1 j).toNat = 1) n)

end

end A365808.P1951220265081121483

namespace A365808

/-- `filter[A107750(n), A365807(#)]` -/
def P1951220265081121483.Spec : Prop :=
  ∀ n, P1951220265081121483.a n = A365808 (n + 1)

end A365808

/-! ## A365808.P3090236681612171933

`filter[A342131(n), A365807(#)]`
-/

namespace A365808.P3090236681612171933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342131 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365807 (f1 j).toNat = 1) n)

end

end A365808.P3090236681612171933

namespace A365808

/-- `filter[A342131(n), A365807(#)]` -/
def P3090236681612171933.Spec : Prop :=
  ∀ n, P3090236681612171933.a n = A365808 (n + 1)

end A365808

/-! ## A365808.P6444264154862548748

`filter[A045751(n+1), A365807(#)]`
-/

namespace A365808.P6444264154862548748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045751 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365807 (f1 j).toNat = 1) n)

end

end A365808.P6444264154862548748

namespace A365808

/-- `filter[A045751(n+1), A365807(#)]` -/
def P6444264154862548748.Spec : Prop :=
  ∀ n, P6444264154862548748.a n = A365808 (n + 1)

end A365808

/-! ## A365808.P1127987792395478174

`filter[A047262(n+1), A365807(#)]`
-/

namespace A365808.P1127987792395478174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047262 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365807 (f1 j).toNat = 1) n)

end

end A365808.P1127987792395478174

namespace A365808

/-- `filter[A047262(n+1), A365807(#)]` -/
def P1127987792395478174.Spec : Prop :=
  ∀ n, P1127987792395478174.a n = A365808 (n + 1)

end A365808

/-! ## A365808.P12050645556082058805

`filter[A047269(n+1), A365807(#)]`
-/

namespace A365808.P12050645556082058805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047269 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365807 (f1 j).toNat = 1) n)

end

end A365808.P12050645556082058805

namespace A365808

/-- `filter[A047269(n+1), A365807(#)]` -/
def P12050645556082058805.Spec : Prop :=
  ∀ n, P12050645556082058805.a n = A365808 (n + 1)

end A365808

/-! ## A365808.P7041539669137680612

`filter[A153275(n+1), A365807(#)]`
-/

namespace A365808.P7041539669137680612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153275 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365807 (f1 j).toNat = 1) n)

end

end A365808.P7041539669137680612

namespace A365808

/-- `filter[A153275(n+1), A365807(#)]` -/
def P7041539669137680612.Spec : Prop :=
  ∀ n, P7041539669137680612.a n = A365808 (n + 1)

end A365808

/-! ## A365808.P14986352109898744514

`filter[A155941(n+1), A365807(#)]`
-/

namespace A365808.P14986352109898744514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155941 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365807 (f1 j).toNat = 1) n)

end

end A365808.P14986352109898744514

namespace A365808

/-- `filter[A155941(n+1), A365807(#)]` -/
def P14986352109898744514.Spec : Prop :=
  ∀ n, P14986352109898744514.a n = A365808 (n + 1)

end A365808

/-!
# A365809: Odd numbers k such that A163511(k) is a square.

The programs for A365809, the canonical program `A365809.P6078602443651269915` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365809 has offset 1).

The definition of A365809 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A365809.P16183385986709465685

`6*A052499(n)-1`
-/

namespace A365809.P16183385986709465685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A052499 n - 1

end

end A365809.P16183385986709465685

namespace A365809

/-- `6*A052499(n)-1` -/
def P16183385986709465685.Spec : Prop :=
  ∀ n, P16183385986709465685.a n = A365809 (n + 1)

end A365809

/-! ## A365809.P11388000589114857001

`2+3*A247648(n+1)`
-/

namespace A365809.P11388000589114857001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + 3 * A247648 (n + 1)

end

end A365809.P11388000589114857001

namespace A365809

/-- `2+3*A247648(n+1)` -/
def P11388000589114857001.Spec : Prop :=
  ∀ n, P11388000589114857001.a n = A365809 (n + 1)

end A365809

/-! ## A365809.P4253530374650761371

`5+6*A003754(n+1)`
-/

namespace A365809.P4253530374650761371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 + 6 * A003754 (n + 1)

end

end A365809.P4253530374650761371

namespace A365809

/-- `5+6*A003754(n+1)` -/
def P4253530374650761371.Spec : Prop :=
  ∀ n, P4253530374650761371.a n = A365809 (n + 1)

end A365809

/-! ## A365809.P5859907627331417176

`A380358(n+1)+A052499(n)+A052499(n)`
-/

namespace A365809.P5859907627331417176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380358 (n + 1) + A052499 n + A052499 n

end

end A365809.P5859907627331417176

namespace A365809

/-- `A380358(n+1)+A052499(n)+A052499(n)` -/
def P5859907627331417176.Spec : Prop :=
  ∀ n, P5859907627331417176.a n = A365809 (n + 1)

end A365809

/-! ## A365809.P6078602443651269915

`2*A365808(n+2)+1`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A365809

/-- `2*A365808(n+2)+1` -/
def P6078602443651269915.Spec : Prop :=
  ∀ n, P6078602443651269915.a n = A365809 (n + 1)

theorem P6078602443651269915.correct : P6078602443651269915.Spec := by
  intro n
  simp only [A365809, Nat.add_sub_cancel]

end A365809

/-! ## A365809.P10086958522148319374

`A380358(n+1)+A365808(n+2)-A003754(n+1)`
-/

namespace A365809.P10086958522148319374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380358 (n + 1) + (A365808 (n + 2) - A003754 (n + 1))

end

end A365809.P10086958522148319374

namespace A365809

/-- `A380358(n+1)+A365808(n+2)-A003754(n+1)` -/
def P10086958522148319374.Spec : Prop :=
  ∀ n, P10086958522148319374.a n = A365809 (n + 1)

end A365809

/-! ## A365809.P1816904694156371112

`A365808(A099267(n+2))`
-/

namespace A365809.P1816904694156371112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365808 (A099267 (n + 2)).toNat

end

end A365809.P1816904694156371112

namespace A365809

/-- `A365808(A099267(n+2))` -/
def P1816904694156371112.Spec : Prop :=
  ∀ n, P1816904694156371112.a n = A365809 (n + 1)

end A365809

/-! ## A365809.P13472330222452641357

`filter[A365808(n+2), A355450(#)]`
-/

namespace A365809.P13472330222452641357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365808 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355450 (f1 j).toNat = 1) n)

end

end A365809.P13472330222452641357

namespace A365809

/-- `filter[A365808(n+2), A355450(#)]` -/
def P13472330222452641357.Spec : Prop :=
  ∀ n, P13472330222452641357.a n = A365809 (n + 1)

end A365809

/-! ## A365809.P17365552160654086324

`filter[A365808(n+2), A373156(#)]`
-/

namespace A365809.P17365552160654086324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365808 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373156 (f1 j).toNat = 1) n)

end

end A365809.P17365552160654086324

namespace A365809

/-- `filter[A365808(n+2), A373156(#)]` -/
def P17365552160654086324.Spec : Prop :=
  ∀ n, P17365552160654086324.a n = A365809 (n + 1)

end A365809

/-! ## A365809.P81899222738622642

`filter[A365808(n+2), A374134(#)]`
-/

namespace A365809.P81899222738622642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365808 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374134 (f1 j).toNat = 1) n)

end

end A365809.P81899222738622642

namespace A365809

/-- `filter[A365808(n+2), A374134(#)]` -/
def P81899222738622642.Spec : Prop :=
  ∀ n, P81899222738622642.a n = A365809 (n + 1)

end A365809

/-! ## A365809.P16692571151521595791

`filter[A365808(n+2), A379952(#)]`
-/

namespace A365809.P16692571151521595791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365808 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379952 (f1 j).toNat = 1) n)

end

end A365809.P16692571151521595791

namespace A365809

/-- `filter[A365808(n+2), A379952(#)]` -/
def P16692571151521595791.Spec : Prop :=
  ∀ n, P16692571151521595791.a n = A365809 (n + 1)

end A365809

/-! ## A365809.P15116381437175149458

`filter[2*n+1, A365807(#)]`
-/

namespace A365809.P15116381437175149458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365807 (f1 j) = 1) n)

end

end A365809.P15116381437175149458

namespace A365809

/-- `filter[2*n+1, A365807(#)]` -/
def P15116381437175149458.Spec : Prop :=
  ∀ n, (P15116381437175149458.a n : ℤ) = A365809 (n + 1)

end A365809

/-! ## A365809.P2077231452319096770

`filter[A365808(n+1), A354354(#)]`
-/

namespace A365809.P2077231452319096770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365808 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354354 (f1 j).toNat = 1) n)

end

end A365809.P2077231452319096770

namespace A365809

/-- `filter[A365808(n+1), A354354(#)]` -/
def P2077231452319096770.Spec : Prop :=
  ∀ n, P2077231452319096770.a n = A365809 (n + 1)

end A365809

/-! ## A365809.P7189708322746730055

`filter[A365808(n+2), A039982(#)]`
-/

namespace A365809.P7189708322746730055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365808 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A039982 (f1 j).toNat = 1) n)

end

end A365809.P7189708322746730055

namespace A365809

/-- `filter[A365808(n+2), A039982(#)]` -/
def P7189708322746730055.Spec : Prop :=
  ∀ n, P7189708322746730055.a n = A365809 (n + 1)

end A365809

/-! ## A365809.P9060484152181150868

`filter[A365808(n+2), A093719(#)]`
-/

namespace A365809.P9060484152181150868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365808 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A093719 (f1 j).toNat = 1) n)

end

end A365809.P9060484152181150868

namespace A365809

/-- `filter[A365808(n+2), A093719(#)]` -/
def P9060484152181150868.Spec : Prop :=
  ∀ n, P9060484152181150868.a n = A365809 (n + 1)

end A365809

/-! ## A365809.P5746686474041467083

`filter[A365808(n+2), A320106(#)]`
-/

namespace A365809.P5746686474041467083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365808 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A320106 (f1 j).toNat = 1) n)

end

end A365809.P5746686474041467083

namespace A365809

/-- `filter[A365808(n+2), A320106(#)]` -/
def P5746686474041467083.Spec : Prop :=
  ∀ n, P5746686474041467083.a n = A365809 (n + 1)

end A365809

/-! ## A365809.P7246642889123586680

`filter[A365808(n+2), A323158(#)]`
-/

namespace A365809.P7246642889123586680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365808 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323158 (f1 j).toNat = 1) n)

end

end A365809.P7246642889123586680

namespace A365809

/-- `filter[A365808(n+2), A323158(#)]` -/
def P7246642889123586680.Spec : Prop :=
  ∀ n, P7246642889123586680.a n = A365809 (n + 1)

end A365809

/-! ## A365809.P6780652496464233469

`filter[A365808(n+2), A324908(#)]`
-/

namespace A365809.P6780652496464233469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365808 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A324908 (f1 j).toNat = 1) n)

end

end A365809.P6780652496464233469

namespace A365809

/-- `filter[A365808(n+2), A324908(#)]` -/
def P6780652496464233469.Spec : Prop :=
  ∀ n, P6780652496464233469.a n = A365809 (n + 1)

end A365809

/-! ## A365809.P12042218186110751904

`filter[A365808(n+2), A369653(#)]`
-/

namespace A365809.P12042218186110751904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365808 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369653 (f1 j).toNat = 1) n)

end

end A365809.P12042218186110751904

namespace A365809

/-- `filter[A365808(n+2), A369653(#)]` -/
def P12042218186110751904.Spec : Prop :=
  ∀ n, P12042218186110751904.a n = A365809 (n + 1)

end A365809

/-! ## A365809.P6805830167535629703

`eq[0, A309894(n+2)]`
-/

namespace A365809.P6805830167535629703
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309894 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A365809.P6805830167535629703

namespace A365809

/-- `eq[0, A309894(n+2)]` -/
def P6805830167535629703.Spec : Prop :=
  ∀ n, (P6805830167535629703.a n : ℤ) = A365809 (n + 1)

end A365809

/-!
# A365810: Squarefree numbers ordered factorization-wise by Blue code: a(n) = A019565(A193231(n)).

The programs for A365810, there is no canonical definition to state claims against.
-/

/-! ## A365810.P11802022765436061462

`A019565(A193231(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A365810.P11802022765436061462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 (A193231 n).toNat

end

end A365810.P11802022765436061462

/-! ## A365810.P14245044435959005062

`A334205(A019565(n))`
-/

namespace A365810.P14245044435959005062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334205 (A019565 n).toNat

end

end A365810.P14245044435959005062

/-! ## A365810.P17653394109752220640

`A302033(A234613(n))`
-/

namespace A365810.P17653394109752220640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302033 (A234613 n).toNat

end

end A365810.P17653394109752220640

/-! ## A365810.P10901687223212446608

`A284003(A234612(n))`
-/

namespace A365810.P10901687223212446608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284003 (A234612 n).toNat

end

end A365810.P10901687223212446608

/-! ## A365810.P11794695126589369484

`A332462(A366263(n))`
-/

namespace A365810.P11794695126589369484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332462 (A366263 n).toNat

end

end A365810.P11794695126589369484

/-! ## A365810.P9602696441836181301

`A303778(A303776(A193231(A303776(A303775(n)))))`
-/

namespace A365810.P9602696441836181301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303778 (A303776 (A193231 (A303776 (A303775 n).toNat).toNat).toNat).toNat

end

end A365810.P9602696441836181301

/-!
# A365813: Numbers which form a prime by appending a 3-digit number and form no primes by appending 1 digit or 2 digits.

The programs for A365813, there is no canonical definition to state claims against.
-/

/-! ## A365813.P3508757611828008700

`∩[A091089(n+1), A181098(n+1)]`
-/

namespace A365813.P3508757611828008700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091089 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181098 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365813.P3508757611828008700

/-!
# A365816: G.f. A(x) satisfies: A(x) = x * (1 + A(x))^3 / (1 - 3 * A(x)).

The programs for A365816, there is no canonical definition to state claims against.
-/

/-! ## A365816.P5153490492170769700

`A275495(A052698(n)+1)`
-/

namespace A365816.P5153490492170769700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275495 (A052698 n + 1).toNat

end

end A365816.P5153490492170769700

/-!
# A365817: G.f. A(x) satisfies: A(x) = x * (1 + A(x))^3 / (1 - 4 * A(x)).

The programs for A365817, there is no canonical definition to state claims against.
-/

/-! ## A365817.P9904484723223834267

`A050292(A001813(n)-1)`
-/

namespace A365817.P9904484723223834267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050292 (A001813 n - 1).toNat

end

end A365817.P9904484723223834267

/-!
# A365818: G.f. A(x) satisfies: A(x) = x * (1 + A(x))^3 / (1 - 5 * A(x)).

The programs for A365818, there is no canonical definition to state claims against.
-/

/-! ## A365818.P16097449560444317308

`A235486(A100886(n²))`
-/

namespace A365818.P16097449560444317308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235486 (A100886 (n ^ 2)).toNat

end

end A365818.P16097449560444317308

/-!
# A365820: Numbers with three or more digits such that every three consecutive digits are a nonzero square.

The programs for A365820, there is no canonical definition to state claims against.
-/

/-! ## A365820.P8820040885172773885

`A120327((n+10)²)`
-/

namespace A365820.P8820040885172773885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120327 ((n + 10) ^ 2)

end

end A365820.P8820040885172773885

/-! ## A365820.P5253334239381825877

`A257022((n+10)²)`
-/

namespace A365820.P5253334239381825877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257022 ((n + 10) ^ 2)

end

end A365820.P5253334239381825877

/-! ## A365820.P9699786230673925981

`A256791((n+10)^2)`
-/

namespace A365820.P9699786230673925981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256791 ((n + 10) ^ 2)

end

end A365820.P9699786230673925981

/-! ## A365820.P2849492681446847488

`A233583(1+(10+n)²)`
-/

namespace A365820.P2849492681446847488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (1 + (10 + n) ^ 2)

end

end A365820.P2849492681446847488

/-! ## A365820.P9840629447899912450

`record[(9+A372196(n+1))²]`
-/

namespace A365820.P9840629447899912450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (9 + A372196 (n + 1)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A365820.P9840629447899912450

/-!
# A365821: Total number of partitions of [n-s] whose block minima sum to s, summed over all s.

The programs for A365821, there is no canonical definition to state claims against.
-/

/-! ## A365821.P17594199019837343416

`A001190(A351870(n)+A134824(n+1))`
-/

namespace A365821.P17594199019837343416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001190 (A351870 n + A134824 (n + 1)).toNat

end

end A365821.P17594199019837343416

/-!
# A365822: List the positive integers but erase commas between terms if the digits just before and just after the comma have the same parity.

The programs for A365822, there is no canonical definition to state claims against.
-/

/-! ## A365822.P139257239245310721

`A070594(A087027(n+1))`
-/

namespace A365822.P139257239245310721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070594 (A087027 (n + 1)).toNat

end

end A365822.P139257239245310721

/-! ## A365822.P4135263693787086980

`A391854(A061805(n+2))`
-/

namespace A365822.P4135263693787086980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391854 (A061805 (n + 2)).toNat

end

end A365822.P4135263693787086980

/-! ## A365822.P4419527619869363995

`A333126(A191872(n+2))`
-/

namespace A365822.P4419527619869363995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333126 (A191872 (n + 2)).toNat

end

end A365822.P4419527619869363995

/-! ## A365822.P17457328950898926953

`A307498(A133377(n+3))`
-/

namespace A365822.P17457328950898926953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307498 (A133377 (n + 3)).toNat

end

end A365822.P17457328950898926953

/-! ## A365822.P17993650067630769538

`A259974(A287020(n))+n`
-/

namespace A365822.P17993650067630769538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259974 (A287020 n).toNat + (n : ℤ)

end

end A365822.P17993650067630769538

/-!
# A365823: Decimal expansion of 2*(2 + sqrt(2)).

The programs for A365823, there is no canonical definition to state claims against.
-/

/-! ## A365823.P2090637158489061175

`floor(1/log(n+2))+9-A157259(n)`
-/

namespace A365823.P2090637158489061175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / Real.log (n + 2 : ℝ)⌋ + (9 - A157259 (n + 1))

end

end A365823.P2090637158489061175

/-! ## A365823.P2914178272291763581

`A090488(n)+A000038(n)`
-/

namespace A365823.P2914178272291763581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090488 (n + 1) + A000038 n

end

end A365823.P2914178272291763581

/-! ## A365823.P16568720023983611480

`A156035(n)+A000007(n)`
-/

namespace A365823.P16568720023983611480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156035 (n + 1) + A000007 n

end

end A365823.P16568720023983611480

/-! ## A365823.P16980759430384100011

`or(A010466(n), A090488(n))`
-/

namespace A365823.P16980759430384100011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A010466 (n + 1)) (A090488 (n + 1))

end

end A365823.P16980759430384100011

/-! ## A365823.P83281923354962124

`A010466(n)+A000038(n)²`
-/

namespace A365823.P83281923354962124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010466 (n + 1) + A000038 n ^ 2

end

end A365823.P83281923354962124

/-! ## A365823.P8711874775644474230

`A156035(n)+char[A004935(n)]`
-/

namespace A365823.P8711874775644474230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004935 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156035 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A365823.P8711874775644474230

/-! ## A365823.P13191046049508835838

`A156035(n)+2-A040000(n)`
-/

namespace A365823.P13191046049508835838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156035 (n + 1) + (2 - A040000 n)

end

end A365823.P13191046049508835838

/-! ## A365823.P17914554316437147628

`A090488(n)+2*A000007(n)`
-/

namespace A365823.P17914554316437147628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090488 (n + 1) + 2 * A000007 n

end

end A365823.P17914554316437147628

/-! ## A365823.P11948760804093504860

`A156035(n)+A000038(n)/2`
-/

namespace A365823.P11948760804093504860
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A156035 (n + 1) : ℚ) + (A000038 n : ℚ) / 2

end

end A365823.P11948760804093504860

/-! ## A365823.P13500653872164517763

`2*A156035(n)-A090488(n)`
-/

namespace A365823.P13500653872164517763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A156035 (n + 1) - A090488 (n + 1)

end

end A365823.P13500653872164517763

/-! ## A365823.P6555612259301801411

`A209229(2*n+1)+A156035(n)`
-/

namespace A365823.P6555612259301801411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209229 (2 * n + 1) + A156035 (n + 1)

end

end A365823.P6555612259301801411

/-! ## A365823.P6105964048641663857

`A090488(n)+C(2, A000203(n+1))`
-/

namespace A365823.P6105964048641663857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090488 (n + 1) + (Nat.choose 2 (A000203 (n + 1)).toNat : ℤ)

end

end A365823.P6105964048641663857

/-! ## A365823.P15294785414174207910

`A090488(n)+C(2, A124508(n+1))`
-/

namespace A365823.P15294785414174207910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090488 (n + 1) + (Nat.choose 2 (A124508 (n + 1)).toNat : ℤ)

end

end A365823.P15294785414174207910

/-! ## A365823.P2693759724294257840

`A090488(n)+C(2, A134869(n+1))`
-/

namespace A365823.P2693759724294257840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090488 (n + 1) + (Nat.choose 2 (A134869 (n + 1)).toNat : ℤ)

end

end A365823.P2693759724294257840

/-! ## A365823.P15120424283676914417

`A156035(n)+A008683(A008574(n))`
-/

namespace A365823.P15120424283676914417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156035 (n + 1) + A008683 (A008574 n).toNat

end

end A365823.P15120424283676914417

/-! ## A365823.P11472271110985139329

`A010466(n)-A210067(n+1)*A210067(n)`
-/

namespace A365823.P11472271110985139329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010466 (n + 1) - A210067 (n + 1) * A210067 n

end

end A365823.P11472271110985139329

/-! ## A365823.P16830217925328211279

`A000034(A124508(n+1))*A086178(n)`
-/

namespace A365823.P16830217925328211279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A124508 (n + 1)).toNat * A086178 (n + 1)

end

end A365823.P16830217925328211279

/-! ## A365823.P4023162866433759447

`or(A000038(n²), A090488(n))`
-/

namespace A365823.P4023162866433759447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000038 (n ^ 2)) (A090488 (n + 1))

end

end A365823.P4023162866433759447

/-!
# A365824: a(n) = a(n-1) + 5*a(n-2), for n >= 0, with a(0) = 1 and a(1) = 0.

The programs for A365824, the canonical program `A365824.P7791578248549038231` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365824 has offset 0).

The definition of A365824 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+5*a(n-2)` (program `A365824.P7791578248549038231`, by `A365824.P7791578248549038231.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A365824.P4118672551961679605

`ogf((1-x)/(1-x-5x^2))`
-/

namespace A365824.P4118672551961679605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -1, -5] n

end

end A365824.P4118672551961679605

namespace A365824

/-- `ogf((1-x)/(1-x-5x^2))` -/
def P4118672551961679605.Spec : Prop :=
  ∀ n, P4118672551961679605.a n = A365824 n

/-- Found by the tactic `generating_function`. -/
theorem P4118672551961679605.correct : P4118672551961679605.Spec := by
  sequence_tactic Tactics.generating_function [A365824] [A365824.P4118672551961679605.a, A365824.P7791578248549038231.a] [] {numerator := [1, -1], denominator := [1, -1, -5], expansion := "program", seeds := 2, shifts := [1, 2], features := []}

end A365824

/-! ## A365824.P7791578248549038231

`a(n-1)+5*a(n-2)` with `a(0)=1, a(1)=0`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A365824

/-- `a(n-1)+5*a(n-2)` -/
def P7791578248549038231.Spec : Prop :=
  ∀ n, (P7791578248549038231.a n : ℤ) = A365824 n

theorem P7791578248549038231.correct : P7791578248549038231.Spec := by
  intro n
  simp only [A365824]

end A365824

/-! ## A365824.P16364828599612361261

`5-(5*(1-a(n-2))-a(n-1))` with `a(0)=1, a(1)=0`
-/

namespace A365824.P16364828599612361261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  5 - (5 * (1 - a (n - 2)) - a (n - 1))

end

end A365824.P16364828599612361261

namespace A365824

/-- `5-(5*(1-a(n-2))-a(n-1))` -/
def P16364828599612361261.Spec : Prop :=
  ∀ n, P16364828599612361261.a n = A365824 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16364828599612361261.correct : P16364828599612361261.Spec := by
  sequence_tactic Tactics.keepers_merged [A365824] [A365824.P16364828599612361261.a, A365824.P7791578248549038231.a] []

end A365824

/-! ## A365824.P4743468850026806033

`A189732(n)-a(n-1)` with `a(0)=1`
-/

namespace A365824.P4743468850026806033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A189732 n - a (n - 1)

end

end A365824.P4743468850026806033

namespace A365824

/-- `A189732(n)-a(n-1)` -/
def P4743468850026806033.Spec : Prop :=
  ∀ n, P4743468850026806033.a n = A365824 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4743468850026806033.correct : P4743468850026806033.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A365824] [A365824.P4743468850026806033.a, A365824.P7791578248549038231.a] [A189732, A189732.P11948807372699072561.a]

end A365824

/-! ## A365824.P1024560297087234475

`∑{#}[n, (-1)^(n-#)*C(n, #)*A134927(#)]`
-/

namespace A365824.P1024560297087234475
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A134927 k : ℚ)

end

end A365824.P1024560297087234475

namespace A365824

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A134927(#)]` -/
def P1024560297087234475.Spec : Prop :=
  ∀ n, P1024560297087234475.a n = (A365824 n : ℚ)

end A365824

/-!
# A365825: Number of integer partitions of n that are not of length 2 and do not contain n/2.

The programs for A365825, there is no canonical definition to state claims against.
-/

/-! ## A365825.P11958954645592445670

`A086543(n)+1-ceil(n/2)`
-/

namespace A365825.P11958954645592445670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086543 n + 1 - ⌈(n : ℚ) / 2⌉

end

end A365825.P11958954645592445670

/-! ## A365825.P10149564597785691372

`A086543(n)-(n-A008619(n))`
-/

namespace A365825.P10149564597785691372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086543 n - ((n : ℤ) - A008619 n)

end

end A365825.P10149564597785691372

/-! ## A365825.P18022660642867628459

`abs(A086543(n)-A110654(n))+1`
-/

namespace A365825.P18022660642867628459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A086543 n - A110654 n| + 1

end

end A365825.P18022660642867628459

/-! ## A365825.P11073521988249852572

`A058984(n)-A000065(A142150(n))`
-/

namespace A365825.P11073521988249852572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058984 n - A000065 (A142150 n).toNat

end

end A365825.P11073521988249852572

/-! ## A365825.P2812600135458933064

`A365827(n)+A006477(n)`
-/

namespace A365825.P2812600135458933064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365827 n + A006477 n

end

end A365825.P2812600135458933064

/-! ## A365825.P7371960938933779756

`A000041(n)-A238628(A028310(n))`
-/

namespace A365825.P7371960938933779756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A238628 (A028310 n).toNat

end

end A365825.P7371960938933779756

/-!
# A365826: Number of strict integer partitions of n that are not of length 2 and do not contain n/2.

The programs for A365826, there is no canonical definition to state claims against.
-/

/-! ## A365826.P18305731862151331728

`A000009(n)-A365659(n)`
-/

namespace A365826.P18305731862151331728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n - A365659 n

end

end A365826.P18305731862151331728

/-! ## A365826.P12394770183460140327

`A365661(A000217(n))-A365659(n)`
-/

namespace A365826.P12394770183460140327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365661 (A000217 n).toNat - A365659 n

end

end A365826.P12394770183460140327

/-!
# A365827: Number of strict integer partitions of n whose length is not 2.

The programs for A365827, there is no canonical definition to state claims against.
-/

/-! ## A365827.P6525274989116206867

`floor(A052839(n)-n/2)`
-/

namespace A365827.P6525274989116206867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A052839 n : ℚ) - (n : ℚ) / 2⌋

end

end A365827.P6525274989116206867

/-! ## A365827.P9658165731369699259

`A000009(n)-floor(abs(1-n)/2)`
-/

namespace A365827.P9658165731369699259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n - ⌊(|1 - (n : ℤ)| : ℚ) / 2⌋

end

end A365827.P9658165731369699259

/-! ## A365827.P1705177919075887636

`A052839(n+char[3])-∑[n%2]`
-/

namespace A365827.P1705177919075887636
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052839 (n + (if ∃ j, f1 j = n then 1 else 0)) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A365827.P1705177919075887636

/-! ## A365827.P13342881290131987671

`A111133(n)+1-floor(abs((1-n)/2))`
-/

namespace A365827.P13342881290131987671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111133 n + 1 - ⌊|(1 - (n : ℤ) : ℚ) / 2|⌋

end

end A365827.P13342881290131987671

/-! ## A365827.P8122049404389855928

`ceil(A333147(n)/2)-(round((1-n)/2)+n)+1`
-/

namespace A365827.P8122049404389855928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A333147 n : ℚ) / 2⌉ - (SequenceMachineLib.roundAway ((1 - (n : ℤ) : ℚ) / 2) + (n : ℤ)) + 1

end

end A365827.P8122049404389855928

/-! ## A365827.P9182083668475544372

`A052839(n)-A110654(n)`
-/

namespace A365827.P9182083668475544372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052839 n - A110654 n

end

end A365827.P9182083668475544372

/-! ## A365827.P9641790103109608018

`A000009(n)+1-A065033(n)`
-/

namespace A365827.P9641790103109608018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n + 1 - A065033 n

end

end A365827.P9641790103109608018

/-! ## A365827.P1185183885363175371

`A052839(n)+1-A080513(n)`
-/

namespace A365827.P1185183885363175371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052839 n + (1 - A080513 n)

end

end A365827.P1185183885363175371

/-! ## A365827.P6360917248103958277

`A111133(n)+2-A065033(n)`
-/

namespace A365827.P6360917248103958277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111133 n + (2 - A065033 n)

end

end A365827.P6360917248103958277

/-! ## A365827.P16373624951820775129

`A052839(n)-A002265(2*(n+1))`
-/

namespace A365827.P16373624951820775129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052839 n - A002265 (2 * (n + 1))

end

end A365827.P16373624951820775129

/-! ## A365827.P17357735557743901242

`A365825(n)-A006477(n)`
-/

namespace A365827.P17357735557743901242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365825 n - A006477 n

end

end A365827.P17357735557743901242

/-!
# A365828: Number of strict integer partitions of 2n not containing n.

The programs for A365828, there is no canonical definition to state claims against.
-/

/-! ## A365828.P16055043544782098675

`A000009(2*n)-A000009(n)+1`
-/

namespace A365828.P16055043544782098675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 (2 * n) - A000009 n + 1

end

end A365828.P16055043544782098675

/-! ## A365828.P7123995105965219882

`A035294(n)-A111133(n)`
-/

namespace A365828.P7123995105965219882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035294 n - A111133 n

end

end A365828.P7123995105965219882

/-! ## A365828.P12065677390926856911

`A035294(n)+1-A000009(n)`
-/

namespace A365828.P12065677390926856911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035294 n + (1 - A000009 n)

end

end A365828.P12065677390926856911

/-! ## A365828.P9384751603756444153

`A000009(2*n)-A111133(n)`
-/

namespace A365828.P9384751603756444153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 (2 * n) - A111133 n

end

end A365828.P9384751603756444153

/-! ## A365828.P5199830509167344240

`A081360(2*n)-A111133(n)`
-/

namespace A365828.P5199830509167344240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081360 (2 * n) - A111133 n

end

end A365828.P5199830509167344240

/-! ## A365828.P17195914367900401495

`A365826(2*n)+A140106(2*n+1)`
-/

namespace A365828.P17195914367900401495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365826 (2 * n) + A140106 (2 * n + 1)

end

end A365828.P17195914367900401495

/-!
# A365829: Squarefree non-semiprimes.

The programs for A365829, the canonical program `A365829.P2680897813873898775` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365829 has offset 1).

The definition of A365829 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4722 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A365829.P3794407320664201786

`eq[1, gcd(14, A074206(n)+4)]`
-/

namespace A365829.P3794407320664201786
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 14 (A074206 n + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A365829.P3794407320664201786

namespace A365829

/-- `eq[1, gcd(14, A074206(n)+4)]` -/
def P3794407320664201786.Spec : Prop :=
  ∀ n, (P3794407320664201786.a n : ℤ) = A365829 (n + 1)

end A365829

/-! ## A365829.P12665933876182430499

`filter[A319239(n+1), A008966(#)]`
-/

namespace A365829.P12665933876182430499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319239 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A365829.P12665933876182430499

namespace A365829

/-- `filter[A319239(n+1), A008966(#)]` -/
def P12665933876182430499.Spec : Prop :=
  ∀ n, P12665933876182430499.a n = A365829 (n + 1)

end A365829

/-! ## A365829.P5831250957083405397

`record[A007913(A319237(n+1))]`
-/

namespace A365829.P5831250957083405397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A319237 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A365829.P5831250957083405397

namespace A365829

/-- `record[A007913(A319237(n+1))]` -/
def P5831250957083405397.Spec : Prop :=
  ∀ n, P5831250957083405397.a n = A365829 (n + 1)

end A365829

/-! ## A365829.P10492403147080196199

`filter[A319237(n+1), A008966(#)]`
-/

namespace A365829.P10492403147080196199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319237 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A365829.P10492403147080196199

namespace A365829

/-- `filter[A319237(n+1), A008966(#)]` -/
def P10492403147080196199.Spec : Prop :=
  ∀ n, P10492403147080196199.a n = A365829 (n + 1)

end A365829

/-! ## A365829.P15487802881553966857

`record[A007913(A100959(n+1))]`
-/

namespace A365829.P15487802881553966857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A100959 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A365829.P15487802881553966857

namespace A365829

/-- `record[A007913(A100959(n+1))]` -/
def P15487802881553966857.Spec : Prop :=
  ∀ n, P15487802881553966857.a n = A365829 (n + 1)

end A365829

/-! ## A365829.P8481726834464309997

`record[A007947(A100959(1+n))]`
-/

namespace A365829.P8481726834464309997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A100959 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A365829.P8481726834464309997

namespace A365829

/-- `record[A007947(A100959(1+n))]` -/
def P8481726834464309997.Spec : Prop :=
  ∀ n, P8481726834464309997.a n = A365829 (n + 1)

end A365829

/-! ## A365829.P3822881809717236826

`filter[A100959(n+1), A005361(#)]`
-/

namespace A365829.P3822881809717236826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100959 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005361 (f1 j).toNat = 1) n)

end

end A365829.P3822881809717236826

namespace A365829

/-- `filter[A100959(n+1), A005361(#)]` -/
def P3822881809717236826.Spec : Prop :=
  ∀ n, P3822881809717236826.a n = A365829 (n + 1)

end A365829

/-! ## A365829.P10687655557538124822

`filter[A100959(1+n), A008966(#)]`
-/

namespace A365829.P10687655557538124822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100959 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A365829.P10687655557538124822

namespace A365829

/-- `filter[A100959(1+n), A008966(#)]` -/
def P10687655557538124822.Spec : Prop :=
  ∀ n, P10687655557538124822.a n = A365829 (n + 1)

end A365829

/-! ## A365829.P1307426574395165510

`∩[A005117(n+1), A100959(n+1)]`
-/

namespace A365829.P1307426574395165510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100959 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365829.P1307426574395165510

namespace A365829

/-- `∩[A005117(n+1), A100959(n+1)]` -/
def P1307426574395165510.Spec : Prop :=
  ∀ n, (P1307426574395165510.a n : ℤ) = A365829 (n + 1)

end A365829

/-! ## A365829.P6000018593371663677

`filter[A210994(n+1), A008966(#)]`
-/

namespace A365829.P6000018593371663677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210994 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A365829.P6000018593371663677

namespace A365829

/-- `filter[A210994(n+1), A008966(#)]` -/
def P6000018593371663677.Spec : Prop :=
  ∀ n, P6000018593371663677.a n = A365829 (n + 1)

end A365829

/-! ## A365829.P2680897813873898775

`record[A007913(A246716(n+1))]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A365829

/-- `record[A007913(A246716(n+1))]` -/
def P2680897813873898775.Spec : Prop :=
  ∀ n, P2680897813873898775.a n = A365829 (n + 1)

theorem P2680897813873898775.correct : P2680897813873898775.Spec := by
  intro n
  simp only [A365829, Nat.add_sub_cancel]

end A365829

/-! ## A365829.P17657335829378006277

`filter[A246716(n+1), A008966(#)]`
-/

namespace A365829.P17657335829378006277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246716 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A365829.P17657335829378006277

namespace A365829

/-- `filter[A246716(n+1), A008966(#)]` -/
def P17657335829378006277.Spec : Prop :=
  ∀ n, P17657335829378006277.a n = A365829 (n + 1)

end A365829

/-! ## A365829.P3688432029289572941

`filter[A100959(n+1), A003557(#)]`
-/

namespace A365829.P3688432029289572941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100959 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A003557 (f1 j).toNat = 1) n)

end

end A365829.P3688432029289572941

namespace A365829

/-- `filter[A100959(n+1), A003557(#)]` -/
def P3688432029289572941.Spec : Prop :=
  ∀ n, P3688432029289572941.a n = A365829 (n + 1)

end A365829

/-! ## A365829.P1113507847675973593

`filter[A100959(n+1), A008479(#)]`
-/

namespace A365829.P1113507847675973593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100959 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008479 (f1 j).toNat = 1) n)

end

end A365829.P1113507847675973593

namespace A365829

/-- `filter[A100959(n+1), A008479(#)]` -/
def P1113507847675973593.Spec : Prop :=
  ∀ n, P1113507847675973593.a n = A365829 (n + 1)

end A365829

/-! ## A365829.P11840446655982219213

`filter[A100959(n+1), A091050(#)]`
-/

namespace A365829.P11840446655982219213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100959 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A091050 (f1 j).toNat = 1) n)

end

end A365829.P11840446655982219213

namespace A365829

/-- `filter[A100959(n+1), A091050(#)]` -/
def P11840446655982219213.Spec : Prop :=
  ∀ n, P11840446655982219213.a n = A365829 (n + 1)

end A365829

/-! ## A365829.P4451007975037244417

`record[A007913(n+1)-A174956(n+1)]`
-/

namespace A365829.P4451007975037244417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (n + 1) - A174956 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A365829.P4451007975037244417

namespace A365829

/-- `record[A007913(n+1)-A174956(n+1)]` -/
def P4451007975037244417.Spec : Prop :=
  ∀ n, P4451007975037244417.a n = A365829 (n + 1)

end A365829

/-! ## A365829.P14255605131636310362

`record[A007947(n+1)-A174956(n+1)]`
-/

namespace A365829.P14255605131636310362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1) - A174956 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A365829.P14255605131636310362

namespace A365829

/-- `record[A007947(n+1)-A174956(n+1)]` -/
def P14255605131636310362.Spec : Prop :=
  ∀ n, P14255605131636310362.a n = A365829 (n + 1)

end A365829

/-! ## A365829.P15531397217033125824

`record[lcm(A007947(n+1), A114592(n+1))]`
-/

namespace A365829.P15531397217033125824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A007947 (n + 1)) (A114592 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A365829.P15531397217033125824

namespace A365829

/-- `record[lcm(A007947(n+1), A114592(n+1))]` -/
def P15531397217033125824.Spec : Prop :=
  ∀ n, (P15531397217033125824.a n : ℤ) = A365829 (n + 1)

end A365829

/-! ## A365829.P18214990340930224078

`eq[1, A323170(A074206(n)+5)]`
-/

namespace A365829.P18214990340930224078
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323170 (A074206 n + 5).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A365829.P18214990340930224078

namespace A365829

/-- `eq[1, A323170(A074206(n)+5)]` -/
def P18214990340930224078.Spec : Prop :=
  ∀ n, (P18214990340930224078.a n : ℤ) = A365829 (n + 1)

end A365829

/-! ## A365829.P14457826455738543908

`filter[A215261(2*n+1), A008966(#)]`
-/

namespace A365829.P14457826455738543908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215261 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A365829.P14457826455738543908

namespace A365829

/-- `filter[A215261(2*n+1), A008966(#)]` -/
def P14457826455738543908.Spec : Prop :=
  ∀ n, P14457826455738543908.a n = A365829 (n + 1)

end A365829

/-!
# A365830: Heinz numbers of incomplete integer partitions, meaning not every number from 0 to A056239(n) is the sum of some submultiset.

The programs for A365830, there is no canonical definition to state claims against.
-/

/-! ## A365830.P12437704122948904034

`comp[A258118(n)-1]+1`
-/

namespace A365830.P12437704122948904034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258118 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A365830.P12437704122948904034

/-! ## A365830.P16239669033920291199

`comp[A325781(n+1)-1]+1`
-/

namespace A365830.P16239669033920291199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325781 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A365830.P16239669033920291199

/-! ## A365830.P8626540308731626540

`A325794(A325792(n+1))*A325798(n+1)`
-/

namespace A365830.P8626540308731626540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325794 (A325792 (n + 1)).toNat * A325798 (n + 1)

end

end A365830.P8626540308731626540

/-! ## A365830.P3702993032106291233

`A325798(n+1)%A002189(n)`
-/

namespace A365830.P3702993032106291233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A325798 (n + 1)) (A002189 n)

end

end A365830.P3702993032106291233

/-! ## A365830.P876118438971951831

`A325798(A325794(A325780(n+1))+n)`
-/

namespace A365830.P876118438971951831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325798 (A325794 (A325780 (n + 1)).toNat + (n : ℤ)).toNat

end

end A365830.P876118438971951831

/-! ## A365830.P32704022714818675

`A366128(A325780(n+1))+A325798(n+1)`
-/

namespace A365830.P32704022714818675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366128 (A325780 (n + 1)).toNat + A325798 (n + 1)

end

end A365830.P32704022714818675

/-!
# A365831: Number of incomplete strict integer partitions of n, meaning not every number from 0 to n is the sum of some submultiset.

The programs for A365831, there is no canonical definition to state claims against.
-/

/-! ## A365831.P18091323190429989363

`A000009(n)-A188431(n)`
-/

namespace A365831.P18091323190429989363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n - A188431 n

end

end A365831.P18091323190429989363

/-! ## A365831.P11178037242406656634

`∑[A087897(n)]-A188431(n)`
-/

namespace A365831.P11178037242406656634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087897 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A188431 n

end

end A365831.P11178037242406656634

/-! ## A365831.P14127365245270076010

`ceil(A333147(n)/2)-A188431(n)`
-/

namespace A365831.P14127365245270076010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A333147 n : ℚ) / 2⌉ - A188431 n

end

end A365831.P14127365245270076010

/-! ## A365831.P15336209287651180313

`A364916(A000217(n))-A188431(n)`
-/

namespace A365831.P15336209287651180313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364916 (A000217 n).toNat - A188431 n

end

end A365831.P15336209287651180313

/-! ## A365831.P361639095527635589

`A052839(n)-(A188431(n)+A057427(n))`
-/

namespace A365831.P361639095527635589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052839 n - (A188431 n + A057427 n)

end

end A365831.P361639095527635589

/-! ## A365831.P5602158579227033087

`A000009(n)-(A326021(n+1)-Δ[A326021(n+1)])`
-/

namespace A365831.P5602158579227033087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326021 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n - (A326021 (n + 1) - (f1 (n + 1) - f1 n))

end

end A365831.P5602158579227033087

/-! ## A365831.P3999934340171695383

`A367214(n)+A367215(n)-A188431(n)`
-/

namespace A365831.P3999934340171695383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367214 n + (A367215 n - A188431 n)

end

end A365831.P3999934340171695383

/-! ## A365831.P7257227041162141382

`A091602(A152947(n+1))-A188431(n)`
-/

namespace A365831.P7257227041162141382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091602 (A152947 (n + 1)).toNat - A188431 n

end

end A365831.P7257227041162141382

/-! ## A365831.P5270633677726800907

`A290216(A034856(n+1))-A188431(n)`
-/

namespace A365831.P5270633677726800907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290216 (A034856 (n + 1)).toNat - A188431 n

end

end A365831.P5270633677726800907

/-!
# A365832: Triangle read by rows where T(n,k) is the number of strict integer partitions of n with k distinct sums of nonempty subsets.

The programs for A365832, there is no canonical definition to state claims against.
-/

/-! ## A365832.P11897719285467530907

`A365545(∑[2*n]%comp[∑[n]])`
-/

namespace A365832.P11897719285467530907
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365545 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

end

end A365832.P11897719285467530907

/-! ## A365832.P1582673584379273624

`and(A181498(n+1), A335833(n+1))`
-/

namespace A365832.P1582673584379273624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A181498 (n + 1)) (A335833 (n + 1))

end

end A365832.P1582673584379273624

/-! ## A365832.P17438110477097119242

`and(A181498(n+1), A360985(n+1))`
-/

namespace A365832.P17438110477097119242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A181498 (n + 1)) (A360985 (n + 1))

end

end A365832.P17438110477097119242

/-! ## A365832.P11531951236869085287

`A078588(A161701(n))`
-/

namespace A365832.P11531951236869085287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078588 (A161701 n).toNat

end

end A365832.P11531951236869085287

/-! ## A365832.P13408662133159768272

`A082401(A164480(n))`
-/

namespace A365832.P13408662133159768272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082401 (A164480 n).toNat

end

end A365832.P13408662133159768272

/-!
# A365834: a(n) is the first number k with n prime divisors such that, if m is the next number with n prime divisors, k + m and k - m also have n prime divisors. In each case the divisors are counted with multiplicity.

The programs for A365834, there is no canonical definition to state claims against.
-/

/-! ## A365834.P15367922697116737436

`A321513(A279065(n)+A106349(n+1))`
-/

namespace A365834.P15367922697116737436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321513 (A279065 n + A106349 (n + 1)).toNat

end

end A365834.P15367922697116737436

/-!
# A365835: For each cell of a polyomino let b be the number of cells that are in the same row or in the same column (including itself). Cells beyond gaps do not count. a(n) is the sum of the b values of all cells of all free polyominoes with n cells.

The programs for A365835, there is no canonical definition to state claims against.
-/

/-! ## A365835.P2434778371576710791

`A344793(A138156(n+1))`
-/

namespace A365835.P2434778371576710791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344793 (A138156 (n + 1)).toNat

end

end A365835.P2434778371576710791

/-!
# A365836: a(1)=1; thereafter extend the sequence by appending its nonincreasing run transform, recompute the nonincreasing run transform, append it, and so on.

The programs for A365836, there is no canonical definition to state claims against.
-/

/-! ## A365836.P3001078977616569799

`A304092(A206701(n))`
-/

namespace A365836.P3001078977616569799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304092 (A206701 n).toNat

end

end A365836.P3001078977616569799

/-! ## A365836.P5935533755918721406

`A394352(A192232(n+1)+A000120(n))`
-/

namespace A365836.P5935533755918721406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394352 (A192232 (n + 1) + A000120 n).toNat

end

end A365836.P5935533755918721406

/-! ## A365836.P975491179898885567

`A079729(3*n+5)-A151669(A062113(n))`
-/

namespace A365836.P975491179898885567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079729 (3 * n + 5) - A151669 (A062113 n).toNat

end

end A365836.P975491179898885567

/-! ## A365836.P5875379602618822513

`A005678(C(A028310(2*n+1), A008648(n)))`
-/

namespace A365836.P5875379602618822513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005678 (Nat.choose (A028310 (2 * n + 1)).toNat (A008648 n).toNat)

end

end A365836.P5875379602618822513

/-! ## A365836.P635281852400752895

`A399382(A086364(2*n))+A037815(3*n+5)`
-/

namespace A365836.P635281852400752895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399382 (A086364 (2 * n)).toNat + A037815 (3 * n + 5)

end

end A365836.P635281852400752895

/-!
# A365837: Largest proper square divisor of n, for n >= 2; a(1) = 1.

The programs for A365837, there is no canonical definition to state claims against.
-/

/-! ## A365837.P10504816254615515733

`A008833(gcd(n+1, ∏{p}[n+1, (n+1)/#])*A106759(n+1))`
-/

namespace A365837.P10504816254615515733
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008833 ((Int.gcd (n + 1 : ℤ) (SequenceMachineLib.roundAway (∏ p ∈ Nat.primeFactors (f1 n), (n + 1 : ℚ) / (p : ℚ))) : ℤ) * A106759 (n + 1)).toNat

end

end A365837.P10504816254615515733

/-! ## A365837.P14513371677409568314

`gcd(A008833(n+1), A372651(n+1))`
-/

namespace A365837.P14513371677409568314
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A008833 (n + 1)) (A372651 (n + 1))

end

end A365837.P14513371677409568314

/-! ## A365837.P10412919841198646121

`A295665(A296204(A295666(A294895(n+1))))`
-/

namespace A365837.P10412919841198646121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295665 (A296204 (A295666 (A294895 (n + 1)).toNat).toNat).toNat

end

end A365837.P10412919841198646121

/-! ## A365837.P8039364579569817696

`gcd(A083730(n+1), A321468(n))`
-/

namespace A365837.P8039364579569817696
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A083730 (n + 1)) (A321468 n)

end

end A365837.P8039364579569817696

/-! ## A365837.P4364094705616256512

`A367931(A087652(n+1))`
-/

namespace A365837.P4364094705616256512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367931 (A087652 (n + 1)).toNat

end

end A365837.P4364094705616256512

/-!
# A365839: Expansion of (1/x) * Series_Reversion( x*(1-x)^3/(1+x)^2 ).

The programs for A365839, the canonical program `A365839.P10315884991650631216` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365839 has offset 0).

The definition of A365839 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365839.P10315884991650631216

`1/(n+1)*∑{#}[n, C(3*n+#+2, #)*C(2*(n+1), n-#)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A365839

/-- `1/(n+1)*∑{#}[n, C(3*n+#+2, #)*C(2*(n+1), n-#)]` -/
def P10315884991650631216.Spec : Prop :=
  ∀ n, P10315884991650631216.a n = (A365839 n : ℚ)

end A365839

/-!
# A365840: Expansion of (1/x) * Series_Reversion( x*(1-x)^4/(1+x)^2 ).

The programs for A365840, the canonical program `A365840.P12516168647479359392` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365840 has offset 0).

The definition of A365840 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365840.P12516168647479359392

`1/(n+1)*∑{#}[n, C(4*n+#+3, #)*C(2*(n+1), n-#)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A365840

/-- `1/(n+1)*∑{#}[n, C(4*n+#+3, #)*C(2*(n+1), n-#)]` -/
def P12516168647479359392.Spec : Prop :=
  ∀ n, P12516168647479359392.a n = (A365840 n : ℚ)

end A365840

/-!
# A365841: Expansion of (1/x) * Series_Reversion( x*(1-x)^5/(1+x)^2 ).

The programs for A365841, the canonical program `A365841.P6245463826204336014` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365841 has offset 0).

The definition of A365841 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365841.P6245463826204336014

`1/(n+1)*∑{#}[n, C(5*n+#+4, #)*C(2*(n+1), n-#)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A365841

/-- `1/(n+1)*∑{#}[n, C(5*n+#+4, #)*C(2*(n+1), n-#)]` -/
def P6245463826204336014.Spec : Prop :=
  ∀ n, P6245463826204336014.a n = (A365841 n : ℚ)

end A365841

/-!
# A365842: Expansion of (1/x) * Series_Reversion( x*(1-x)^2/(1+x)^3 ).

The programs for A365842, the canonical program `A365842.P12841169764405407898` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365842 has offset 0).

The definition of A365842 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365842.P12841169764405407898

`1/(n+1)*∑{#}[n, C(2*n+#+1, #)*C(3*(n+1), n-#)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A365842

/-- `1/(n+1)*∑{#}[n, C(2*n+#+1, #)*C(3*(n+1), n-#)]` -/
def P12841169764405407898.Spec : Prop :=
  ∀ n, P12841169764405407898.a n = (A365842 n : ℚ)

end A365842

/-! ## A365842.P14723999474405041218

`∑[A000309(n)*A008574(n)]`
-/

namespace A365842.P14723999474405041218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000309 n * A008574 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365842.P14723999474405041218

namespace A365842

/-- `∑[A000309(n)*A008574(n)]` -/
def P14723999474405041218.Spec : Prop :=
  ∀ n, P14723999474405041218.a n = A365842 n

end A365842

/-! ## A365842.P4064857461598242423

`A083691(2*n+1)/A299174(A000079(n))`
-/

namespace A365842.P4064857461598242423
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A083691 (2 * n + 1) : ℚ) / (A299174 (A000079 n).toNat : ℚ)

end

end A365842.P4064857461598242423

namespace A365842

/-- `A083691(2*n+1)/A299174(A000079(n))` -/
def P4064857461598242423.Spec : Prop :=
  ∀ n, P4064857461598242423.a n = (A365842 n : ℚ)

end A365842

/-!
# A365843: Expansion of (1/x) * Series_Reversion( x*(1-x)^3/(1+x)^3 ).

The programs for A365843, the canonical program `A365843.P5489413426881263665` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365843 has offset 0).

The definition of A365843 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365843.P5489413426881263665

`1/(n+1)*∑{#}[n, C(3*n+#+2, #)*C(3*(n+1), n-#)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A365843

/-- `1/(n+1)*∑{#}[n, C(3*n+#+2, #)*C(3*(n+1), n-#)]` -/
def P5489413426881263665.Spec : Prop :=
  ∀ n, P5489413426881263665.a n = (A365843 n : ℚ)

end A365843

/-! ## A365843.P8012830799438942771

`A378238(∑[5+abs(n-1)])`
-/

namespace A365843.P8012830799438942771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 + |(n : ℤ) - 1|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378238 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A365843.P8012830799438942771

namespace A365843

/-- `A378238(∑[5+abs(n-1)])` -/
def P8012830799438942771.Spec : Prop :=
  ∀ n, P8012830799438942771.a n = A365843 n

end A365843

/-! ## A365843.P13002268001656748166

`record[A378238(abs(A046691(n)))]`
-/

namespace A365843.P13002268001656748166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378238 |A046691 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A365843.P13002268001656748166

namespace A365843

/-- `record[A378238(abs(A046691(n)))]` -/
def P13002268001656748166.Spec : Prop :=
  ∀ n, P13002268001656748166.a n = A365843 n

end A365843

/-! ## A365843.P7044073616669100413

`A187920(A167614(n+1))`
-/

namespace A365843.P7044073616669100413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187920 (A167614 (n + 1)).toNat

end

end A365843.P7044073616669100413

namespace A365843

/-- `A187920(A167614(n+1))` -/
def P7044073616669100413.Spec : Prop :=
  ∀ n, P7044073616669100413.a n = A365843 n

end A365843

/-!
# A365844: Expansion of (1/x) * Series_Reversion( x*(1-x)^4/(1+x)^3 ).

The programs for A365844, the canonical program `A365844.P6519378983412697443` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365844 has offset 0).

The definition of A365844 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365844.P6519378983412697443

`1/(n+1)*∑{#}[n, C(4*n+#+3, #)*C(3*(n+1), n-#)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A365844

/-- `1/(n+1)*∑{#}[n, C(4*n+#+3, #)*C(3*(n+1), n-#)]` -/
def P6519378983412697443.Spec : Prop :=
  ∀ n, P6519378983412697443.a n = (A365844 n : ℚ)

end A365844

/-!
# A365845: Expansion of (1/x) * Series_Reversion( x*(1-x)^5/(1+x)^3 ).

The programs for A365845, the canonical program `A365845.P10430551511783894178` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365845 has offset 0).

The definition of A365845 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365845.P10430551511783894178

`1/(n+1)*∑{#}[n, C(5*n+#+4, #)*C(3*(n+1), n-#)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A365845

/-- `1/(n+1)*∑{#}[n, C(5*n+#+4, #)*C(3*(n+1), n-#)]` -/
def P10430551511783894178.Spec : Prop :=
  ∀ n, P10430551511783894178.a n = (A365845 n : ℚ)

end A365845

/-!
# A365846: Expansion of (1/x) * Series_Reversion( x*(1-x)^3/(1+x)^4 ).

The programs for A365846, the canonical program `A365846.P5333320014079457197` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365846 has offset 0).

The definition of A365846 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365846.P5333320014079457197

`1/(n+1)*∑{#}[n, C(3*n+#+2, #)*C(4*(n+1), n-#)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A365846

/-- `1/(n+1)*∑{#}[n, C(3*n+#+2, #)*C(4*(n+1), n-#)]` -/
def P5333320014079457197.Spec : Prop :=
  ∀ n, P5333320014079457197.a n = (A365846 n : ℚ)

end A365846

/-!
# A365847: Expansion of (1/x) * Series_Reversion( x*(1-x)^4/(1+x)^4 ).

The programs for A365847, the canonical program `A365847.P17180918797090149791` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365847 has offset 0).

The definition of A365847 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365847.P17180918797090149791

`1/(n+1)*∑{#}[n, C(4*n+#+3, #)*C(4*(n+1), n-#)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A365847

/-- `1/(n+1)*∑{#}[n, C(4*n+#+3, #)*C(4*(n+1), n-#)]` -/
def P17180918797090149791.Spec : Prop :=
  ∀ n, P17180918797090149791.a n = (A365847 n : ℚ)

end A365847

/-!
# A365848: Expansion of (1/x) * Series_Reversion( x*(1-x)^5/(1+x)^4 ).

The programs for A365848, the canonical program `A365848.P4191451388274570566` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365848 has offset 0).

The definition of A365848 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365848.P4191451388274570566

`1/(n+1)*∑{#}[n, C(5*n+#+4, #)*C(4*(n+1), n-#)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A365848

/-- `1/(n+1)*∑{#}[n, C(5*n+#+4, #)*C(4*(n+1), n-#)]` -/
def P4191451388274570566.Spec : Prop :=
  ∀ n, P4191451388274570566.a n = (A365848 n : ℚ)

end A365848

/-!
# A365849: Triangular numbers that are the product of two distinct prime numbers of the form 4*k + 3.

The programs for A365849, there is no canonical definition to state claims against.
-/

/-! ## A365849.P18302352773545603606

`C(A101789(n+1), 2)`
-/

namespace A365849.P18302352773545603606
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A101789 (n + 1)).toNat 2

end

end A365849.P18302352773545603606

/-! ## A365849.P16580023449178908035

`C(2*A002515(n+1)+1, 2)`
-/

namespace A365849.P16580023449178908035
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * A002515 (n + 1) + 1).toNat 2

end

end A365849.P16580023449178908035

/-! ## A365849.P7401531638767295478

`A014105(A002515(n+1))`
-/

namespace A365849.P7401531638767295478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014105 (A002515 (n + 1)).toNat

end

end A365849.P7401531638767295478

/-! ## A365849.P9470571886696048926

`A001841(A101789(n+1))`
-/

namespace A365849.P9470571886696048926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001841 (A101789 (n + 1)).toNat

end

end A365849.P9470571886696048926

/-! ## A365849.P2037984411984241890

`∩[A014105(n), A179768(n+1)]`
-/

namespace A365849.P2037984411984241890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014105 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179768 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365849.P2037984411984241890

/-!
# A365851: The number of divisors of the n-th practical number (A005153).

The programs for A365851, there is no canonical definition to state claims against.
-/

/-! ## A365851.P2699601389856650858

`∏{e}[A005153(n+1), 1+#]`
-/

namespace A365851.P2699601389856650858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005153 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (1 + Nat.factorization (f1 n).natAbs p)

end

end A365851.P2699601389856650858

/-! ## A365851.P10825992265199507281

`∏{e}[A179651(n)+a(n-1), #+1]` with `a(0)=1`
-/

namespace A365851.P10825992265199507281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A179651 n + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A365851.P10825992265199507281

/-! ## A365851.P10203626799084711937

`A000005(A005153(1+n))`
-/

namespace A365851.P10203626799084711937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A005153 (1 + n)).toNat

end

end A365851.P10203626799084711937

/-! ## A365851.P3670695811615819437

`∏{e}[record[A322860(n+1)*n]+1, #+1]`
-/

namespace A365851.P3670695811615819437
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322860 (n + 1) * (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A365851.P3670695811615819437

/-! ## A365851.P9180273599981775782

`A320111(2*A005153(n+1))`
-/

namespace A365851.P9180273599981775782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320111 (2 * A005153 (n + 1)).toNat

end

end A365851.P9180273599981775782

/-! ## A365851.P17442187944378781145

`∏{e}[record[A327832(1+n)], #+1]`
-/

namespace A365851.P17442187944378781145
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327832 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A365851.P17442187944378781145

/-! ## A365851.P1597399757246381349

`∑{d}[A005153(n+1), A057427(#)]`
-/

namespace A365851.P1597399757246381349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005153 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A057427 d

end

end A365851.P1597399757246381349

/-! ## A365851.P14128239636012509913

`A183063(2*A005153(n+1))`
-/

namespace A365851.P14128239636012509913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183063 (2 * A005153 (n + 1)).toNat

end

end A365851.P14128239636012509913

/-!
# A365854: Expansion of (1/x) * Series_Reversion( x*(1+x)^2*(1-x)^3 ).

The programs for A365854, the canonical program `A365854.P6877879869590308113` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365854 has offset 0).

The definition of A365854 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365854.P6877879869590308113

`1/(n+1)*∑{#}[floor(n/2), C(2*n+#+1, #)*C(2*n-2*#, n)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A365854

/-- `1/(n+1)*∑{#}[floor(n/2), C(2*n+#+1, #)*C(2*n-2*#, n)]` -/
def P6877879869590308113.Spec : Prop :=
  ∀ n, P6877879869590308113.a n = (A365854 n : ℚ)

end A365854

/-! ## A365854.P10772577974304022602

`A130446(A149471(n))`
-/

namespace A365854.P10772577974304022602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130446 (A149471 n).toNat

end

end A365854.P10772577974304022602

namespace A365854

/-- `A130446(A149471(n))` -/
def P10772577974304022602.Spec : Prop :=
  ∀ n, P10772577974304022602.a n = A365854 n

end A365854

/-!
# A365855: Expansion of (1/x) * Series_Reversion( x*(1+x)^2*(1-x)^4 ).

The programs for A365855, there is no canonical definition to state claims against.
-/

/-! ## A365855.P16784157536699542426

`A013940(A131786(n))+A000041(n)`
-/

namespace A365855.P16784157536699542426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013940 (A131786 n).toNat + A000041 n

end

end A365855.P16784157536699542426

/-! ## A365855.P8272433396898222362

`A123108(A360318(n))+A040027(n)`
-/

namespace A365855.P8272433396898222362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A360318 n).toNat + A040027 n

end

end A365855.P8272433396898222362

/-!
# A365856: Expansion of (1/x) * Series_Reversion( x*(1+x)^2*(1-x)^5 ).

The programs for A365856, there is no canonical definition to state claims against.
-/

/-! ## A365856.P17631750945978762492

`A289494(A156577(n))+n`
-/

namespace A365856.P17631750945978762492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289494 (A156577 n).toNat + (n : ℤ)

end

end A365856.P17631750945978762492

/-!
# A365857: Number of cyclic compositions of 2*n into odd parts.

The programs for A365857, the canonical program `A365857.P2641707062679739397` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365857 has offset 1).

The definition of A365857 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A032198, A365859, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A365857.P7793568458176639549

`(A032198(n+1)+A365859(n+1))/2`
-/

namespace A365857.P7793568458176639549
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032198 (n + 1) + A365859 (n + 1) : ℚ) / 2

end

end A365857.P7793568458176639549

namespace A365857

/-- `(A032198(n+1)+A365859(n+1))/2` -/
def P7793568458176639549.Spec : Prop :=
  ∀ n, P7793568458176639549.a n = (A365857 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7793568458176639549.correct : P7793568458176639549.Spec := by
  sequence_tactic Tactics.unfold_references [A365857] [A365857.P7793568458176639549.a, A365857.P2641707062679739397.a] [A032189, A032189.P9660535523191535024.a, A032198, A032198.P9785697460154991402.f1, A032198.P9785697460154991402.a, A365859, A365859.P7072414971746195033.a, A000358, A000358.P4499196172782148842.f1, A000358.P4499196172782148842.a, A032170, A032170.P14058468955918342833.f1, A032170.P14058468955918342833.a, A004146, A004146.P7346826017881566823.a, A006206, A006206.P8021294066967588183.f1, A006206.P8021294066967588183.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A000032, A000032.P8352177345629330861.a] {features := []}

end A365857

/-! ## A365857.P2641707062679739397

`A032189(2*(1+n))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A365857

/-- `A032189(2*(1+n))` -/
def P2641707062679739397.Spec : Prop :=
  ∀ n, P2641707062679739397.a n = A365857 (n + 1)

theorem P2641707062679739397.correct : P2641707062679739397.Spec := by
  intro n
  simp only [A365857, Nat.add_sub_cancel]

end A365857

/-! ## A365857.P5063228730797756993

`A032190(2*(1+n))`
-/

namespace A365857.P5063228730797756993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032190 (2 * (1 + n))

end

end A365857.P5063228730797756993

namespace A365857

/-- `A032190(2*(1+n))` -/
def P5063228730797756993.Spec : Prop :=
  ∀ n, P5063228730797756993.a n = A365857 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5063228730797756993.correct : P5063228730797756993.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A365857] [A365857.P5063228730797756993.a, A365857.P2641707062679739397.a] [A032189, A032189.P9660535523191535024.a, A032190, A032190.P15511744543848954843.a, A000358, A000358.P4499196172782148842.f1, A000358.P4499196172782148842.a, A006206, A006206.P8021294066967588183.f1, A006206.P8021294066967588183.a, A000032, A000032.P8352177345629330861.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a]

end A365857

/-! ## A365857.P5140042602162572544

`record[A032190(xor(1, n)+1)]`
-/

namespace A365857.P5140042602162572544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032190 (Nat.xor 1 n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A365857.P5140042602162572544

namespace A365857

/-- `record[A032190(xor(1, n)+1)]` -/
def P5140042602162572544.Spec : Prop :=
  ∀ n, P5140042602162572544.a n = A365857 (n + 1)

end A365857

/-! ## A365857.P8702746181158683760

`A000358(2*(1+n))-1`
-/

namespace A365857.P8702746181158683760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000358 (2 * (1 + n)) - 1

end

end A365857.P8702746181158683760

namespace A365857

/-- `A000358(2*(1+n))-1` -/
def P8702746181158683760.Spec : Prop :=
  ∀ n, P8702746181158683760.a n = A365857 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8702746181158683760.correct : P8702746181158683760.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A365857] [A365857.P8702746181158683760.a, A365857.P2641707062679739397.a] [A000358, A000358.P4499196172782148842.f1, A000358.P4499196172782148842.a, A032189, A032189.P9660535523191535024.a, A006206, A006206.P8021294066967588183.f1, A006206.P8021294066967588183.a, A000032, A000032.P8352177345629330861.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a]

end A365857

/-! ## A365857.P875054065131497568

`A274017(2*(n+1))-2`
-/

namespace A365857.P875054065131497568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274017 (2 * (n + 1)) - 2

end

end A365857.P875054065131497568

namespace A365857

/-- `A274017(2*(n+1))-2` -/
def P875054065131497568.Spec : Prop :=
  ∀ n, P875054065131497568.a n = A365857 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P875054065131497568.correct : P875054065131497568.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A365857] [A365857.P875054065131497568.a, A365857.P2641707062679739397.a] [A032189, A032189.P9660535523191535024.a, A274017, A274017.P17464544538274726371.f1, A274017.P17464544538274726371.a, A000358, A000358.P4499196172782148842.f1, A000358.P4499196172782148842.a, A006206, A006206.P8021294066967588183.f1, A006206.P8021294066967588183.a, A000032, A000032.P8352177345629330861.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a]

end A365857

/-! ## A365857.P17297705026295571820

`A263659(2*(n+1))-1`
-/

namespace A365857.P17297705026295571820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263659 (2 * (n + 1)) - 1

end

end A365857.P17297705026295571820

namespace A365857

/-- `A263659(2*(n+1))-1` -/
def P17297705026295571820.Spec : Prop :=
  ∀ n, P17297705026295571820.a n = A365857 (n + 1)

end A365857

/-! ## A365857.P3250979647154814675

`A063686(A084849(n+1))`
-/

namespace A365857.P3250979647154814675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063686 (A084849 (n + 1)).toNat

end

end A365857.P3250979647154814675

namespace A365857

/-- `A063686(A084849(n+1))` -/
def P3250979647154814675.Spec : Prop :=
  ∀ n, P3250979647154814675.a n = A365857 (n + 1)

end A365857

/-!
# A365858: Number of cyclic compositions of 2*n-1 into odd parts.

The programs for A365858, the canonical program `A365858.P1614978794298170297` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365858 has offset 1).

The definition of A365858 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 246 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A365858.P11701780074021579061

`A000358(Δ[n²])`
-/

namespace A365858.P11701780074021579061
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000358 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A365858.P11701780074021579061

namespace A365858

/-- `A000358(Δ[n²])` -/
def P11701780074021579061.Spec : Prop :=
  ∀ n, P11701780074021579061.a n = A365858 (n + 1)

end A365858

/-! ## A365858.P13759297865245157606

`A032189(Δ[n²])`
-/

namespace A365858.P13759297865245157606
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032189 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A365858.P13759297865245157606

namespace A365858

/-- `A032189(Δ[n²])` -/
def P13759297865245157606.Spec : Prop :=
  ∀ n, P13759297865245157606.a n = A365858 (n + 1)

end A365858

/-! ## A365858.P2352361254821588985

`A365859(Δ[n²])`
-/

namespace A365858.P2352361254821588985
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365859 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A365858.P2352361254821588985

namespace A365858

/-- `A365859(Δ[n²])` -/
def P2352361254821588985.Spec : Prop :=
  ∀ n, P2352361254821588985.a n = A365858 (n + 1)

end A365858

/-! ## A365858.P11607541681624973408

`record[A365859(n+1)]`
-/

namespace A365858.P11607541681624973408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365859 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A365858.P11607541681624973408

namespace A365858

/-- `record[A365859(n+1)]` -/
def P11607541681624973408.Spec : Prop :=
  ∀ n, P11607541681624973408.a n = A365858 (n + 1)

end A365858

/-! ## A365858.P18240270093991539038

`A032190(Δ[n²])+1`
-/

namespace A365858.P18240270093991539038
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032190 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1

end

end A365858.P18240270093991539038

namespace A365858

/-- `A032190(Δ[n²])+1` -/
def P18240270093991539038.Spec : Prop :=
  ∀ n, P18240270093991539038.a n = A365858 (n + 1)

end A365858

/-! ## A365858.P2459110616810278572

`A274017(Δ[n²])-1`
-/

namespace A365858.P2459110616810278572
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274017 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1

end

end A365858.P2459110616810278572

namespace A365858

/-- `A274017(Δ[n²])-1` -/
def P2459110616810278572.Spec : Prop :=
  ∀ n, P2459110616810278572.a n = A365858 (n + 1)

end A365858

/-! ## A365858.P8362536643855679731

`∑{d}[Δ[n²], A006206(#)]`
-/

namespace A365858.P8362536643855679731
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A006206 d

end

end A365858.P8362536643855679731

namespace A365858

/-- `∑{d}[Δ[n²], A006206(#)]` -/
def P8362536643855679731.Spec : Prop :=
  ∀ n, P8362536643855679731.a n = A365858 (n + 1)

end A365858

/-! ## A365858.P1614978794298170297

`∑{d}[2*n+1, A060280(#)]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A365858

/-- `∑{d}[2*n+1, A060280(#)]` -/
def P1614978794298170297.Spec : Prop :=
  ∀ n, P1614978794298170297.a n = A365858 (n + 1)

theorem P1614978794298170297.correct : P1614978794298170297.Spec := by
  intro n
  simp only [A365858, Nat.add_sub_cancel]

end A365858

/-! ## A365858.P13366737453270204533

`A316660(2*n+1)+A011655(n+2)`
-/

namespace A365858.P13366737453270204533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316660 (2 * n + 1) + A011655 (n + 2)

end

end A365858.P13366737453270204533

namespace A365858

/-- `A316660(2*n+1)+A011655(n+2)` -/
def P13366737453270204533.Spec : Prop :=
  ∀ n, P13366737453270204533.a n = A365858 (n + 1)

end A365858

/-! ## A365858.P13896144545929357835

`A322057((n+2)*(2*n+1))`
-/

namespace A365858.P13896144545929357835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322057 ((n + 2) * (2 * n + 1))

end

end A365858.P13896144545929357835

namespace A365858

/-- `A322057((n+2)*(2*n+1))` -/
def P13896144545929357835.Spec : Prop :=
  ∀ n, P13896144545929357835.a n = A365858 (n + 1)

end A365858

/-!
# A365859: Number of self-dual cyclic n-color compositions.

The programs for A365859, the canonical program `A365859.P7072414971746195033` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365859 has offset 1).

The definition of A365859 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A032198, A365857, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A365859.P7072414971746195033

`2*A365857(n+1)-A032198(n+1)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A365859

/-- `2*A365857(n+1)-A032198(n+1)` -/
def P7072414971746195033.Spec : Prop :=
  ∀ n, P7072414971746195033.a n = A365859 (n + 1)

theorem P7072414971746195033.correct : P7072414971746195033.Spec := by
  intro n
  simp only [A365859, Nat.add_sub_cancel]

end A365859

/-! ## A365859.P6761229006292479151

`A000358((n+1)/2^val(n+1, 2))`
-/

namespace A365859.P6761229006292479151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000358 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))).toNat

end

end A365859.P6761229006292479151

namespace A365859

/-- `A000358((n+1)/2^val(n+1, 2))` -/
def P6761229006292479151.Spec : Prop :=
  ∀ n, P6761229006292479151.a n = A365859 (n + 1)

end A365859

/-! ## A365859.P9723345520826506897

`A274017((n+1)/2^val(n+1, 2))-1`
-/

namespace A365859.P9723345520826506897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274017 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))).toNat - 1

end

end A365859.P9723345520826506897

namespace A365859

/-- `A274017((n+1)/2^val(n+1, 2))-1` -/
def P9723345520826506897.Spec : Prop :=
  ∀ n, P9723345520826506897.a n = A365859 (n + 1)

end A365859

/-! ## A365859.P17969604356645599409

`∑{d}[(n+1)/2^val(n+1, 2), A006206(#)]`
-/

namespace A365859.P17969604356645599409
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, A006206 d

end

end A365859.P17969604356645599409

namespace A365859

/-- `∑{d}[(n+1)/2^val(n+1, 2), A006206(#)]` -/
def P17969604356645599409.Spec : Prop :=
  ∀ n, P17969604356645599409.a n = A365859 (n + 1)

end A365859

/-! ## A365859.P14864108745435468472

`∑{d}[(n+1)/2^val(n+1, 2), A060280(#)]`
-/

namespace A365859.P14864108745435468472
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, A060280 d

end

end A365859.P14864108745435468472

namespace A365859

/-- `∑{d}[(n+1)/2^val(n+1, 2), A060280(#)]` -/
def P14864108745435468472.Spec : Prop :=
  ∀ n, P14864108745435468472.a n = A365859 (n + 1)

end A365859

/-! ## A365859.P2106881842117531136

`A365858(A003602(n+1))`
-/

namespace A365859.P2106881842117531136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365858 (A003602 (n + 1)).toNat

end

end A365859.P2106881842117531136

namespace A365859

/-- `A365858(A003602(n+1))` -/
def P2106881842117531136.Spec : Prop :=
  ∀ n, P2106881842117531136.a n = A365859 (n + 1)

end A365859

/-! ## A365859.P14924606764069425875

`A032189(A000265(2*(n+1)))`
-/

namespace A365859.P14924606764069425875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032189 (A000265 (2 * (n + 1))).toNat

end

end A365859.P14924606764069425875

namespace A365859

/-- `A032189(A000265(2*(n+1)))` -/
def P14924606764069425875.Spec : Prop :=
  ∀ n, P14924606764069425875.a n = A365859 (n + 1)

end A365859

/-!
# A365860: For every cell of a polyomino let c be the number of cells that are in the same row or in the same column (including itself). a(n) is the sum of the c values of all cells of all free polyominoes with n cells.

The programs for A365860, there is no canonical definition to state claims against.
-/

/-! ## A365860.P15146838987380624222

`A279785(3*n+1)-A390812(A346626(n))`
-/

namespace A365860.P15146838987380624222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279785 (3 * n + 1) - A390812 (A346626 n).toNat

end

end A365860.P15146838987380624222

/-!
# A365861: a(1) = 4; for n > 1, a(n) is the first semiprime k not yet listed such that |k - a(n-1)| and k + a(n-1) are also semiprimes.

The programs for A365861, there is no canonical definition to state claims against.
-/

/-! ## A365861.P12367189352572598402

`A128367(A343569(n+1))+A051715(2*n+1)`
-/

namespace A365861.P12367189352572598402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128367 (A343569 (n + 1)).toNat + A051715 (2 * n + 1)

end

end A365861.P12367189352572598402

/-!
# A365863: a(0) = 1; thereafter a(n) = n*Sum_{k = 0..n-1} binomial(n, k)*(-1)^(1+n+k)*a(k).

The programs for A365863, there is no canonical definition to state claims against.
-/

/-! ## A365863.P15006073960727159242

`A001405(n)*A063928(A378400(n))`
-/

namespace A365863.P15006073960727159242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001405 n * A063928 (A378400 n).toNat

end

end A365863.P15006073960727159242

/-!
# A365864: Numbers k such that k and k+1 are both divisible by the square of their least prime factor.

The programs for A365864, the canonical program `A365864.P18209421037915333050` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365864 has offset 1).

The definition of A365864 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2429 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A365864.P18209421037915333050

`∩[A283050(n+1)-1, A283050(n+1)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A365864

/-- `∩[A283050(n+1)-1, A283050(n+1)]` -/
def P18209421037915333050.Spec : Prop :=
  ∀ n, (P18209421037915333050.a n : ℤ) = A365864 (n + 1)

theorem P18209421037915333050.correct : P18209421037915333050.Spec := by
  intro n
  simp only [A365864, Nat.add_sub_cancel]

end A365864

/-! ## A365864.P14423052037218608511

`eq[1, A286471((2*n+1-(-1)^((n+1)*(n+2)/2))/2)]`
-/

namespace A365864.P14423052037218608511
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286471 (SequenceMachineLib.roundAway (((2 * n : ℝ) + (1 - (-1 : ℝ) ^ ((n + 1 : ℚ) * ((n + 2 : ℚ) / 2) : ℝ))) / 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A365864.P14423052037218608511

namespace A365864

/-- `eq[1, A286471((2*n+1-(-1)^((n+1)*(n+2)/2))/2)]` -/
def P14423052037218608511.Spec : Prop :=
  ∀ n, (P14423052037218608511.a n : ℤ) = A365864 (n + 1)

end A365864

/-! ## A365864.P2566630656181005848

`eq[A126773(n+1), A319710(A028310(n))]`
-/

namespace A365864.P2566630656181005848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126773 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319710 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A365864.P2566630656181005848

namespace A365864

/-- `eq[A126773(n+1), A319710(A028310(n))]` -/
def P2566630656181005848.Spec : Prop :=
  ∀ n, (P2566630656181005848.a n : ℤ) = A365864 (n + 1)

end A365864

/-! ## A365864.P1333160645834322742

`eq[A126773(n+1), A319710(A233583(n+1))]`
-/

namespace A365864.P1333160645834322742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126773 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319710 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A365864.P1333160645834322742

namespace A365864

/-- `eq[A126773(n+1), A319710(A233583(n+1))]` -/
def P1333160645834322742.Spec : Prop :=
  ∀ n, (P1333160645834322742.a n : ℤ) = A365864 (n + 1)

end A365864

/-! ## A365864.P1703505100842155854

`∩[A375399(n+1)-1, A375399(n+1)]`
-/

namespace A365864.P1703505100842155854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375399 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375399 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365864.P1703505100842155854

namespace A365864

/-- `∩[A375399(n+1)-1, A375399(n+1)]` -/
def P1703505100842155854.Spec : Prop :=
  ∀ n, (P1703505100842155854.a n : ℤ) = A365864 (n + 1)

end A365864

/-!
# A365865: Starts of runs of 3 consecutive integers that are divisible by the square of their least prime factor.

The programs for A365865, the canonical program `A365865.P7129990262128482870` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365865 has offset 1).

The definition of A365865 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 544 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A365865.P7129990262128482870

`∩[A365864(n+1)-1, A365864(n+1)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A365865

/-- `∩[A365864(n+1)-1, A365864(n+1)]` -/
def P7129990262128482870.Spec : Prop :=
  ∀ n, (P7129990262128482870.a n : ℤ) = A365865 (n + 1)

theorem P7129990262128482870.correct : P7129990262128482870.Spec := by
  intro n
  simp only [A365865, Nat.add_sub_cancel]

end A365865

/-! ## A365865.P8673548540229860863

`∩[A365864(n+1), A023443(A365864(n+1))]`
-/

namespace A365865.P8673548540229860863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365864 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A365864 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365865.P8673548540229860863

namespace A365865

/-- `∩[A365864(n+1), A023443(A365864(n+1))]` -/
def P8673548540229860863.Spec : Prop :=
  ∀ n, (P8673548540229860863.a n : ℤ) = A365865 (n + 1)

end A365865

/-!
# A365866: Integers that are divisible by the cube of their least prime factor.

The programs for A365866, the canonical program `A365866.P12173535455169690107` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365866 has offset 1).

The definition of A365866 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7366 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A365866.P12173535455169690107

`lt[2, val(n+1, A020639(abs(1-n)+2))]+1`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A365866

/-- `lt[2, val(n+1, A020639(abs(1-n)+2))]+1` -/
def P12173535455169690107.Spec : Prop :=
  ∀ n, (P12173535455169690107.a n : ℤ) = A365866 (n + 1)

theorem P12173535455169690107.correct : P12173535455169690107.Spec := by
  intro n
  simp only [A365866, Nat.add_sub_cancel]

end A365866

/-! ## A365866.P6431692053703701740

`lt[2, A067029(n+1)]+1`
-/

namespace A365866.P6431692053703701740
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067029 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A365866.P6431692053703701740

namespace A365866

/-- `lt[2, A067029(n+1)]+1` -/
def P6431692053703701740.Spec : Prop :=
  ∀ n, (P6431692053703701740.a n : ℤ) = A365866 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6431692053703701740.correct : P6431692053703701740.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A365866] [A365866.P6431692053703701740.f1, A365866.P6431692053703701740.f2, A365866.P6431692053703701740.a, A365866.P12173535455169690107.f1, A365866.P12173535455169690107.f2, A365866.P12173535455169690107.a] [A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A067029, A067029.P8935409760018782162.a]

end A365866

/-! ## A365866.P8148288842617155547

`lt[2, A067029(A028310(n))]`
-/

namespace A365866.P8148288842617155547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067029 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A365866.P8148288842617155547

namespace A365866

/-- `lt[2, A067029(A028310(n))]` -/
def P8148288842617155547.Spec : Prop :=
  ∀ n, (P8148288842617155547.a n : ℤ) = A365866 (n + 1)

end A365866

/-! ## A365866.P10192792359955214546

`A065475(lt[2, A067029(n+1)])`
-/

namespace A365866.P10192792359955214546
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067029 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A365866.P10192792359955214546

namespace A365866

/-- `A065475(lt[2, A067029(n+1)])` -/
def P10192792359955214546.Spec : Prop :=
  ∀ n, P10192792359955214546.a n = A365866 (n + 1)

end A365866

/-! ## A365866.P10026761991017915800

`lt[2, A067029(A233583(n+1))]`
-/

namespace A365866.P10026761991017915800
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067029 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A365866.P10026761991017915800

namespace A365866

/-- `lt[2, A067029(A233583(n+1))]` -/
def P10026761991017915800.Spec : Prop :=
  ∀ n, (P10026761991017915800.a n : ℤ) = A365866 (n + 1)

end A365866

/-!
# A365867: Numbers k such that k and k+1 are both divisible by the cube of their least prime factor.

The programs for A365867, the canonical program `A365867.P14883380932903169649` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365867 has offset 1).

The definition of A365867 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 757 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A365867.P14883380932903169649

`∩[A365866(n+1)-1, A365866(n+1)]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A365867

/-- `∩[A365866(n+1)-1, A365866(n+1)]` -/
def P14883380932903169649.Spec : Prop :=
  ∀ n, (P14883380932903169649.a n : ℤ) = A365867 (n + 1)

theorem P14883380932903169649.correct : P14883380932903169649.Spec := by
  intro n
  simp only [A365867, Nat.add_sub_cancel]

end A365867

/-! ## A365867.P940375257540653210

`A068140(A184522(n+1)%A003216(n+5))`
-/

namespace A365867.P940375257540653210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068140 (Int.tmod (A184522 (n + 1)) (A003216 (n + 5))).toNat

end

end A365867.P940375257540653210

namespace A365867

/-- `A068140(A184522(n+1)%A003216(n+5))` -/
def P940375257540653210.Spec : Prop :=
  ∀ n, P940375257540653210.a n = A365867 (n + 1)

end A365867

/-! ## A365867.P13975540574106824199

`A068140(∑[A283674(n)^A001678(n)])`
-/

namespace A365867.P13975540574106824199
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A283674 n : ℚ) ^ (A001678 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068140 (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A365867.P13975540574106824199

namespace A365867

/-- `A068140(∑[A283674(n)^A001678(n)])` -/
def P13975540574106824199.Spec : Prop :=
  ∀ n, P13975540574106824199.a n = A365867 (n + 1)

end A365867

/-!
# A365869: Numbers whose exponent of least prime factor in their prime factorization is even.

The programs for A365869, the canonical program `A365869.P13905876651845941795` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365869 has offset 1).

The definition of A365869 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2297 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A365869.P6736146520830604135

`lt[val(A290109(n+1)+1, 2), 1]+1`
-/

namespace A365869.P6736146520830604135
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A290109 (n + 1) + 1).toNat 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A365869.P6736146520830604135

namespace A365869

/-- `lt[val(A290109(n+1)+1, 2), 1]+1` -/
def P6736146520830604135.Spec : Prop :=
  ∀ n, (P6736146520830604135.a n : ℤ) = A365869 (n + 1)

end A365869

/-! ## A365869.P17475980841799722050

`lt[0, A142150(A087179(n+1))]+1`
-/

namespace A365869.P17475980841799722050
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 (A087179 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A365869.P17475980841799722050

namespace A365869

/-- `lt[0, A142150(A087179(n+1))]+1` -/
def P17475980841799722050.Spec : Prop :=
  ∀ n, (P17475980841799722050.a n : ℤ) = A365869 (n + 1)

end A365869

/-! ## A365869.P13905876651845941795

`lt[1, gcd(2, A067029(n+2))]+2`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A365869

/-- `lt[1, gcd(2, A067029(n+2))]+2` -/
def P13905876651845941795.Spec : Prop :=
  ∀ n, (P13905876651845941795.a n : ℤ) = A365869 (n + 1)

theorem P13905876651845941795.correct : P13905876651845941795.Spec := by
  intro n
  simp only [A365869, Nat.add_sub_cancel]

end A365869

/-! ## A365869.P18356112018757581550

`lt[1, A022717(A067029(1+n))]+1`
-/

namespace A365869.P18356112018757581550
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022717 (A067029 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A365869.P18356112018757581550

namespace A365869

/-- `lt[1, A022717(A067029(1+n))]+1` -/
def P18356112018757581550.Spec : Prop :=
  ∀ n, (P18356112018757581550.a n : ℤ) = A365869 (n + 1)

end A365869

/-! ## A365869.P1085056407724903480

`lt[1, A057237(A067029(n+1)+1)]+1`
-/

namespace A365869.P1085056407724903480
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057237 (A067029 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A365869.P1085056407724903480

namespace A365869

/-- `lt[1, A057237(A067029(n+1)+1)]+1` -/
def P1085056407724903480.Spec : Prop :=
  ∀ n, (P1085056407724903480.a n : ℤ) = A365869 (n + 1)

end A365869

/-! ## A365869.P17856574011700522370

`lt[2, A014963(A067029(n+1)+1)]+1`
-/

namespace A365869.P17856574011700522370
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A067029 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A365869.P17856574011700522370

namespace A365869

/-- `lt[2, A014963(A067029(n+1)+1)]+1` -/
def P17856574011700522370.Spec : Prop :=
  ∀ n, (P17856574011700522370.a n : ℤ) = A365869 (n + 1)

end A365869

/-! ## A365869.P12938362740251048531

`lt[A020639(n+1), A223490(n+1)]+1`
-/

namespace A365869.P12938362740251048531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223490 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A365869.P12938362740251048531

namespace A365869

/-- `lt[A020639(n+1), A223490(n+1)]+1` -/
def P12938362740251048531.Spec : Prop :=
  ∀ n, (P12938362740251048531.a n : ℤ) = A365869 (n + 1)

end A365869

/-! ## A365869.P17396384316925528141

`lt[A302792(n+1), A032742(n+1)]+1`
-/

namespace A365869.P17396384316925528141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302792 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A365869.P17396384316925528141

namespace A365869

/-- `lt[A302792(n+1), A032742(n+1)]+1` -/
def P17396384316925528141.Spec : Prop :=
  ∀ n, (P17396384316925528141.a n : ℤ) = A365869 (n + 1)

end A365869

/-! ## A365869.P6423764871583023647

`lt[val(A067029(n+1)+A000040(n+1), 2), 1]+1`
-/

namespace A365869.P6423764871583023647
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A067029 (n + 1) + A000040 (n + 1)).toNat 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A365869.P6423764871583023647

namespace A365869

/-- `lt[val(A067029(n+1)+A000040(n+1), 2), 1]+1` -/
def P6423764871583023647.Spec : Prop :=
  ∀ n, (P6423764871583023647.a n : ℤ) = A365869 (n + 1)

end A365869

/-!
# A365870: Numbers k such that k and k+1 both have an even exponent of least prime factor in their prime factorization.

The programs for A365870, the canonical program `A365870.P6694161055261231779` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365870 has offset 1).

The definition of A365870 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1816 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A365870.P6694161055261231779

`∩[A365869(n+1)-1, A365869(n+1)]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A365870

/-- `∩[A365869(n+1)-1, A365869(n+1)]` -/
def P6694161055261231779.Spec : Prop :=
  ∀ n, (P6694161055261231779.a n : ℤ) = A365870 (n + 1)

theorem P6694161055261231779.correct : P6694161055261231779.Spec := by
  intro n
  simp only [A365870, Nat.add_sub_cancel]

end A365870

/-! ## A365870.P15721839914052448125

`∩[A365869(n+1), A233583(A365869(n+1))]`
-/

namespace A365870.P15721839914052448125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365869 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (A365869 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365870.P15721839914052448125

namespace A365870

/-- `∩[A365869(n+1), A233583(A365869(n+1))]` -/
def P15721839914052448125.Spec : Prop :=
  ∀ n, (P15721839914052448125.a n : ℤ) = A365870 (n + 1)

end A365870

/-! ## A365870.P1469821517975543675

`∩[A316597(n+1), A342187(n+1)]`
-/

namespace A365870.P1469821517975543675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342187 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365870.P1469821517975543675

namespace A365870

/-- `∩[A316597(n+1), A342187(n+1)]` -/
def P1469821517975543675.Spec : Prop :=
  ∀ n, (P1469821517975543675.a n : ℤ) = A365870 (n + 1)

end A365870

/-! ## A365870.P1967728318272077495

`∩[A316597(n+1), A398821(n+1)]`
-/

namespace A365870.P1967728318272077495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398821 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365870.P1967728318272077495

namespace A365870

/-- `∩[A316597(n+1), A398821(n+1)]` -/
def P1967728318272077495.Spec : Prop :=
  ∀ n, (P1967728318272077495.a n : ℤ) = A365870 (n + 1)

end A365870

/-!
# A365871: Starts of runs of 3 consecutive integers whose exponent of least prime factor in their prime factorization is even.

The programs for A365871, the canonical program `A365871.P3627370264345146378` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365871 has offset 1).

The definition of A365871 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 462 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A365871.P3627370264345146378

`∩[A365870(n+1)-1, A365870(n+1)]`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A365871

/-- `∩[A365870(n+1)-1, A365870(n+1)]` -/
def P3627370264345146378.Spec : Prop :=
  ∀ n, (P3627370264345146378.a n : ℤ) = A365871 (n + 1)

theorem P3627370264345146378.correct : P3627370264345146378.Spec := by
  intro n
  simp only [A365871, Nat.add_sub_cancel]

end A365871

/-!
# A365872: The "double commas" sequence, a variant of A121805. See the Comments and Example sections for detailed explanations.

The programs for A365872, there is no canonical definition to state claims against.
-/

/-! ## A365872.P13532535224463211872

`2*A400191(n)+a(n-1)` with `a(0)=1`
-/

namespace A365872.P13532535224463211872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * A400191 n + a (n - 1)

end

end A365872.P13532535224463211872

/-!
# A365873: The "triple commas" sequence, a variant of A121805. See the Comments and Example sections for detailed explanations.

The programs for A365873, there is no canonical definition to state claims against.
-/

/-! ## A365873.P5108613289094105927

`A400674(n)*3+a(n-1)` with `a(0)=1`
-/

namespace A365873.P5108613289094105927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A400674 n * 3 + a (n - 1)

end

end A365873.P5108613289094105927

/-!
# A365876: a(n) is the number of quadratic equations u*x^2 + v*x + w = 0 with distinct solution sets L != {}, integer coefficients u, v, w and GCD(u, v, w) = 1, where n = abs(u) + abs(v) + abs(w) and the sum of the solutions equals the product of the solutions.

The programs for A365876, there is no canonical definition to state claims against.
-/

/-! ## A365876.P9034531296081669906

`A255270(floor(A270929(2*n+1)/(A284260(3*n+4)-1)))`
-/

namespace A365876.P9034531296081669906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255270 ⌊(A270929 (2 * n + 1) : ℚ) / (A284260 (3 * n + 4) - 1 : ℚ)⌋.toNat

end

end A365876.P9034531296081669906

/-! ## A365876.P1884805764433892720

`A378068(A333996(n+2))`
-/

namespace A365876.P1884805764433892720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378068 (A333996 (n + 2)).toNat

end

end A365876.P1884805764433892720

/-! ## A365876.P17951438273136507273

`A232615(A126120(n)+A000010(n+1))`
-/

namespace A365876.P17951438273136507273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232615 (A126120 n + A000010 (n + 1)).toNat

end

end A365876.P17951438273136507273

/-! ## A365876.P18440321418109544964

`A369258(A399955(n+1)+A023214(n+1))`
-/

namespace A365876.P18440321418109544964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369258 (A399955 (n + 1) + A023214 (n + 1)).toNat

end

end A365876.P18440321418109544964

/-! ## A365876.P2236627303705041864

`A070556(n+1)-A197870(A194615(n+1))`
-/

namespace A365876.P2236627303705041864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070556 (n + 1) - A197870 (A194615 (n + 1)).toNat

end

end A365876.P2236627303705041864

/-!
# A365877: a(n) is the number of quadratic equations u*x^2 + v*x + w = 0 with distinct solution sets L != {} and integer coefficients u, v, w, where n >= abs(u) + abs(v) + abs(w) and the sum of the solutions equals the product of the solutions.

The programs for A365877, there is no canonical definition to state claims against.
-/

/-! ## A365877.P74867660113811262

`∑[A365876(1+n)]`
-/

namespace A365877.P74867660113811262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365876 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365877.P74867660113811262

/-! ## A365877.P17223711717587365664

`A365876(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A365877.P17223711717587365664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A365876 (n + 1) + a (n - 1)

end

end A365877.P17223711717587365664

/-! ## A365877.P13922563313044744778

`A341123(n+5)+A179391(A000041(n))`
-/

namespace A365877.P13922563313044744778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341123 (n + 5) + A179391 (A000041 n).toNat

end

end A365877.P13922563313044744778

/-! ## A365877.P5296304023240975595

`or(A189706(A000079(n)), A341123(n+5))`
-/

namespace A365877.P5296304023240975595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A189706 (A000079 n).toNat) (A341123 (n + 5))

end

end A365877.P5296304023240975595

/-!
# A365878: Expansion of (1/x) * Series_Reversion( x*(1+x)^3*(1-x)^4 ).

The programs for A365878, the canonical program `A365878.P11218412592747433437` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365878 has offset 0).

The definition of A365878 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365878.P11218412592747433437

`1/(n+1)*∑{#}[floor(n/2), C(3*n+#+2, #)*C(2*n-2*#, n)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A365878

/-- `1/(n+1)*∑{#}[floor(n/2), C(3*n+#+2, #)*C(2*n-2*#, n)]` -/
def P11218412592747433437.Spec : Prop :=
  ∀ n, P11218412592747433437.a n = (A365878 n : ℚ)

end A365878

/-! ## A365878.P13087351805888381648

`A076499(A149676(n))`
-/

namespace A365878.P13087351805888381648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076499 (A149676 n).toNat

end

end A365878.P13087351805888381648

namespace A365878

/-- `A076499(A149676(n))` -/
def P13087351805888381648.Spec : Prop :=
  ∀ n, P13087351805888381648.a n = A365878 n

end A365878

/-!
# A365879: Expansion of (1/x) * Series_Reversion( x*(1+x)^3*(1-x)^5 ).

The programs for A365879, there is no canonical definition to state claims against.
-/

/-! ## A365879.P16422590445913712447

`n*A121541(a(n-1))` with `a(0)=1, a(1)=2`
-/

namespace A365879.P16422590445913712447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (n : ℤ) * A121541 (a (n - 1)).toNat

end

end A365879.P16422590445913712447

/-!
# A365880: Expansion of (1/x) * Series_Reversion( x*(1+x)^4*(1-x)^5 ).

The programs for A365880, the canonical program `A365880.P15693119893001406332` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365880 has offset 0).

The definition of A365880 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365880.P15693119893001406332

`1/(n+1)*∑{#}[floor(n/2), C(4*n+#+3, #)*C(2*n-2*#, n)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A365880

/-- `1/(n+1)*∑{#}[floor(n/2), C(4*n+#+3, #)*C(2*n-2*#, n)]` -/
def P15693119893001406332.Spec : Prop :=
  ∀ n, P15693119893001406332.a n = (A365880 n : ℚ)

end A365880

/-! ## A365880.P8886620612341564425

`row((A138398(2^n-n)+char[5])*(n+1)*A149147(n))`
-/

namespace A365880.P8886620612341564425
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow ((A138398 (2 ^ n - n) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)) * (n + 1 : ℤ) * A149147 n).toNat

end

end A365880.P8886620612341564425

namespace A365880

/-- `row((A138398(2^n-n)+char[5])*(n+1)*A149147(n))` -/
def P8886620612341564425.Spec : Prop :=
  ∀ n, (P8886620612341564425.a n : ℤ) = A365880 n

end A365880

/-!
# A365881: Number of partitions of 2^(2n) into 2^n parts.

The programs for A365881, there is no canonical definition to state claims against.
-/

/-! ## A365881.P3455242689134567455

`A327483(C(2*n+1, 2)+n)`
-/

namespace A365881.P3455242689134567455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327483 (Nat.choose (2 * n + 1) 2 + n)

end

end A365881.P3455242689134567455

/-! ## A365881.P7959509751184799489

`A206240(2^n)`
-/

namespace A365881.P7959509751184799489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206240 (2 ^ n)

end

end A365881.P7959509751184799489

/-! ## A365881.P4708105987599849031

`A327483(∑[4*n])`
-/

namespace A365881.P4708105987599849031
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327483 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A365881.P4708105987599849031

/-!
# A365883: Numbers k whose least prime divisor is equal to its exponent in the prime factorization of k.

The programs for A365883, the canonical program `A365883.P7688717515464903741` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365883 has offset 1).

The definition of A365883 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1374 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A365883.P7688717515464903741

`eq[A020639(n+1), A067029(n+1)]+1`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A365883

/-- `eq[A020639(n+1), A067029(n+1)]+1` -/
def P7688717515464903741.Spec : Prop :=
  ∀ n, (P7688717515464903741.a n : ℤ) = A365883 (n + 1)

theorem P7688717515464903741.correct : P7688717515464903741.Spec := by
  intro n
  simp only [A365883, Nat.add_sub_cancel]

end A365883

/-! ## A365883.P3236474002432747030

`A020725(eq[A020639(n+1), A067029(n+1)])`
-/

namespace A365883.P3236474002432747030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067029 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A365883.P3236474002432747030

namespace A365883

/-- `A020725(eq[A020639(n+1), A067029(n+1)])` -/
def P3236474002432747030.Spec : Prop :=
  ∀ n, P3236474002432747030.a n = A365883 (n + 1)

end A365883

/-! ## A365883.P14058415060456779137

`A065475(eq[A020639(n+1), A067029(n+1)])`
-/

namespace A365883.P14058415060456779137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067029 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A365883.P14058415060456779137

namespace A365883

/-- `A065475(eq[A020639(n+1), A067029(n+1)])` -/
def P14058415060456779137.Spec : Prop :=
  ∀ n, P14058415060456779137.a n = A365883 (n + 1)

end A365883

/-! ## A365883.P13349442439340519794

`filter[A385097(n+1), A369070(#)]`
-/

namespace A365883.P13349442439340519794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385097 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369070 (f1 j).toNat = 1) n)

end

end A365883.P13349442439340519794

namespace A365883

/-- `filter[A385097(n+1), A369070(#)]` -/
def P13349442439340519794.Spec : Prop :=
  ∀ n, P13349442439340519794.a n = A365883 (n + 1)

end A365883

/-! ## A365883.P12698632955388646306

`∩[A100717(n+1), A385097(n+1)]`
-/

namespace A365883.P12698632955388646306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100717 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385097 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365883.P12698632955388646306

namespace A365883

/-- `∩[A100717(n+1), A385097(n+1)]` -/
def P12698632955388646306.Spec : Prop :=
  ∀ n, (P12698632955388646306.a n : ℤ) = A365883 (n + 1)

end A365883

/-!
# A365884: Numbers k such that k and k+1 are both terms of A365883.

The programs for A365884, the canonical program `A365884.P9453313849357331530` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365884 has offset 1).

The definition of A365884 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 453 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A365884.P9453313849357331530

`∩[A365883(n+1)-1, A365883(n+1)]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A365884

/-- `∩[A365883(n+1)-1, A365883(n+1)]` -/
def P9453313849357331530.Spec : Prop :=
  ∀ n, (P9453313849357331530.a n : ℤ) = A365884 (n + 1)

theorem P9453313849357331530.correct : P9453313849357331530.Spec := by
  intro n
  simp only [A365884, Nat.add_sub_cancel]

end A365884

/-! ## A365884.P639404242733197384

`∩[A023443(A365883(n+1)), A365883(n+1)]`
-/

namespace A365884.P639404242733197384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A365883 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365883 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365884.P639404242733197384

namespace A365884

/-- `∩[A023443(A365883(n+1)), A365883(n+1)]` -/
def P639404242733197384.Spec : Prop :=
  ∀ n, (P639404242733197384.a n : ℤ) = A365884 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P639404242733197384.correct : P639404242733197384.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A365884] [A365884.P639404242733197384.f1, A365884.P639404242733197384.f2, A365884.P639404242733197384.a, A365884.P9453313849357331530.f1, A365884.P9453313849357331530.f2, A365884.P9453313849357331530.a] [A023443, A023443.P2966051066474347068.a, A365883, A365883.P7688717515464903741.f1, A365883.P7688717515464903741.f2, A365883.P7688717515464903741.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A067029, A067029.P8935409760018782162.a]

end A365884

/-! ## A365884.P977196990290673863

`A365890(∑[A325753(n)!])`
-/

namespace A365884.P977196990290673863
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A325753 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365890 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A365884.P977196990290673863

namespace A365884

/-- `A365890(∑[A325753(n)!])` -/
def P977196990290673863.Spec : Prop :=
  ∀ n, P977196990290673863.a n = A365884 (n + 1)

end A365884

/-!
# A365885: Starts of run of 3 consecutive integers that are terms of A365883.

The programs for A365885, there is no canonical definition to state claims against.
-/

/-! ## A365885.P14440375520558018143

`A365891(lt[A027423(n+2), A069607(3*n+1)]+1)`
-/

namespace A365885.P14440375520558018143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027423 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069607 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365891 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1)

end

end A365885.P14440375520558018143

/-! ## A365885.P11693563874275170219

`A365891(A365896(2*n+3)+A276078(n+1))`
-/

namespace A365885.P11693563874275170219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365891 (A365896 (2 * n + 3) + A276078 (n + 1)).toNat

end

end A365885.P11693563874275170219

/-!
# A365886: Numbers k whose least prime divisor is smaller than its exponent in the prime factorization of k.

The programs for A365886, there is no canonical definition to state claims against.
-/

/-! ## A365886.P4264920992888890437

`∩[A185359(n+1), A365866(n+1)]`
-/

namespace A365886.P4264920992888890437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185359 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365866 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365886.P4264920992888890437

/-! ## A365886.P15672614301085710143

`∩[A185359(n+1), A229838(n+1)]`
-/

namespace A365886.P15672614301085710143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185359 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229838 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365886.P15672614301085710143

/-! ## A365886.P16174377500700602798

`∩[A047486(1+n), A185359(n+1)]`
-/

namespace A365886.P16174377500700602798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047486 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185359 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365886.P16174377500700602798

/-! ## A365886.P7012070525670927595

`lt[A020639(n+1), A067029(n+1)]+1`
-/

namespace A365886.P7012070525670927595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067029 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A365886.P7012070525670927595

/-! ## A365886.P1813184783323989299

`lt[A107286(n), A067029(A028310(n))]`
-/

namespace A365886.P1813184783323989299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107286 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067029 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A365886.P1813184783323989299

/-!
# A365887: Numbers k such that k and k+1 are both terms of A365886.

The programs for A365887, there is no canonical definition to state claims against.
-/

/-! ## A365887.P8283553172619336489

`∩[A365886(n+1)-1, A365886(n+1)]`
-/

namespace A365887.P8283553172619336489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365886 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365886 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365887.P8283553172619336489

/-! ## A365887.P2727569015957930075

`∩[A185359(n+1)-1, A185359(n+1)]`
-/

namespace A365887.P2727569015957930075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185359 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185359 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365887.P2727569015957930075

/-! ## A365887.P17233263503064157184

`∩[A023443(A185359(n+1)), A185359(n+1)]`
-/

namespace A365887.P17233263503064157184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A185359 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185359 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365887.P17233263503064157184

/-! ## A365887.P7198200840496487799

`∩[A023443(A365886(n+1)), A365886(n+1)]`
-/

namespace A365887.P7198200840496487799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A365886 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365886 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365887.P7198200840496487799

/-!
# A365889: Numbers k whose least prime divisor divides its exponent in the prime factorization of k.

The programs for A365889, the canonical program `A365889.P4165822453483642399` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365889 has offset 1).

The definition of A365889 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1347 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A365889.P4165822453483642399

`filter[A036552(2*n+1), A369070(#)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A365889

/-- `filter[A036552(2*n+1), A369070(#)]` -/
def P4165822453483642399.Spec : Prop :=
  ∀ n, P4165822453483642399.a n = A365889 (n + 1)

theorem P4165822453483642399.correct : P4165822453483642399.Spec := by
  intro n
  simp only [A365889, Nat.add_sub_cancel]

end A365889

/-! ## A365889.P16759083395251148174

`filter[A277375(2*n+1), A369070(#)]`
-/

namespace A365889.P16759083395251148174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277375 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369070 (f1 j).toNat = 1) n)

end

end A365889.P16759083395251148174

namespace A365889

/-- `filter[A277375(2*n+1), A369070(#)]` -/
def P16759083395251148174.Spec : Prop :=
  ∀ n, P16759083395251148174.a n = A365889 (n + 1)

end A365889

/-! ## A365889.P7339142280801457156

`filter[A177713(n+1), A369070(#)]`
-/

namespace A365889.P7339142280801457156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177713 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369070 (f1 j).toNat = 1) n)

end

end A365889.P7339142280801457156

namespace A365889

/-- `filter[A177713(n+1), A369070(#)]` -/
def P7339142280801457156.Spec : Prop :=
  ∀ n, P7339142280801457156.a n = A365889 (n + 1)

end A365889

/-! ## A365889.P12183917549188887479

`∩[A177713(n+1), A342090(n+1)]`
-/

namespace A365889.P12183917549188887479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177713 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342090 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365889.P12183917549188887479

namespace A365889

/-- `∩[A177713(n+1), A342090(n+1)]` -/
def P12183917549188887479.Spec : Prop :=
  ∀ n, (P12183917549188887479.a n : ℤ) = A365889 (n + 1)

end A365889

/-! ## A365889.P5650759973059292528

`filter[A183147(n+1), A369070(#)]`
-/

namespace A365889.P5650759973059292528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183147 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369070 (f1 j).toNat = 1) n)

end

end A365889.P5650759973059292528

namespace A365889

/-- `filter[A183147(n+1), A369070(#)]` -/
def P5650759973059292528.Spec : Prop :=
  ∀ n, P5650759973059292528.a n = A365889 (n + 1)

end A365889

/-!
# A365890: Numbers k such that k and k+1 are both terms of A365889.

The programs for A365890, the canonical program `A365890.P835409852023182755` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365890 has offset 1).

The definition of A365890 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 478 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A365890.P835409852023182755

`∩[A365889(n+1)-1, A365889(n+1)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A365890

/-- `∩[A365889(n+1)-1, A365889(n+1)]` -/
def P835409852023182755.Spec : Prop :=
  ∀ n, (P835409852023182755.a n : ℤ) = A365890 (n + 1)

theorem P835409852023182755.correct : P835409852023182755.Spec := by
  intro n
  simp only [A365890, Nat.add_sub_cancel]

end A365890

/-! ## A365890.P7651180240454472625

`∩[A342090(n+1), A023443(A342090(n+1))]`
-/

namespace A365890.P7651180240454472625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342090 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A342090 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365890.P7651180240454472625

namespace A365890

/-- `∩[A342090(n+1), A023443(A342090(n+1))]` -/
def P7651180240454472625.Spec : Prop :=
  ∀ n, (P7651180240454472625.a n : ℤ) = A365890 (n + 1)

end A365890

/-!
# A365892: a(n) is the index of the n-th term of A365876 that includes at least one equation with at least one integer solution.

The programs for A365892, the canonical program `A365892.P14482851802269866717` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365892 has offset 1).

The definition of A365892 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365892.P14482851802269866717

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=1, a(1)=4, a(2)=9, a(3)=11, a(4)=20, a(5)=22`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A365892

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P14482851802269866717.Spec : Prop :=
  ∀ n, P14482851802269866717.a n = A365892 (n + 1)

theorem P14482851802269866717.correct : P14482851802269866717.Spec := by
  intro n
  simp only [A365892, Nat.add_sub_cancel]

end A365892

/-! ## A365892.P13474848820531948723

`∑[floor(Δ[n²]/n^and(1, n))]`
-/

namespace A365892.P13474848820531948723
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((f2 (n + 1) : ℤ) - (f2 n : ℤ) : ℚ) / (n ^ Nat.land 1 n : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365892.P13474848820531948723

namespace A365892

/-- `∑[floor(Δ[n²]/n^and(1, n))]` -/
def P13474848820531948723.Spec : Prop :=
  ∀ n, P13474848820531948723.a n = A365892 (n + 1)

end A365892

/-! ## A365892.P13044426469308425341

`∑[floor(record[xor(1, n)]/n^(n%2))]`
-/

namespace A365892.P13044426469308425341
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) : ℚ) / (n ^ (n % 2) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365892.P13044426469308425341

namespace A365892

/-- `∑[floor(record[xor(1, n)]/n^(n%2))]` -/
def P13044426469308425341.Spec : Prop :=
  ∀ n, P13044426469308425341.a n = A365892 (n + 1)

end A365892

/-! ## A365892.P12064266787350902839

`floor(∑[n+1]²/a(n-1))` with `a(0)=1, a(1)=4`
-/

namespace A365892.P12064266787350902839
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  ⌊(((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℚ) / (a (n - 1) : ℚ)⌋

end

end A365892.P12064266787350902839

namespace A365892

/-- `floor(∑[n+1]²/a(n-1))` -/
def P12064266787350902839.Spec : Prop :=
  ∀ n, P12064266787350902839.a n = A365892 (n + 1)

end A365892

/-! ## A365892.P2150429847064808569

`floor(∑[(n+1)^3]/floor(a(n-1)))` with `a(0)=1, a(1)=4`

`floor` is left out, it is the identity on integers.
-/

namespace A365892.P2150429847064808569
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 3

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (a (n - 1) : ℚ)⌋

end

end A365892.P2150429847064808569

namespace A365892

/-- `floor(∑[(n+1)^3]/floor(a(n-1)))` -/
def P2150429847064808569.Spec : Prop :=
  ∀ n, P2150429847064808569.a n = A365892 (n + 1)

end A365892

/-! ## A365892.P8782062733111619922

`floor(∑[n+1]/a(n-1)*∑[n+1])` with `a(0)=1, a(1)=4`
-/

namespace A365892.P8782062733111619922
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (a (n - 1) : ℚ) * ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ)⌋

end

end A365892.P8782062733111619922

namespace A365892

/-- `floor(∑[n+1]/a(n-1)*∑[n+1])` -/
def P8782062733111619922.Spec : Prop :=
  ∀ n, P8782062733111619922.a n = A365892 (n + 1)

end A365892

/-! ## A365892.P7013678982182384913

`A133263(n)+A022998(n)`
-/

namespace A365892.P7013678982182384913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133263 n + A022998 n

end

end A365892.P7013678982182384913

namespace A365892

/-- `A133263(n)+A022998(n)` -/
def P7013678982182384913.Spec : Prop :=
  ∀ n, P7013678982182384913.a n = A365892 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7013678982182384913.correct : P7013678982182384913.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A365892] [A365892.P7013678982182384913.a, A365892.P14482851802269866717.a] [A022998, A022998.P6062845442791183064.a, A133263, A133263.P2239587293626440969.a]

end A365892

/-! ## A365892.P4759792993657536632

`A265724(n)+A040001(n)`
-/

namespace A365892.P4759792993657536632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265724 n + A040001 n

end

end A365892.P4759792993657536632

namespace A365892

/-- `A265724(n)+A040001(n)` -/
def P4759792993657536632.Spec : Prop :=
  ∀ n, P4759792993657536632.a n = A365892 (n + 1)

end A365892

/-! ## A365892.P1276192211934701644

`A266725(n)+A114119(n)`
-/

namespace A365892.P1276192211934701644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266725 n + A114119 n

end

end A365892.P1276192211934701644

namespace A365892

/-- `A266725(n)+A114119(n)` -/
def P1276192211934701644.Spec : Prop :=
  ∀ n, P1276192211934701644.a n = A365892 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1276192211934701644.correct : P1276192211934701644.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A365892] [A365892.P1276192211934701644.a, A365892.P14482851802269866717.a] [A114119, A114119.P16562893999344117744.a, A266725, A266725.P17167430023848081612.a]

end A365892

/-! ## A365892.P1550164644044552073

`A266439(n)+A266438(n)`
-/

namespace A365892.P1550164644044552073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266439 n + A266438 n

end

end A365892.P1550164644044552073

namespace A365892

/-- `A266439(n)+A266438(n)` -/
def P1550164644044552073.Spec : Prop :=
  ∀ n, P1550164644044552073.a n = A365892 (n + 1)

end A365892

/-! ## A365892.P1038984986282689446

`A266977(n)+A266074(n)`
-/

namespace A365892.P1038984986282689446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266977 n + A266074 n

end

end A365892.P1038984986282689446

namespace A365892

/-- `A266977(n)+A266074(n)` -/
def P1038984986282689446.Spec : Prop :=
  ∀ n, P1038984986282689446.a n = A365892 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1038984986282689446.correct : P1038984986282689446.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A365892] [A365892.P1038984986282689446.a, A365892.P14482851802269866717.a] [A266074, A266074.P13498364541412967355.a, A266977, A266977.P6846625566273109342.a, A135276, A135276.P8884026556354225096.a]

end A365892

/-! ## A365892.P8135476534666537310

`A266596(n)+A059855(n+1)`
-/

namespace A365892.P8135476534666537310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266596 n + A059855 (n + 1)

end

end A365892.P8135476534666537310

namespace A365892

/-- `A266596(n)+A059855(n+1)` -/
def P8135476534666537310.Spec : Prop :=
  ∀ n, P8135476534666537310.a n = A365892 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8135476534666537310.correct : P8135476534666537310.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A365892] [A365892.P8135476534666537310.a, A365892.P14482851802269866717.a] [A059855, A059855.P6705084122665153925.a, A266596, A266596.P17890840503004473390.a]

end A365892

/-! ## A365892.P96319153843255807

`A266304(n)+A065475(n+1)`
-/

namespace A365892.P96319153843255807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266304 n + A065475 (n + 1)

end

end A365892.P96319153843255807

namespace A365892

/-- `A266304(n)+A065475(n+1)` -/
def P96319153843255807.Spec : Prop :=
  ∀ n, P96319153843255807.a n = A365892 (n + 1)

end A365892

/-! ## A365892.P7821593864706876539

`A237420(n)+A134869(n+1)`
-/

namespace A365892.P7821593864706876539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237420 n + A134869 (n + 1)

end

end A365892.P7821593864706876539

namespace A365892

/-- `A237420(n)+A134869(n+1)` -/
def P7821593864706876539.Spec : Prop :=
  ∀ n, P7821593864706876539.a n = A365892 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7821593864706876539.correct : P7821593864706876539.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A365892] [A365892.P7821593864706876539.a, A365892.P14482851802269866717.a] [A134869, A134869.P9057984702614790290.a, A237420, A237420.P18309215415516619502.a]

end A365892

/-! ## A365892.P13116832946853157366

`A128153(n)-A274681(n+1)`
-/

namespace A365892.P13116832946853157366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128153 n - A274681 (n + 1)

end

end A365892.P13116832946853157366

namespace A365892

/-- `A128153(n)-A274681(n+1)` -/
def P13116832946853157366.Spec : Prop :=
  ∀ n, P13116832946853157366.a n = A365892 (n + 1)

end A365892

/-! ## A365892.P6213183286520176462

`A133263(n)+n*A040001(n)`
-/

namespace A365892.P6213183286520176462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133263 n + (n : ℤ) * A040001 n

end

end A365892.P6213183286520176462

namespace A365892

/-- `A133263(n)+n*A040001(n)` -/
def P6213183286520176462.Spec : Prop :=
  ∀ n, P6213183286520176462.a n = A365892 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6213183286520176462.correct : P6213183286520176462.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A365892] [A365892.P6213183286520176462.a, A365892.P14482851802269866717.a] [A040001, A040001.P3736219326973752799.a, A133263, A133263.P2239587293626440969.a]

end A365892

/-! ## A365892.P17386298392992558434

`A128918(n+1)+A087156(n+1)`
-/

namespace A365892.P17386298392992558434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128918 (n + 1) + A087156 (n + 1)

end

end A365892.P17386298392992558434

namespace A365892

/-- `A128918(n+1)+A087156(n+1)` -/
def P17386298392992558434.Spec : Prop :=
  ∀ n, P17386298392992558434.a n = A365892 (n + 1)

end A365892

/-! ## A365892.P3245184768437472687

`A225126(n+1)+A080827(n+1)`
-/

namespace A365892.P3245184768437472687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225126 (n + 1) + A080827 (n + 1)

end

end A365892.P3245184768437472687

namespace A365892

/-- `A225126(n+1)+A080827(n+1)` -/
def P3245184768437472687.Spec : Prop :=
  ∀ n, P3245184768437472687.a n = A365892 (n + 1)

end A365892

/-! ## A365892.P11502780342761876588

`A114113(n+1)+A141310(n)-1`
-/

namespace A365892.P11502780342761876588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114113 (n + 1) + (A141310 n - 1)

end

end A365892.P11502780342761876588

namespace A365892

/-- `A114113(n+1)+A141310(n)-1` -/
def P11502780342761876588.Spec : Prop :=
  ∀ n, P11502780342761876588.a n = A365892 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11502780342761876588.correct : P11502780342761876588.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A365892] [A365892.P11502780342761876588.a, A365892.P14482851802269866717.a] [A114113, A114113.P17370459495528090053.a, A141310, A141310.P2179789103957121271.a]

end A365892

/-! ## A365892.P4412439605009476885

`A373662(n+1)-A135528(n+1)`
-/

namespace A365892.P4412439605009476885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373662 (n + 1) - A135528 (n + 1)

end

end A365892.P4412439605009476885

namespace A365892

/-- `A373662(n+1)-A135528(n+1)` -/
def P4412439605009476885.Spec : Prop :=
  ∀ n, P4412439605009476885.a n = A365892 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4412439605009476885.correct : P4412439605009476885.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A365892] [A365892.P4412439605009476885.a, A365892.P14482851802269866717.a] [A135528, A135528.P8377050497892956090.a, A373662, A373662.P2274753980416107293.a]

end A365892

/-!
# A365894: Expansion of e.g.f. exp( Sum_{k>=0} x^(3*k+4) / (3*k+4)! ).

The programs for A365894, there is no canonical definition to state claims against.
-/

/-! ## A365894.P5142081912237521174

`∑{#}[n, (-1)^(n-#)*C(n, #)*A333881(#)]`
-/

namespace A365894.P5142081912237521174
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A333881 k : ℚ)

end

end A365894.P5142081912237521174

/-! ## A365894.P6908861646817971286

`∑{#}[A365913(n), #%2]`
-/

namespace A365894.P6908861646817971286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365913 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, k % 2

end

end A365894.P6908861646817971286

/-! ## A365894.P12411876643184641920

`A004525(A365913(n))`
-/

namespace A365894.P12411876643184641920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A365913 n).toNat

end

end A365894.P12411876643184641920

/-! ## A365894.P13080408059887643612

`A004526(A365913(n)+1)`
-/

namespace A365894.P13080408059887643612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A365913 n + 1).toNat

end

end A365894.P13080408059887643612

/-! ## A365894.P11893189469242582314

`A076837(A239915(n))`
-/

namespace A365894.P11893189469242582314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076837 (A239915 n).toNat

end

end A365894.P11893189469242582314

/-!
# A365895: Expansion of e.g.f. exp( Sum_{k>=0} x^(5*k+4) / (5*k+4)! ).

The programs for A365895, there is no canonical definition to state claims against.
-/

/-! ## A365895.P12733216657811152338

`A093411(A365914(n))`
-/

namespace A365895.P12733216657811152338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093411 (A365914 n).toNat

end

end A365895.P12733216657811152338

/-! ## A365895.P7714510350124882055

`∏{e}[A180164(3*n+2)+n, #!]-1`
-/

namespace A365895.P7714510350124882055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180164 (3 * n + 2) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorial (Nat.factorization (f1 n).natAbs p) : ℕ) : ℤ) - 1

end

end A365895.P7714510350124882055

/-! ## A365895.P11105344941433029594

`A020735((3*a(n-1)+4)²)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=0, a(4)=1, a(5)=0, a(6)=0, a(7)=0`
-/

namespace A365895.P11105344941433029594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 0, 1, 0, 0, 0] fun n a =>
  A020735 ((3 * a (n - 1) + 4) ^ 2).toNat

end

end A365895.P11105344941433029594

/-! ## A365895.P17705422503434290863

`A357136(A006196(n))`
-/

namespace A365895.P17705422503434290863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357136 (A006196 n).toNat

end

end A365895.P17705422503434290863

/-! ## A365895.P7945572130230899044

`A219481(A154956(n))`
-/

namespace A365895.P7945572130230899044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219481 (A154956 n).toNat

end

end A365895.P7945572130230899044

/-!
# A365896: Expansion of e.g.f. exp( Sum_{k>=0} x^(2*k+5) / (2*k+5)! ).

The programs for A365896, there is no canonical definition to state claims against.
-/

/-! ## A365896.P5347449262302988302

`A004525(A365915(n))`
-/

namespace A365896.P5347449262302988302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A365915 n).toNat

end

end A365896.P5347449262302988302

/-! ## A365896.P6310552553207096454

`A004526(A365915(n)+1)`
-/

namespace A365896.P6310552553207096454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A365915 n + 1).toNat

end

end A365896.P6310552553207096454

/-! ## A365896.P6545959370807804110

`A057979(A365915(n)+1)`
-/

namespace A365896.P6545959370807804110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 (A365915 n + 1).toNat

end

end A365896.P6545959370807804110

/-! ## A365896.P13462235717649570005

`A038572(lcm(2, A365915(n)))`
-/

namespace A365896.P13462235717649570005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038572 (Int.lcm 2 (A365915 n))

end

end A365896.P13462235717649570005

/-!
# A365897: Expansion of e.g.f. exp( Sum_{k>=0} x^(3*k+5) / (3*k+5)! ).

The programs for A365897, there is no canonical definition to state claims against.
-/

/-! ## A365897.P15354871339403562376

`A004525(A365916(n))`
-/

namespace A365897.P15354871339403562376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A365916 n).toNat

end

end A365897.P15354871339403562376

/-! ## A365897.P1943468131791980596

`A004526(A365916(n)+1)`
-/

namespace A365897.P1943468131791980596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A365916 n + 1).toNat

end

end A365897.P1943468131791980596

/-! ## A365897.P3863495823412924769

`A057979(A365916(n)+1)`
-/

namespace A365897.P3863495823412924769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 (A365916 n + 1).toNat

end

end A365897.P3863495823412924769

/-! ## A365897.P18154487207993934505

`A245710(A365916(n)+2)`
-/

namespace A365897.P18154487207993934505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245710 (A365916 n + 2).toNat

end

end A365897.P18154487207993934505

/-! ## A365897.P10791586198988175381

`A026741(lcm(2, A365916(n)))`
-/

namespace A365897.P10791586198988175381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (Int.lcm 2 (A365916 n))

end

end A365897.P10791586198988175381

/-!
# A365898: Expansion of e.g.f. exp( Sum_{k>=0} x^(4*k+5) / (4*k+5)! ).

The programs for A365898, there is no canonical definition to state claims against.
-/

/-! ## A365898.P7539171420308505236

`∑{#}[n, (-1)^(n-#)*C(n, #)*A306347(#)]`
-/

namespace A365898.P7539171420308505236
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A306347 k : ℚ)

end

end A365898.P7539171420308505236

/-! ## A365898.P11121862545727892811

`A004525(A365917(n))`
-/

namespace A365898.P11121862545727892811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A365917 n).toNat

end

end A365898.P11121862545727892811

/-! ## A365898.P16542462157692594501

`A004526(A365917(n)+1)`
-/

namespace A365898.P16542462157692594501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A365917 n + 1).toNat

end

end A365898.P16542462157692594501

/-! ## A365898.P909052956189377690

`A140106(3+A365917(n))`
-/

namespace A365898.P909052956189377690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140106 (3 + A365917 n).toNat

end

end A365898.P909052956189377690

