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
import Seq.B000.C046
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
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B008.C000
import Seq.B009.C000
import Seq.B010.C000
import Seq.B011.C000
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A174300: a(n) = ceiling(n!*exp(-n)).

The programs for A174300, the canonical program `A174300.P9251800451030879861` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174300 has offset 0).

The definition of A174300 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ceil(n!*exp(-n))` (program `A174300.P9251800451030879861`, by `A174300.P9251800451030879861.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A174300.P9251800451030879861

`ceil(n!*exp(-n))`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174300

/-- `ceil(n!*exp(-n))` -/
def P9251800451030879861.Spec : Prop :=
  ∀ n, P9251800451030879861.a n = A174300 n

theorem P9251800451030879861.correct : P9251800451030879861.Spec := by
  intro n
  simp only [A174300]

end A174300

/-! ## A174300.P5865764819546929438

`ceil(n!/exp(n))`
-/

namespace A174300.P5865764819546929438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.factorial n : ℝ) / Real.exp (n : ℝ)⌉

end

end A174300.P5865764819546929438

namespace A174300

/-- `ceil(n!/exp(n))` -/
def P5865764819546929438.Spec : Prop :=
  ∀ n, P5865764819546929438.a n = A174300 n

end A174300

/-! ## A174300.P5583421282970861982

`ceil(A000142(n)/exp(n))`
-/

namespace A174300.P5583421282970861982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A000142 n : ℝ) / Real.exp (n : ℝ)⌉

end

end A174300.P5583421282970861982

namespace A174300

/-- `ceil(A000142(n)/exp(n))` -/
def P5583421282970861982.Spec : Prop :=
  ∀ n, P5583421282970861982.a n = A174300 n

end A174300

/-! ## A174300.P4355160959900944772

`A174299(n)+A057427(n)`
-/

namespace A174300.P4355160959900944772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174299 n + A057427 n

end

end A174300.P4355160959900944772

namespace A174300

/-- `A174299(n)+A057427(n)` -/
def P4355160959900944772.Spec : Prop :=
  ∀ n, P4355160959900944772.a n = A174300 n

end A174300

/-! ## A174300.P17711524224763599867

`A178334(n)+A174299(n)`
-/

namespace A174300.P17711524224763599867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178334 n + A174299 n

end

end A174300.P17711524224763599867

namespace A174300

/-- `A178334(n)+A174299(n)` -/
def P17711524224763599867.Spec : Prop :=
  ∀ n, P17711524224763599867.a n = A174300 n

end A174300

/-!
# A174301: A symmetrical triangle: T(n,k) = binomial(n, k)*if(floor(n/2) greater than or equal to k then 4^k, otherwise 4^(n-k)).

The programs for A174301, the canonical program `A174301.P7482083887196883669` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174301 has offset 0).

The definition of A174301 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5151 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A174301.P6585389236601195411

`A144464(n)²*C(row(n), col(n))`
-/

namespace A174301.P6585389236601195411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144464 n ^ 2 * (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ)

end

end A174301.P6585389236601195411

namespace A174301

/-- `A144464(n)²*C(row(n), col(n))` -/
def P6585389236601195411.Spec : Prop :=
  ∀ n, P6585389236601195411.a n = A174301 n

end A174301

/-! ## A174301.P7482083887196883669

`A007318(n)*A152716(n)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A174301

/-- `A007318(n)*A152716(n)` -/
def P7482083887196883669.Spec : Prop :=
  ∀ n, P7482083887196883669.a n = A174301 n

theorem P7482083887196883669.correct : P7482083887196883669.Spec := by
  intro n
  simp only [A174301]

end A174301

/-! ## A174301.P15248739877841492764

`A038208(n)/A116588(n)`
-/

namespace A174301.P15248739877841492764
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038208 n : ℚ) / (A116588 n : ℚ)

end

end A174301.P15248739877841492764

namespace A174301

/-- `A038208(n)/A116588(n)` -/
def P15248739877841492764.Spec : Prop :=
  ∀ n, P15248739877841492764.a n = (A174301 n : ℚ)

end A174301

/-! ## A174301.P14169026633784710732

`gcd(A013611(n), A013628(n))`
-/

namespace A174301.P14169026633784710732
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A013611 n) (A013628 n)

end

end A174301.P14169026633784710732

namespace A174301

/-- `gcd(A013611(n), A013628(n))` -/
def P14169026633784710732.Spec : Prop :=
  ∀ n, (P14169026633784710732.a n : ℤ) = A174301 n

end A174301

/-! ## A174301.P3205048300681365668

`gcd(A038222(n), A038231(n))`
-/

namespace A174301.P3205048300681365668
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A038222 n) (A038231 n)

end

end A174301.P3205048300681365668

namespace A174301

/-- `gcd(A038222(n), A038231(n))` -/
def P3205048300681365668.Spec : Prop :=
  ∀ n, (P3205048300681365668.a n : ℤ) = A174301 n

end A174301

/-! ## A174301.P15934623113053874584

`gcd(A038233(n), A038246(n))`
-/

namespace A174301.P15934623113053874584
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A038233 n) (A038246 n)

end

end A174301.P15934623113053874584

namespace A174301

/-- `gcd(A038233(n), A038246(n))` -/
def P15934623113053874584.Spec : Prop :=
  ∀ n, (P15934623113053874584.a n : ℤ) = A174301 n

end A174301

/-! ## A174301.P14534981546787801035

`A144464(n)²*A007318(n)`
-/

namespace A174301.P14534981546787801035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144464 n ^ 2 * A007318 n

end

end A174301.P14534981546787801035

namespace A174301

/-- `A144464(n)²*A007318(n)` -/
def P14534981546787801035.Spec : Prop :=
  ∀ n, P14534981546787801035.a n = A174301 n

end A174301

/-! ## A174301.P7245321799791041523

`4^A004197(n)*A007318(n)`
-/

namespace A174301.P7245321799791041523
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) ^ (A004197 n : ℤ) * (A007318 n : ℚ)

end

end A174301.P7245321799791041523

namespace A174301

/-- `4^A004197(n)*A007318(n)` -/
def P7245321799791041523.Spec : Prop :=
  ∀ n, P7245321799791041523.a n = (A174301 n : ℚ)

end A174301

/-! ## A174301.P4918507435863885951

`A000302(A004197(n))*A007318(n)`
-/

namespace A174301.P4918507435863885951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000302 (A004197 n).toNat * A007318 n

end

end A174301.P4918507435863885951

namespace A174301

/-- `A000302(A004197(n))*A007318(n)` -/
def P4918507435863885951.Spec : Prop :=
  ∀ n, P4918507435863885951.a n = A174301 n

end A174301

/-! ## A174301.P3262867840803929864

`A038208(n)/A011782(A143182(n))`
-/

namespace A174301.P3262867840803929864
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038208 n : ℚ) / (A011782 (A143182 n).toNat : ℚ)

end

end A174301.P3262867840803929864

namespace A174301

/-- `A038208(n)/A011782(A143182(n))` -/
def P3262867840803929864.Spec : Prop :=
  ∀ n, P3262867840803929864.a n = (A174301 n : ℚ)

end A174301

/-! ## A174301.P330957996967395603

`A007318(n)*A011782(A157454(n+1))`
-/

namespace A174301.P330957996967395603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A011782 (A157454 (n + 1)).toNat

end

end A174301.P330957996967395603

namespace A174301

/-- `A007318(n)*A011782(A157454(n+1))` -/
def P330957996967395603.Spec : Prop :=
  ∀ n, P330957996967395603.a n = A174301 n

end A174301

/-! ## A174301.P7803644430678360858

`A000079(2*A004197(n))*A007318(n)`
-/

namespace A174301.P7803644430678360858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (2 * A004197 n).toNat * A007318 n

end

end A174301.P7803644430678360858

namespace A174301

/-- `A000079(2*A004197(n))*A007318(n)` -/
def P7803644430678360858.Spec : Prop :=
  ∀ n, P7803644430678360858.a n = A174301 n

end A174301

/-! ## A174301.P2151431356327246902

`gcd(A013611(n), A013625(n))`
-/

namespace A174301.P2151431356327246902
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A013611 n) (A013625 n)

end

end A174301.P2151431356327246902

namespace A174301

/-- `gcd(A013611(n), A013625(n))` -/
def P2151431356327246902.Spec : Prop :=
  ∀ n, (P2151431356327246902.a n : ℤ) = A174301 n

end A174301

/-! ## A174301.P687617543126839578

`gcd(A038239(n), A038270(n))`
-/

namespace A174301.P687617543126839578
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A038239 n) (A038270 n)

end

end A174301.P687617543126839578

namespace A174301

/-- `gcd(A038239(n), A038270(n))` -/
def P687617543126839578.Spec : Prop :=
  ∀ n, (P687617543126839578.a n : ℤ) = A174301 n

end A174301

/-! ## A174301.P3783272847495067051

`gcd(A038231(n)+A038230(n), A038230(n))`
-/

namespace A174301.P3783272847495067051
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A038231 n + A038230 n) (A038230 n)

end

end A174301.P3783272847495067051

namespace A174301

/-- `gcd(A038231(n)+A038230(n), A038230(n))` -/
def P3783272847495067051.Spec : Prop :=
  ∀ n, (P3783272847495067051.a n : ℤ) = A174301 n

end A174301

/-! ## A174301.P4204765469297056885

`gcd(A038230(n), A038241(n))`
-/

namespace A174301.P4204765469297056885
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A038230 n) (A038241 n)

end

end A174301.P4204765469297056885

namespace A174301

/-- `gcd(A038230(n), A038241(n))` -/
def P4204765469297056885.Spec : Prop :=
  ∀ n, (P4204765469297056885.a n : ℤ) = A174301 n

end A174301

/-! ## A174301.P6541723652483330129

`gcd(A038318(n), A038327(n))`
-/

namespace A174301.P6541723652483330129
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A038318 n) (A038327 n)

end

end A174301.P6541723652483330129

namespace A174301

/-- `gcd(A038318(n), A038327(n))` -/
def P6541723652483330129.Spec : Prop :=
  ∀ n, (P6541723652483330129.a n : ℤ) = A174301 n

end A174301

/-!
# A174302: Riordan array ((1-x^2c(x)^2)/(1-xc(x)-x^2c(x)^2),xc(x)), c(x) the g.f. of A000108.

The programs for A174302, there is no canonical definition to state claims against.
-/

/-! ## A174302.P9035833315130768069

`A108074(n)-A220136(A002385(n+5))`
-/

namespace A174302.P9035833315130768069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108074 n - A220136 (A002385 (n + 5)).toNat

end

end A174302.P9035833315130768069

/-! ## A174302.P8217671644388888683

`A065708(A189175(n))`
-/

namespace A174302.P8217671644388888683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065708 (A189175 n).toNat

end

end A174302.P8217671644388888683

/-! ## A174302.P1485837167453776577

`A143824(A117265(n))`
-/

namespace A174302.P1485837167453776577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143824 (A117265 n).toNat

end

end A174302.P1485837167453776577

/-! ## A174302.P15333966785352943323

`A111470(A171486(n))`
-/

namespace A174302.P15333966785352943323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111470 (A171486 n).toNat

end

end A174302.P15333966785352943323

/-! ## A174302.P9396883427790369359

`A401834(A127743(n+1))`
-/

namespace A174302.P9396883427790369359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401834 (A127743 (n + 1)).toNat

end

end A174302.P9396883427790369359

/-!
# A174303: A symmetrical triangle: T(n,k) = A008292(n+1, k) * f(n,k), where f(n,k) = 2^k when floor(n/2) >= k, otherwise 2^(n-k).

The programs for A174303, the canonical program `A174303.P17748859711421626888` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174303 has offset 0).

The definition of A174303 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2174 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A174303.P10952204162067422056

`A008292(1+n)*A144464(n)`
-/

namespace A174303.P10952204162067422056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008292 (1 + n) * A144464 n

end

end A174303.P10952204162067422056

namespace A174303

/-- `A008292(1+n)*A144464(n)` -/
def P10952204162067422056.Spec : Prop :=
  ∀ n, P10952204162067422056.a n = A174303 n

end A174303

/-! ## A174303.P38222444466580618

`A123125(comp[∑[n]])*A144464(n)`
-/

namespace A174303.P38222444466580618
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123125 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) * A144464 n

end

end A174303.P38222444466580618

namespace A174303

/-- `A123125(comp[∑[n]])*A144464(n)` -/
def P38222444466580618.Spec : Prop :=
  ∀ n, P38222444466580618.a n = A174303 n

end A174303

/-! ## A174303.P9472062344529054847

`ceil(A176200(n)/2)*A144464(n)`
-/

namespace A174303.P9472062344529054847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A176200 n : ℚ) / 2⌉ * A144464 n

end

end A174303.P9472062344529054847

namespace A174303

/-- `ceil(A176200(n)/2)*A144464(n)` -/
def P9472062344529054847.Spec : Prop :=
  ∀ n, P9472062344529054847.a n = A174303 n

end A174303

/-! ## A174303.P441728359042042707

`(A176204(n)+3)/4*A144464(n)`
-/

namespace A174303.P441728359042042707
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A176204 n + 3 : ℚ) / 4 * (A144464 n : ℚ)

end

end A174303.P441728359042042707

namespace A174303

/-- `(A176204(n)+3)/4*A144464(n)` -/
def P441728359042042707.Spec : Prop :=
  ∀ n, P441728359042042707.a n = (A174303 n : ℚ)

end A174303

/-! ## A174303.P582934369830433169

`A000079(A004197(n))*A008292(n+1)`
-/

namespace A174303.P582934369830433169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A004197 n).toNat * A008292 (n + 1)

end

end A174303.P582934369830433169

namespace A174303

/-- `A000079(A004197(n))*A008292(n+1)` -/
def P582934369830433169.Spec : Prop :=
  ∀ n, P582934369830433169.a n = A174303 n

end A174303

/-! ## A174303.P6288361996049695922

`A008292(n+1)*A011782(A003983(n+1))`
-/

namespace A174303.P6288361996049695922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008292 (n + 1) * A011782 (A003983 (n + 1)).toNat

end

end A174303.P6288361996049695922

namespace A174303

/-- `A008292(n+1)*A011782(A003983(n+1))` -/
def P6288361996049695922.Spec : Prop :=
  ∀ n, P6288361996049695922.a n = A174303 n

end A174303

/-! ## A174303.P17748859711421626888

`gcd(A059268(n), A130321(n))*A008292(n+1)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A174303

/-- `gcd(A059268(n), A130321(n))*A008292(n+1)` -/
def P17748859711421626888.Spec : Prop :=
  ∀ n, P17748859711421626888.a n = A174303 n

theorem P17748859711421626888.correct : P17748859711421626888.Spec := by
  intro n
  simp only [A174303]

end A174303

/-! ## A174303.P4381009000840239990

`gcd(A142075(n+1), A154693(n))`
-/

namespace A174303.P4381009000840239990
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A142075 (n + 1)) (A154693 n)

end

end A174303.P4381009000840239990

namespace A174303

/-- `gcd(A142075(n+1), A154693(n))` -/
def P4381009000840239990.Spec : Prop :=
  ∀ n, (P4381009000840239990.a n : ℤ) = A174303 n

end A174303

/-! ## A174303.P466790265290020993

`A008292(n+1)*A252463(A152714(n))`
-/

namespace A174303.P466790265290020993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008292 (n + 1) * A252463 (A152714 n).toNat

end

end A174303.P466790265290020993

namespace A174303

/-- `A008292(n+1)*A252463(A152714(n))` -/
def P466790265290020993.Spec : Prop :=
  ∀ n, P466790265290020993.a n = A174303 n

end A174303

/-! ## A174303.P14902228361740249897

`A008292(n+1)/A144463(n)*A174301(n)`
-/

namespace A174303.P14902228361740249897
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008292 (n + 1) : ℚ) / (A144463 n : ℚ) * (A174301 n : ℚ)

end

end A174303.P14902228361740249897

namespace A174303

/-- `A008292(n+1)/A144463(n)*A174301(n)` -/
def P14902228361740249897.Spec : Prop :=
  ∀ n, P14902228361740249897.a n = (A174303 n : ℚ)

end A174303

/-!
# A174304: Values of the family of polynomials y=x^n-1 at point x = discriminant of y.

The programs for A174304, there is no canonical definition to state claims against.
-/

/-! ## A174304.P2295465318425815122

`A174305(n+1)-2`
-/

namespace A174304.P2295465318425815122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174305 (n + 1) - 2

end

end A174304.P2295465318425815122

/-! ## A174304.P13541687891494248458

`A086783(n+1)^(n+1)-1`
-/

namespace A174304.P13541687891494248458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086783 (n + 1) ^ (n + 1) - 1

end

end A174304.P13541687891494248458

/-!
# A174305: Values of the family of polynomials y = x^n + 1 at point x = discriminant of y.

The programs for A174305, there is no canonical definition to state claims against.
-/

/-! ## A174305.P14478881605728742492

`A174304(n+1)+2`
-/

namespace A174305.P14478881605728742492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174304 (n + 1) + 2

end

end A174305.P14478881605728742492

/-! ## A174305.P8360308730024868143

`A086783(n+1)^(n+1)+1`
-/

namespace A174305.P8360308730024868143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086783 (n + 1) ^ (n + 1) + 1

end

end A174305.P8360308730024868143

/-!
# A174309: Value of the polynomial y = (x^(2n-1) + 1)/(x + 1) at the point x = discriminant of y.

The programs for A174309, there is no canonical definition to state claims against.
-/

/-! ## A174309.P6732151423206914414

`A174310(Δ[n²])`
-/

namespace A174309.P6732151423206914414
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174310 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A174309.P6732151423206914414

/-!
# A174312: a(n) = 32*n.

The programs for A174312, the canonical program `A174312.P11653571981913251909` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174312 has offset 0).

The definition of A174312 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `32*n` (program `A174312.P11653571981913251909`, by `A174312.P11653571981913251909.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A174312.P11653571981913251909

`32*n`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174312

/-- `32*n` -/
def P11653571981913251909.Spec : Prop :=
  ∀ n, (P11653571981913251909.a n : ℤ) = A174312 n

theorem P11653571981913251909.correct : P11653571981913251909.Spec := by
  intro n
  simp only [A174312]

end A174312

/-!
# A174313: Number of n-step walks on hexagonal lattice (no points repeated, no adjacent points unless consecutive in path).

The programs for A174313, there is no canonical definition to state claims against.
-/

/-! ## A174313.P1277595599930753201

`Δ[A261728(∑[A001394(n)])]`
-/

namespace A174313.P1277595599930753201
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001394 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261728 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A174313.P1277595599930753201

/-! ## A174313.P129100207244293619

`A001394(n+1)/A289131(A034651(n))`
-/

namespace A174313.P129100207244293619
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001394 (n + 1) : ℚ) / (A289131 (A034651 n).toNat : ℚ)

end

end A174313.P129100207244293619

/-!
# A174314: Sequence given by a(0)=1, a(1)=2 and the recurrence relation: a(n)=a(abs(floor(0.5*n-a(n-2)))) for n>=2.

The programs for A174314, the canonical program `A174314.P7206966931773622237` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174314 has offset 0).

The definition of A174314 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A174314.P7206966931773622237

`a(abs(a(n-2)-floor(n/2)))` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174314

/-- `a(abs(a(n-2)-floor(n/2)))` -/
def P7206966931773622237.Spec : Prop :=
  ∀ n, (P7206966931773622237.a n : ℤ) = A174314 n

theorem P7206966931773622237.correct : P7206966931773622237.Spec := by
  intro n
  simp only [A174314]

end A174314

/-! ## A174314.P14583605784369058581

`a(floor(n/2-a(n-2)))` with `a(0)=1, a(1)=2, a(2)=1, a(3)=2`
-/

namespace A174314.P14583605784369058581
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1, 2] fun n a =>
  a ⌊(n : ℚ) / 2 - (a (n - 2) : ℚ)⌋.toNat

end

end A174314.P14583605784369058581

namespace A174314

/-- `a(floor(n/2-a(n-2)))` -/
def P14583605784369058581.Spec : Prop :=
  ∀ n, (P14583605784369058581.a n : ℤ) = A174314 n

end A174314

/-! ## A174314.P4738030572711822766

`a(ceil((n-1)/2)-a(n-2))` with `a(0)=1, a(1)=2, a(2)=1, a(3)=2`
-/

namespace A174314.P4738030572711822766
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1, 2] fun n a =>
  a (⌈((n : ℤ) - 1 : ℚ) / 2⌉ - (a (n - 2) : ℤ)).toNat

end

end A174314.P4738030572711822766

namespace A174314

/-- `a(ceil((n-1)/2)-a(n-2))` -/
def P4738030572711822766.Spec : Prop :=
  ∀ n, (P4738030572711822766.a n : ℤ) = A174314 n

end A174314

/-! ## A174314.P894678378001206255

`a(n-a(n-2)-A110654(n))` with `a(0)=1, a(1)=2, a(2)=1, a(3)=2`
-/

namespace A174314.P894678378001206255
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1, 2] fun n a =>
  a ((n : ℤ) - (a (n - 2) : ℤ) - A110654 n).toNat

end

end A174314.P894678378001206255

namespace A174314

/-- `a(n-a(n-2)-A110654(n))` -/
def P894678378001206255.Spec : Prop :=
  ∀ n, (P894678378001206255.a n : ℤ) = A174314 n

end A174314

/-! ## A174314.P13887439217302577540

`A000034(A094343(4*n+5)%A105356(A105356(n+3)))`
-/

namespace A174314.P13887439217302577540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (Int.tmod (A094343 (4 * n + 5)) (A105356 (A105356 (n + 3)).toNat)).toNat

end

end A174314.P13887439217302577540

namespace A174314

/-- `A000034(A094343(4*n+5)%A105356(A105356(n+3)))` -/
def P13887439217302577540.Spec : Prop :=
  ∀ n, P13887439217302577540.a n = A174314 n

end A174314

/-!
# A174316: Sequence defined by a(0)=a(1)=a(2)=1, a(3)=2, a(4)=6 and the formula a(n)=2^(n-2)+2 for n>=5.

The programs for A174316, the canonical program `A174316.P11170115667094848486` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174316 has offset 0).

The definition of A174316 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174316.P11170115667094848486

`ogf((1-2x+x^3+2x^4-4x^5)/(1-3x+2x^2))`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174316

/-- `ogf((1-2x+x^3+2x^4-4x^5)/(1-3x+2x^2))` -/
def P11170115667094848486.Spec : Prop :=
  ∀ n, P11170115667094848486.a n = A174316 n

theorem P11170115667094848486.correct : P11170115667094848486.Spec := by
  intro n
  simp only [A174316]

end A174316

/-! ## A174316.P1265653562963340310

`or(round(2^(n-2)), round(atan(n+12)))`
-/

namespace A174316.P1265653562963340310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - 2 : ℤ))) (SequenceMachineLib.roundAway (Real.arctan (n + 12 : ℝ)))

end

end A174316.P1265653562963340310

namespace A174316

/-- `or(round(2^(n-2)), round(atan(n+12)))` -/
def P1265653562963340310.Spec : Prop :=
  ∀ n, P1265653562963340310.a n = A174316 n

end A174316

/-! ## A174316.P2736844991354840979

`or(ceil(atan(sqrt(n)))!, round(2^(n-2)))`
-/

namespace A174316.P2736844991354840979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (Nat.factorial ⌈Real.arctan (Real.sqrt (n : ℝ))⌉.toNat : ℤ) (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - 2 : ℤ)))

end

end A174316.P2736844991354840979

namespace A174316

/-- `or(ceil(atan(sqrt(n)))!, round(2^(n-2)))` -/
def P2736844991354840979.Spec : Prop :=
  ∀ n, P2736844991354840979.a n = A174316 n

end A174316

/-! ## A174316.P2218285264179276703

`2*(a(n-1)-1)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2, a(4)=6`
-/

namespace A174316.P2218285264179276703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 2, 6] fun n a =>
  2 * (a (n - 1) - 1)

end

end A174316.P2218285264179276703

namespace A174316

/-- `2*(a(n-1)-1)` -/
def P2218285264179276703.Spec : Prop :=
  ∀ n, P2218285264179276703.a n = A174316 n

/-- Found by the tactic `generating_function`. -/
theorem P2218285264179276703.correct : P2218285264179276703.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174316, Nat.add_sub_cancel, A174316.P2218285264179276703.a, A174316.P11170115667094848486.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A174316

/-! ## A174316.P14495659631757018736

`or(ceil(atan(sqrt(n))), Δ[round(2^(n-2))])`
-/

namespace A174316.P14495659631757018736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - 2 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ⌈Real.arctan (Real.sqrt (n : ℝ))⌉ (f1 (n + 1) - f1 n)

end

end A174316.P14495659631757018736

namespace A174316

/-- `or(ceil(atan(sqrt(n))), Δ[round(2^(n-2))])` -/
def P14495659631757018736.Spec : Prop :=
  ∀ n, P14495659631757018736.a n = A174316 n

end A174316

/-!
# A174317: a(0)=1, a(1)=2, a(2)=1; for n>2, a(n) = 7*2^(n-3)-2.

The programs for A174317, the canonical program `A174317.P14275896808837969391` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174317 has offset 0).

The definition of A174317 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174317.P14275896808837969391

`ogf((1-x-3x^2+6x^3-x^4)/(1-3x+2x^2))`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174317

/-- `ogf((1-x-3x^2+6x^3-x^4)/(1-3x+2x^2))` -/
def P14275896808837969391.Spec : Prop :=
  ∀ n, P14275896808837969391.a n = A174317 n

theorem P14275896808837969391.correct : P14275896808837969391.Spec := by
  intro n
  simp only [A174317]

end A174317

/-! ## A174317.P8996385071320259342

`∑[ogf((-1+x+3x^2-6x^3+x^4)/(-1+2x))]`
-/

namespace A174317.P8996385071320259342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -3, 6, -1] [1, -2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174317.P8996385071320259342

namespace A174317

/-- `∑[ogf((-1+x+3x^2-6x^3+x^4)/(-1+2x))]` -/
def P8996385071320259342.Spec : Prop :=
  ∀ n, P8996385071320259342.a n = A174317 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8996385071320259342.correct : P8996385071320259342.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174317, Nat.add_sub_cancel, A174317.P8996385071320259342.f1, A174317.P8996385071320259342.a, A174317.P14275896808837969391.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -1, -3, 6, -1] [1, -3, 2] [1] [1, -3, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -1, -3, 6, -1] [1, -2] [1] [1, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A174317

/-! ## A174317.P12239742317725739274

`2*(a(n-1)+1)` with `a(0)=1, a(1)=2, a(2)=1, a(3)=5`
-/

namespace A174317.P12239742317725739274
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1, 5] fun n a =>
  2 * (a (n - 1) + 1)

end

end A174317.P12239742317725739274

namespace A174317

/-- `2*(a(n-1)+1)` -/
def P12239742317725739274.Spec : Prop :=
  ∀ n, (P12239742317725739274.a n : ℤ) = A174317 n

/-- Found by the tactic `generating_function`. -/
theorem P12239742317725739274.correct : P12239742317725739274.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174317, Nat.add_sub_cancel, A174317.P12239742317725739274.a, A174317.P14275896808837969391.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A174317

/-! ## A174317.P11831689954143120709

`lcm(2, a(n-1)+1)` with `a(0)=1, a(1)=2, a(2)=1, a(3)=5, a(4)=12`
-/

namespace A174317.P11831689954143120709
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1, 5, 12] fun n a =>
  Nat.lcm 2 (a (n - 1) + 1)

end

end A174317.P11831689954143120709

namespace A174317

/-- `lcm(2, a(n-1)+1)` -/
def P11831689954143120709.Spec : Prop :=
  ∀ n, (P11831689954143120709.a n : ℤ) = A174317 n

end A174317

/-! ## A174317.P8504218268200155619

`4-2*(1-a(n-1))` with `a(0)=1, a(1)=2, a(2)=1, a(3)=5`
-/

namespace A174317.P8504218268200155619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 1, 5] fun n a =>
  4 - 2 * (1 - a (n - 1))

end

end A174317.P8504218268200155619

namespace A174317

/-- `4-2*(1-a(n-1))` -/
def P8504218268200155619.Spec : Prop :=
  ∀ n, P8504218268200155619.a n = A174317 n

/-- Found by the tactic `generating_function`. -/
theorem P8504218268200155619.correct : P8504218268200155619.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174317, Nat.add_sub_cancel, A174317.P8504218268200155619.a, A174317.P14275896808837969391.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A174317

/-! ## A174317.P12030131221869390872

`a(n-1)+a(n-1)+2` with `a(0)=1, a(1)=2, a(2)=1, a(3)=5`
-/

namespace A174317.P12030131221869390872
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1, 5] fun n a =>
  a (n - 1) + (a (n - 1) + 2)

end

end A174317.P12030131221869390872

namespace A174317

/-- `a(n-1)+a(n-1)+2` -/
def P12030131221869390872.Spec : Prop :=
  ∀ n, (P12030131221869390872.a n : ℤ) = A174317 n

/-- Found by the tactic `generating_function`. -/
theorem P12030131221869390872.correct : P12030131221869390872.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174317, Nat.add_sub_cancel, A174317.P12030131221869390872.a, A174317.P14275896808837969391.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A174317

/-! ## A174317.P5518784355633187006

`a(n-1)-floor(n/(2-n)-a(n-1))` with `a(0)=1, a(1)=2, a(2)=1`
-/

namespace A174317.P5518784355633187006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 1] fun n a =>
  a (n - 1) - ⌊(n : ℚ) / (2 - (n : ℤ) : ℚ) - (a (n - 1) : ℚ)⌋

end

end A174317.P5518784355633187006

namespace A174317

/-- `a(n-1)-floor(n/(2-n)-a(n-1))` -/
def P5518784355633187006.Spec : Prop :=
  ∀ n, P5518784355633187006.a n = A174317 n

end A174317

/-! ## A174317.P17054240643692254975

`A247188(n)+A002260(A027379(n))`
-/

namespace A174317.P17054240643692254975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247188 n + A002260 (A027379 n).toNat

end

end A174317.P17054240643692254975

namespace A174317

/-- `A247188(n)+A002260(A027379(n))` -/
def P17054240643692254975.Spec : Prop :=
  ∀ n, P17054240643692254975.a n = A174317 n

end A174317

/-!
# A174318: a(n) = ceiling(n!/e) with e = A001113 = exp(1).

The programs for A174318, the canonical program `A174318.P5722969084882067827` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174318 has offset 0).

The definition of A174318 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ceil(n!/e)` (program `A174318.P5722969084882067827`, by `A174318.P5722969084882067827.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A174318.P5722969084882067827

`ceil(n!/e)`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174318

/-- `ceil(n!/e)` -/
def P5722969084882067827.Spec : Prop :=
  ∀ n, P5722969084882067827.a n = A174318 n

theorem P5722969084882067827.correct : P5722969084882067827.Spec := by
  intro n
  simp only [A174318]

end A174318

/-! ## A174318.P3978354808315081935

`ceil(n!*exp(-1))`
-/

namespace A174318.P3978354808315081935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.factorial n : ℝ) * Real.exp (-1 : ℝ)⌉

end

end A174318.P3978354808315081935

namespace A174318

/-- `ceil(n!*exp(-1))` -/
def P3978354808315081935.Spec : Prop :=
  ∀ n, P3978354808315081935.a n = A174318 n

end A174318

/-! ## A174318.P12533326922498799154

`n*a(n-1)+1-gcd(n, n%2)` with `a(0)=1`
-/

namespace A174318.P12533326922498799154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) * a (n - 1) + (1 - (Nat.gcd n (n % 2) : ℤ))

end

end A174318.P12533326922498799154

namespace A174318

/-- `n*a(n-1)+1-gcd(n, n%2)` -/
def P12533326922498799154.Spec : Prop :=
  ∀ n, P12533326922498799154.a n = A174318 n

end A174318

/-! ## A174318.P4881590278864178973

`or(1, A000166(n))`
-/

namespace A174318.P4881590278864178973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A000166 n)

end

end A174318.P4881590278864178973

namespace A174318

/-- `or(1, A000166(n))` -/
def P4881590278864178973.Spec : Prop :=
  ∀ n, P4881590278864178973.a n = A174318 n

end A174318

/-! ## A174318.P1475190751864145155

`or(1, abs(A182386(n)))`
-/

namespace A174318.P1475190751864145155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 |A182386 n|

end

end A174318.P1475190751864145155

namespace A174318

/-- `or(1, abs(A182386(n)))` -/
def P1475190751864145155.Spec : Prop :=
  ∀ n, P1475190751864145155.a n = A174318 n

end A174318

/-! ## A174318.P509212332848751153

`or(1, A008290(∑[n]))`
-/

namespace A174318.P509212332848751153
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A008290 (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A174318.P509212332848751153

namespace A174318

/-- `or(1, A008290(∑[n]))` -/
def P509212332848751153.Spec : Prop :=
  ∀ n, P509212332848751153.a n = A174318 n

end A174318

/-! ## A174318.P18190689282146753455

`or(1, A068106(∑[n]))`
-/

namespace A174318.P18190689282146753455
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A068106 (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A174318.P18190689282146753455

namespace A174318

/-- `or(1, A068106(∑[n]))` -/
def P18190689282146753455.Spec : Prop :=
  ∀ n, P18190689282146753455.a n = A174318 n

end A174318

/-! ## A174318.P5746618153469486850

`(A212291(n)+1)/2`
-/

namespace A174318.P5746618153469486850
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A212291 n + 1 : ℚ) / 2

end

end A174318.P5746618153469486850

namespace A174318

/-- `(A212291(n)+1)/2` -/
def P5746618153469486850.Spec : Prop :=
  ∀ n, P5746618153469486850.a n = (A174318 n : ℚ)

end A174318

/-! ## A174318.P2550299304895177627

`A008290(A084263(n))+1`
-/

namespace A174318.P2550299304895177627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008290 (A084263 n).toNat + 1

end

end A174318.P2550299304895177627

namespace A174318

/-- `A008290(A084263(n))+1` -/
def P2550299304895177627.Spec : Prop :=
  ∀ n, P2550299304895177627.a n = A174318 n

end A174318

/-! ## A174318.P18224021300972196332

`A098825(A084265(n)-1)`
-/

namespace A174318.P18224021300972196332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098825 (A084265 n - 1).toNat

end

end A174318.P18224021300972196332

namespace A174318

/-- `A098825(A084265(n)-1)` -/
def P18224021300972196332.Spec : Prop :=
  ∀ n, P18224021300972196332.a n = A174318 n

end A174318

/-!
# A174319: Number of n-step self-avoiding walks on the simple cubic lattice having no pair of nonconsecutive vertices that are adjacent in the lattice.

The programs for A174319, there is no canonical definition to state claims against.
-/

/-! ## A174319.P17712892395386285730

`A040000(n)*A118339(n+1)`
-/

namespace A174319.P17712892395386285730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A118339 (n + 1)

end

end A174319.P17712892395386285730

/-! ## A174319.P826313898134552099

`A036452(n+1)*A118339(n+1)`
-/

namespace A174319.P826313898134552099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036452 (n + 1) * A118339 (n + 1)

end

end A174319.P826313898134552099

/-! ## A174319.P14757777544452242855

`A036453(n+1)*A118339(n+1)`
-/

namespace A174319.P14757777544452242855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036453 (n + 1) * A118339 (n + 1)

end

end A174319.P14757777544452242855

/-! ## A174319.P8849339473280136348

`(A057427(n)+1)*A118339(n+1)`
-/

namespace A174319.P8849339473280136348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A057427 n + 1) * A118339 (n + 1)

end

end A174319.P8849339473280136348

/-! ## A174319.P388219082989379413

`A118339(n+1)*A242253(n+1)`
-/

namespace A174319.P388219082989379413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118339 (n + 1) * A242253 (n + 1)

end

end A174319.P388219082989379413

/-!
# A174320: A determinant sequence of a matrix recursion: x(n)=x(n-1).(2*I-A.x(n-1)).

The programs for A174320, there is no canonical definition to state claims against.
-/

/-! ## A174320.P8352581941202308561

`record[A001945(2^val(n+1, 2))]`
-/

namespace A174320.P8352581941202308561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001945 (2 ^ SequenceMachineLib.valuation (n + 1) 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174320.P8352581941202308561

/-! ## A174320.P9301195229125585607

`A001945(A146541(n))`
-/

namespace A174320.P9301195229125585607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001945 (A146541 n).toNat

end

end A174320.P9301195229125585607

/-!
# A174321: Index of the smallest prime greater than (6n+1)^2.

The programs for A174321, the canonical program `A174321.P612213315116284694` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174321 has offset 0).

The definition of A174321 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A151800, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A174321.P612213315116284694

`A000720(A151800(A016922(n)))`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A174321

/-- `A000720(A151800(A016922(n)))` -/
def P612213315116284694.Spec : Prop :=
  ∀ n, P612213315116284694.a n = A174321 n

theorem P612213315116284694.correct : P612213315116284694.Spec := by
  intro n
  simp only [A174321]

end A174321

/-! ## A174321.P10250397153341245882

`A038107(6*n+1)+1`
-/

namespace A174321.P10250397153341245882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038107 (6 * n + 1) + 1

end

end A174321.P10250397153341245882

namespace A174321

/-- `A038107(6*n+1)+1` -/
def P10250397153341245882.Spec : Prop :=
  ∀ n, P10250397153341245882.a n = A174321 n

end A174321

/-! ## A174321.P10608124038120633010

`A220506(A017545(n))+1`
-/

namespace A174321.P10608124038120633010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220506 (A017545 n).toNat + 1

end

end A174321.P10608124038120633010

namespace A174321

/-- `A220506(A017545(n))+1` -/
def P10608124038120633010.Spec : Prop :=
  ∀ n, P10608124038120633010.a n = A174321 n

end A174321

/-! ## A174321.P2913750218684960687

`1+A000720((6*n+1)²)`
-/

namespace A174321.P2913750218684960687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A000720 ((6 * n + 1) ^ 2)

end

end A174321.P2913750218684960687

namespace A174321

/-- `1+A000720((6*n+1)²)` -/
def P2913750218684960687.Spec : Prop :=
  ∀ n, P2913750218684960687.a n = A174321 n

end A174321

/-! ## A174321.P16616069479220153231

`A000720(record[(gcd(6, 1-n)+n)²])+1`
-/

namespace A174321.P16616069479220153231
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Int.gcd 6 (1 - (n : ℤ)) + n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) + 1

end

end A174321.P16616069479220153231

namespace A174321

/-- `A000720(record[(gcd(6, 1-n)+n)²])+1` -/
def P16616069479220153231.Spec : Prop :=
  ∀ n, P16616069479220153231.a n = A174321 n

end A174321

/-! ## A174321.P4615042584492351418

`A000720(record[(lcm(4, n+1)-(n+3))²])+1`
-/

namespace A174321.P4615042584492351418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.lcm 4 (n + 1) : ℤ) - (n + 3 : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat + 1

end

end A174321.P4615042584492351418

namespace A174321

/-- `A000720(record[(lcm(4, n+1)-(n+3))²])+1` -/
def P4615042584492351418.Spec : Prop :=
  ∀ n, P4615042584492351418.a n = A174321 n

end A174321

/-! ## A174321.P9724947948969142410

`A000720(A016922(n))+1`
-/

namespace A174321.P9724947948969142410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A016922 n).toNat + 1

end

end A174321.P9724947948969142410

namespace A174321

/-- `A000720(A016922(n))+1` -/
def P9724947948969142410.Spec : Prop :=
  ∀ n, P9724947948969142410.a n = A174321 n

end A174321

/-!
# A174322: a(n) is the smallest n-digit number with exactly 4 divisors.

The programs for A174322, there is no canonical definition to state claims against.
-/

/-! ## A174322.P13607461955280502306

`abs(1-n)+abs(A098449(n+1)-n)+1`
-/

namespace A174322.P13607461955280502306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (n : ℤ)| + (|A098449 (n + 1) - (n : ℤ)| + 1)

end

end A174322.P13607461955280502306

/-! ## A174322.P4609602847087684452

`A098449(1+n)+A000038(n)`
-/

namespace A174322.P4609602847087684452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098449 (1 + n) + A000038 n

end

end A174322.P4609602847087684452

/-! ## A174322.P12704929047811615299

`A098449(1+n)+2*A151934(n)`
-/

namespace A174322.P12704929047811615299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098449 (1 + n) + 2 * A151934 n

end

end A174322.P12704929047811615299

/-! ## A174322.P7279243184506635690

`A098449(n+1)+A048298(n²+2)`
-/

namespace A174322.P7279243184506635690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098449 (n + 1) + A048298 (n ^ 2 + 2)

end

end A174322.P7279243184506635690

/-! ## A174322.P14496730068920640943

`A098449(n+1)+A014197(2*n+1)`
-/

namespace A174322.P14496730068920640943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098449 (n + 1) + A014197 (2 * n + 1)

end

end A174322.P14496730068920640943

/-! ## A174322.P14671910518252183463

`A098449(n+1)+A033322(3*n+1)`
-/

namespace A174322.P14671910518252183463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098449 (n + 1) + A033322 (3 * n + 1)

end

end A174322.P14671910518252183463

/-! ## A174322.P8705624398282632893

`A098449(n+1)+C(2, A006128(n+1))`
-/

namespace A174322.P8705624398282632893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098449 (n + 1) + (Nat.choose 2 (A006128 (n + 1)).toNat : ℤ)

end

end A174322.P8705624398282632893

/-! ## A174322.P11745182299398605779

`A098449(n+1)+A002088(C(2, 2*n+1))`
-/

namespace A174322.P11745182299398605779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098449 (n + 1) + A002088 (Nat.choose 2 (2 * n + 1))

end

end A174322.P11745182299398605779

/-! ## A174322.P5712369243235875173

`A098449(n+1)+A030107(C(2, 2*n+1))`
-/

namespace A174322.P5712369243235875173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098449 (n + 1) + A030107 (Nat.choose 2 (2 * n + 1))

end

end A174322.P5712369243235875173

/-! ## A174322.P10764492464513710591

`A098449(n+1)+A001105(A151934(n))`
-/

namespace A174322.P10764492464513710591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098449 (n + 1) + A001105 (A151934 n).toNat

end

end A174322.P10764492464513710591

/-!
# A174323: Numbers n such that omega(Fibonacci(n)) is a square.

The programs for A174323, there is no canonical definition to state claims against.
-/

/-! ## A174323.P2187366750324266638

`record[A010052(A022307(n+1))*n+1]`
-/

namespace A174323.P2187366750324266638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (A022307 (n + 1)).toNat * (n : ℤ) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174323.P2187366750324266638

/-! ## A174323.P17353289196425750319

`eq[A000007(n), A053186(A022307(n))]`
-/

namespace A174323.P17353289196425750319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053186 (A022307 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A174323.P17353289196425750319

/-! ## A174323.P13055035631148456324

`eq[A000038(n), A053186(A022307(n))]`
-/

namespace A174323.P13055035631148456324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053186 (A022307 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A174323.P13055035631148456324

/-! ## A174323.P4703365336773001386

`eq[A010052(A022307(n)), A057427(n)]`
-/

namespace A174323.P4703365336773001386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (A022307 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A174323.P4703365336773001386

/-! ## A174323.P829860436114921964

`eq[A038573(n)%2, A010052(A022307(n))]`
-/

namespace A174323.P829860436114921964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A038573 n) 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (A022307 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A174323.P829860436114921964

/-! ## A174323.P15849717528487000596

`eq[A175298(n)%2, A010052(A022307(n))]`
-/

namespace A174323.P15849717528487000596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A175298 n) 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (A022307 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A174323.P15849717528487000596

/-! ## A174323.P4394938610371959247

`eq[A014963(43*(n+1)), A010052(A022307(n))]`
-/

namespace A174323.P4394938610371959247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (43 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (A022307 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A174323.P4394938610371959247

/-!
# A174324: a(n) = 3F0(-n,-n+1,-n+2;;-1/2) = n!*(n-1)!*2^(1-n)* 1F2(-n+2;2,3;-2), where nFm(;;) are generalized hypergeometric series.

The programs for A174324, there is no canonical definition to state claims against.
-/

/-! ## A174324.P6705829066656981999

`A113232(A332669(3*n+2)+1)`
-/

namespace A174324.P6705829066656981999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113232 (A332669 (3 * n + 2) + 1).toNat

end

end A174324.P6705829066656981999

/-!
# A174325: Trisection A061037(3*n-2) of the Balmer spectrum numerators extended to negative indices.

The programs for A174325, the canonical program `A174325.P13294489136803051695` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174325 has offset 0).

The definition of A174325 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174325.P13294489136803051695

`ogf((-3x+3x^2+45x^3+6x^4+174x^5+54x^6+222x^7+12x^8+117x^9+15x^10+21x^11)/(1-3x^4+3x^8-x^12))`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174325

/-- `ogf((-3x+3x^2+45x^3+6x^4+174x^5+54x^6+222x^7+12x^8+117x^9+15x^10+21x^11)/(1-3x^4+3x^8-x^12))` -/
def P13294489136803051695.Spec : Prop :=
  ∀ n, P13294489136803051695.a n = A174325 n

theorem P13294489136803051695.correct : P13294489136803051695.Spec := by
  intro n
  simp only [A174325]

end A174325

/-! ## A174325.P14171404086078609093

`A181318(3*n)-A188134(3*n)`
-/

namespace A174325.P14171404086078609093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181318 (3 * n) - A188134 (3 * n)

end

end A174325.P14171404086078609093

namespace A174325

/-- `A181318(3*n)-A188134(3*n)` -/
def P14171404086078609093.Spec : Prop :=
  ∀ n, P14171404086078609093.a n = A174325 n

end A174325

/-! ## A174325.P16761840866174422460

`A061037(3*n+2)-6*A188134(n)`
-/

namespace A174325.P16761840866174422460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061037 (3 * n + 2) - 6 * A188134 n

end

end A174325.P16761840866174422460

namespace A174325

/-- `A061037(3*n+2)-6*A188134(n)` -/
def P16761840866174422460.Spec : Prop :=
  ∀ n, P16761840866174422460.a n = A174325 n

end A174325

/-! ## A174325.P15363340137755522792

`2*A181318(3*n)-A061037(3*n+2)`
-/

namespace A174325.P15363340137755522792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A181318 (3 * n) - A061037 (3 * n + 2)

end

end A174325.P15363340137755522792

namespace A174325

/-- `2*A181318(3*n)-A061037(3*n+2)` -/
def P15363340137755522792.Spec : Prop :=
  ∀ n, P15363340137755522792.a n = A174325 n

end A174325

/-! ## A174325.P16707407366410876956

`A026741(A026741(3*n))²-A188134(3*n)`
-/

namespace A174325.P16707407366410876956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A026741 (3 * n)).toNat ^ 2 - A188134 (3 * n)

end

end A174325.P16707407366410876956

namespace A174325

/-- `A026741(A026741(3*n))²-A188134(3*n)` -/
def P16707407366410876956.Spec : Prop :=
  ∀ n, P16707407366410876956.a n = A174325 n

end A174325

/-!
# A174326: Exactly one of 3^n +- 2^n is prime.

The programs for A174326, there is no canonical definition to state claims against.
-/

/-! ## A174326.P3025677939539477113

`A283653(n+1)-char[1]`
-/

namespace A174326.P3025677939539477113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283653 (n + 1) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A174326.P3025677939539477113

/-! ## A174326.P14269594964543892848

`A283653(n+1)/A141044(n)`
-/

namespace A174326.P14269594964543892848
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A283653 (n + 1) : ℚ) / (A141044 n : ℚ)

end

end A174326.P14269594964543892848

/-! ## A174326.P1208727298268340009

`A283653(n+1)/A373565(n)`
-/

namespace A174326.P1208727298268340009
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A283653 (n + 1) : ℚ) / (A373565 n : ℚ)

end

end A174326.P1208727298268340009

/-! ## A174326.P11625411735853956673

`gcd(A283653(n+1), A326168(n))`
-/

namespace A174326.P11625411735853956673
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A283653 (n + 1)) (A326168 n)

end

end A174326.P11625411735853956673

/-! ## A174326.P15756751664211551412

`A283971(A283653(n+1))`
-/

namespace A174326.P15756751664211551412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283971 (A283653 (n + 1)).toNat

end

end A174326.P15756751664211551412

/-!
# A174327: Conjecturally, even numbers n such that every even number greater than n has more decompositions as the sum of two primes.

The programs for A174327, there is no canonical definition to state claims against.
-/

/-! ## A174327.P18109932869534511980

`record[2*A135733(A331301(n+1))]`
-/

namespace A174327.P18109932869534511980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A135733 (A331301 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174327.P18109932869534511980

/-! ## A174327.P3656460768613252212

`record[A000954(n)]`
-/

namespace A174327.P3656460768613252212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000954 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174327.P3656460768613252212

/-! ## A174327.P17264283846054404121

`A000954(A174328(n+1))`
-/

namespace A174327.P17264283846054404121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000954 (A174328 (n + 1)).toNat

end

end A174327.P17264283846054404121

/-! ## A174327.P11395005288982688840

`A056636(A174328(n+2)-1)`
-/

namespace A174327.P11395005288982688840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056636 (A174328 (n + 2) - 1).toNat

end

end A174327.P11395005288982688840

/-! ## A174327.P5422852786040670250

`record[A056636(n)%A056636(n+2)]`
-/

namespace A174327.P5422852786040670250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A056636 n) (A056636 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174327.P5422852786040670250

/-!
# A174328: The number of decompositions into the sum of two primes for the numbers in A174327.

The programs for A174328, there is no canonical definition to state claims against.
-/

/-! ## A174328.P5527321726141750065

`eq[2*A135733(1+n), A000954(n)]`
-/

namespace A174328.P5527321726141750065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A135733 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000954 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A174328.P5527321726141750065

/-! ## A174328.P4144809839218662196

`eq[A000954(n), A056636(n)]`
-/

namespace A174328.P4144809839218662196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000954 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056636 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A174328.P4144809839218662196

/-! ## A174328.P15893294939783035162

`eq[0, A056636(n)%A352298(n)]`
-/

namespace A174328.P15893294939783035162
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A056636 n) (A352298 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A174328.P15893294939783035162

/-! ## A174328.P7052817462509576587

`A045917(record[A000954(n)/2])`
-/

namespace A174328.P7052817462509576587
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000954 n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045917 (SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))).toNat

end

end A174328.P7052817462509576587

/-! ## A174328.P1813156222989481762

`A002375(A174327(n+1)/2)`
-/

namespace A174328.P1813156222989481762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002375 (SequenceMachineLib.roundAway ((A174327 (n + 1) : ℚ) / 2)).toNat

end

end A174328.P1813156222989481762

/-! ## A174328.P18202889139726536352

`A190353(record[A000954(n)])`
-/

namespace A174328.P18202889139726536352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000954 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190353 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A174328.P18202889139726536352

/-!
# A174331: n such that tau(Fibonacci(n)) is a perfect square.

The programs for A174331, there is no canonical definition to state claims against.
-/

/-! ## A174331.P14951654558454304360

`eq[1, A000005(A063375(n+1))%2]+1`
-/

namespace A174331.P14951654558454304360
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000005 (A063375 (n + 1)).toNat) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A174331.P14951654558454304360

/-! ## A174331.P12652009351054319336

`eq[2, gcd(2, A105307(n+1))]+1`
-/

namespace A174331.P12652009351054319336
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A105307 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A174331.P12652009351054319336

/-! ## A174331.P5836570089113275570

`eq[1, A010052(A063375(n+1))]+1`
-/

namespace A174331.P5836570089113275570
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (A063375 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A174331.P5836570089113275570

/-! ## A174331.P873732826469213358

`record[A000027(n+1)*A010052(A063375(n+1))]`
-/

namespace A174331.P873732826469213358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) * A010052 (A063375 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174331.P873732826469213358

/-! ## A174331.P13121255102367383948

`record[A010052(A063375(n+1))*A028242(2*n)]`
-/

namespace A174331.P13121255102367383948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (A063375 (n + 1)).toNat * A028242 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174331.P13121255102367383948

/-!
# A174332: Least prime q of which prime(n) is a proper binary substring.

The programs for A174332, there is no canonical definition to state claims against.
-/

/-! ## A174332.P15514625011464259655

`A208238(A000040(1+n))`
-/

namespace A174332.P15514625011464259655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208238 (A000040 (1 + n)).toNat

end

end A174332.P15514625011464259655

/-!
# A174333: a(n) = 61*n^2.

The programs for A174333, the canonical program `A174333.P12370012609681175695` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174333 has offset 0).

The definition of A174333 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `61*n²` (program `A174333.P12370012609681175695`, by `A174333.P12370012609681175695.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A174333.P12370012609681175695

`61*n²`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174333

/-- `61*n²` -/
def P12370012609681175695.Spec : Prop :=
  ∀ n, (P12370012609681175695.a n : ℤ) = A174333 n

theorem P12370012609681175695.correct : P12370012609681175695.Spec := by
  intro n
  simp only [A174333]

end A174333

/-!
# A174334: a(n) = 73*n^2.

The programs for A174334, the canonical program `A174334.P6456733787142349074` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174334 has offset 0).

The definition of A174334 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `73*n²` (program `A174334.P6456733787142349074`, by `A174334.P6456733787142349074.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A174334.P6456733787142349074

`73*n²`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174334

/-- `73*n²` -/
def P6456733787142349074.Spec : Prop :=
  ∀ n, (P6456733787142349074.a n : ℤ) = A174334 n

theorem P6456733787142349074.correct : P6456733787142349074.Spec := by
  intro n
  simp only [A174334]

end A174334

/-!
# A174335: Upper bound in enumerating what majority decisions are possible with possible abstaining.

The programs for A174335, the canonical program `A174335.P8667116596545799743` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174335 has offset 0).

The definition of A174335 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174335.P8667116596545799743

`16*n^3*n!`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174335

/-- `16*n^3*n!` -/
def P8667116596545799743.Spec : Prop :=
  ∀ n, (P8667116596545799743.a n : ℤ) = A174335 n

theorem P8667116596545799743.correct : P8667116596545799743.Spec := by
  intro n
  simp only [A174335]

end A174335

/-! ## A174335.P4335634380743567710

`16*A091363(n)`
-/

namespace A174335.P4335634380743567710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  16 * A091363 n

end

end A174335.P4335634380743567710

namespace A174335

/-- `16*A091363(n)` -/
def P4335634380743567710.Spec : Prop :=
  ∀ n, P4335634380743567710.a n = A174335 n

/-- Found by the tactic `unfold_references`. -/
theorem P4335634380743567710.correct : P4335634380743567710.Spec := by
  intro n
  simp only [A174335, Nat.add_sub_cancel, A174335.P4335634380743567710.a, A174335.P8667116596545799743.a, A091363, A091363.P12255685773322272690.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A174335

/-! ## A174335.P6870499719536251603

`16*A000578(n)*A000142(n)`
-/

namespace A174335.P6870499719536251603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  16 * A000578 n * A000142 n

end

end A174335.P6870499719536251603

namespace A174335

/-- `16*A000578(n)*A000142(n)` -/
def P6870499719536251603.Spec : Prop :=
  ∀ n, P6870499719536251603.a n = A174335 n

/-- Found by the tactic `unfold_references`. -/
theorem P6870499719536251603.correct : P6870499719536251603.Spec := by
  intro n
  simp only [A174335, Nat.add_sub_cancel, A174335.P6870499719536251603.a, A174335.P8667116596545799743.a, A000142, A000142.P3272619076580183195.a, A000578, A000578.P12162961755414704816.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A174335

/-! ## A174335.P16590720201833097122

`16*n^3*n!`
-/

namespace A174335.P16590720201833097122
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  16 * (n ^ 3 * Nat.factorial n)

end

end A174335.P16590720201833097122

namespace A174335

/-- `16*n^3*n!` -/
def P16590720201833097122.Spec : Prop :=
  ∀ n, (P16590720201833097122.a n : ℤ) = A174335 n

/-- Found by the tactic `unfold_ring`. -/
theorem P16590720201833097122.correct : P16590720201833097122.Spec := by
  intro n
  simp only [A174335, Nat.add_sub_cancel, A174335.P16590720201833097122.a, A174335.P8667116596545799743.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A174335

/-! ## A174335.P14626782372164268418

`(4*n)²*Δ[n!]`
-/

namespace A174335.P14626782372164268418
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((4 * n) ^ 2 : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A174335.P14626782372164268418

namespace A174335

/-- `(4*n)²*Δ[n!]` -/
def P14626782372164268418.Spec : Prop :=
  ∀ n, P14626782372164268418.a n = A174335 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P14626782372164268418.correct : P14626782372164268418.Spec := by
  intro n
  simp only [A174335, Nat.add_sub_cancel, A174335.P14626782372164268418.f1, A174335.P14626782372164268418.a, A174335.P8667116596545799743.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A174335

/-! ## A174335.P4680124020663986625

`(4*n)²*n!*n`
-/

namespace A174335.P4680124020663986625
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (4 * n) ^ 2 * Nat.factorial n * n

end

end A174335.P4680124020663986625

namespace A174335

/-- `(4*n)²*n!*n` -/
def P4680124020663986625.Spec : Prop :=
  ∀ n, (P4680124020663986625.a n : ℤ) = A174335 n

/-- Found by the tactic `unfold_ring`. -/
theorem P4680124020663986625.correct : P4680124020663986625.Spec := by
  intro n
  simp only [A174335, Nat.add_sub_cancel, A174335.P4680124020663986625.a, A174335.P8667116596545799743.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A174335

/-! ## A174335.P10874954173749232329

`4*n*n!*4*n*n`
-/

namespace A174335.P10874954173749232329
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n * Nat.factorial n * 4 * n * n

end

end A174335.P10874954173749232329

namespace A174335

/-- `4*n*n!*4*n*n` -/
def P10874954173749232329.Spec : Prop :=
  ∀ n, (P10874954173749232329.a n : ℤ) = A174335 n

/-- Found by the tactic `unfold_ring`. -/
theorem P10874954173749232329.correct : P10874954173749232329.Spec := by
  intro n
  simp only [A174335, Nat.add_sub_cancel, A174335.P10874954173749232329.a, A174335.P8667116596545799743.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A174335

/-! ## A174335.P10037085749105122657

`(2*n)²*Δ[n*a(n-1)]` with `a(0)=4`
-/

namespace A174335.P10037085749105122657
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4] fun n f1 =>
  n * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n) ^ 2 : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A174335.P10037085749105122657

namespace A174335

/-- `(2*n)²*Δ[n*a(n-1)]` -/
def P10037085749105122657.Spec : Prop :=
  ∀ n, P10037085749105122657.a n = A174335 n

end A174335

/-! ## A174335.P8716115929298436275

`2*A000142(n)*A016743(n)`
-/

namespace A174335.P8716115929298436275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000142 n * A016743 n)

end

end A174335.P8716115929298436275

namespace A174335

/-- `2*A000142(n)*A016743(n)` -/
def P8716115929298436275.Spec : Prop :=
  ∀ n, P8716115929298436275.a n = A174335 n

/-- Found by the tactic `unfold_references`. -/
theorem P8716115929298436275.correct : P8716115929298436275.Spec := by
  intro n
  simp only [A174335, Nat.add_sub_cancel, A174335.P8716115929298436275.a, A174335.P8667116596545799743.a, A000142, A000142.P3272619076580183195.a, A016743, A016743.P7621108068918767533.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A174335

/-! ## A174335.P9441991284407304985

`A000142(n)*A033431(2*n)`
-/

namespace A174335.P9441991284407304985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n * A033431 (2 * n)

end

end A174335.P9441991284407304985

namespace A174335

/-- `A000142(n)*A033431(2*n)` -/
def P9441991284407304985.Spec : Prop :=
  ∀ n, P9441991284407304985.a n = A174335 n

/-- Found by the tactic `unfold_references`. -/
theorem P9441991284407304985.correct : P9441991284407304985.Spec := by
  intro n
  simp only [A174335, Nat.add_sub_cancel, A174335.P9441991284407304985.a, A174335.P8667116596545799743.a, A000142, A000142.P3272619076580183195.a, A033431, A033431.P14261726496554658204.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A174335

/-!
# A174336: a(n) = the smallest n-digit number with exactly 5 divisors, or 0 if no such number exists.

The programs for A174336, there is no canonical definition to state claims against.
-/

/-! ## A174336.P11834476650541933891

`record[A090482(A334299(n))²²]`
-/

namespace A174336.P11834476650541933891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A090482 (A334299 n).toNat ^ 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174336.P11834476650541933891

/-! ## A174336.P7017723273820321769

`record[A297934(A001748(n+1))²²]`
-/

namespace A174336.P7017723273820321769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A297934 (A001748 (n + 1)).toNat ^ 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174336.P7017723273820321769

/-!
# A174337: a(n) = 94*n^2.

The programs for A174337, the canonical program `A174337.P12878813934606119776` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174337 has offset 0).

The definition of A174337 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `94*n²` (program `A174337.P12878813934606119776`, by `A174337.P12878813934606119776.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A174337.P12878813934606119776

`94*n²`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174337

/-- `94*n²` -/
def P12878813934606119776.Spec : Prop :=
  ∀ n, (P12878813934606119776.a n : ℤ) = A174337 n

theorem P12878813934606119776.correct : P12878813934606119776.Spec := by
  intro n
  simp only [A174337]

end A174337

/-!
# A174338: a(n) = 97*n^2.

The programs for A174338, the canonical program `A174338.P726745204243272927` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174338 has offset 0).

The definition of A174338 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `97*n²` (program `A174338.P726745204243272927`, by `A174338.P726745204243272927.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A174338.P726745204243272927

`97*n²`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174338

/-- `97*n²` -/
def P726745204243272927.Spec : Prop :=
  ∀ n, (P726745204243272927.a n : ℤ) = A174338 n

theorem P726745204243272927.correct : P726745204243272927.Spec := by
  intro n
  simp only [A174338]

end A174338

/-!
# A174339: a(n) = 109*n^2.

The programs for A174339, the canonical program `A174339.P4398183822078760161` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174339 has offset 0).

The definition of A174339 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `109*n²` (program `A174339.P4398183822078760161`, by `A174339.P4398183822078760161.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A174339.P4398183822078760161

`109*n²`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174339

/-- `109*n²` -/
def P4398183822078760161.Spec : Prop :=
  ∀ n, (P4398183822078760161.a n : ℤ) = A174339 n

theorem P4398183822078760161.correct : P4398183822078760161.Spec := by
  intro n
  simp only [A174339]

end A174339

/-!
# A174340: a(n) = mu(Fibonacci(n)), where mu is the Moebius function A008683, n >=1.

The programs for A174340, the canonical program `A174340.P15059880175067187029` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174340 has offset 1).

The definition of A174340 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A008683(A000045(n+1))` (program `A174340.P15059880175067187029`, by `A174340.P15059880175067187029.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A174340.P15059880175067187029

`A008683(A000045(n+1))`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A174340

/-- `A008683(A000045(n+1))` -/
def P15059880175067187029.Spec : Prop :=
  ∀ n, P15059880175067187029.a n = A174340 (n + 1)

theorem P15059880175067187029.correct : P15059880175067187029.Spec := by
  intro n
  simp only [A174340, Nat.add_sub_cancel]

end A174340

/-! ## A174340.P14002164074163462787

`∏{e}[A000045(1+n), -floor(1/#)]`
-/

namespace A174340.P14002164074163462787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (-⌊1 / (Nat.factorization (f1 n).natAbs p : ℚ)⌋)

end

end A174340.P14002164074163462787

namespace A174340

/-- `∏{e}[A000045(1+n), -floor(1/#)]` -/
def P14002164074163462787.Spec : Prop :=
  ∀ n, P14002164074163462787.a n = A174340 (n + 1)

end A174340

/-! ## A174340.P7844484069945865568

`A092152(A278245(n+1))`
-/

namespace A174340.P7844484069945865568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092152 (A278245 (n + 1)).toNat

end

end A174340.P7844484069945865568

namespace A174340

/-- `A092152(A278245(n+1))` -/
def P7844484069945865568.Spec : Prop :=
  ∀ n, P7844484069945865568.a n = A174340 (n + 1)

end A174340

/-!
# A174342: Denominator of ( A164555(n)/A027642(n) + 1/(n+1) ).

The programs for A174342, there is no canonical definition to state claims against.
-/

/-! ## A174342.P12776701951170447363

`A309132(n+1)/(n+1)*A027642(n)`
-/

namespace A174342.P12776701951170447363
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A309132 (n + 1) : ℚ) / (n + 1 : ℚ) * (A027642 n : ℚ)

end

end A174342.P12776701951170447363

/-! ## A174342.P1099182733907314362

`gcd(n+1, A309132(n+1))*A050932(n)`
-/

namespace A174342.P1099182733907314362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (n + 1 : ℤ) (A309132 (n + 1)) : ℤ) * A050932 n

end

end A174342.P1099182733907314362

/-! ## A174342.P3136047978527035857

`A019554(A309132(1+n))*A050932(n)`
-/

namespace A174342.P3136047978527035857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019554 (A309132 (1 + n)).toNat * A050932 n

end

end A174342.P3136047978527035857

/-! ## A174342.P16297958149982459222

`A019554(lcm(A050932(n), A309132(n+1)))`
-/

namespace A174342.P16297958149982459222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019554 (Int.lcm (A050932 n) (A309132 (n + 1)))

end

end A174342.P16297958149982459222

/-!
# A174343: Primes p such that p^3+p^2+15*p+18 is also prime.

The programs for A174343, there is no canonical definition to state claims against.
-/

/-! ## A174343.P70859540985294580

`A176180(A032805(n+1))`
-/

namespace A174343.P70859540985294580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176180 (A032805 (n + 1)).toNat

end

end A174343.P70859540985294580

/-! ## A174343.P330347406987660231

`∩[A271367(n+1), A360799(n)]`
-/

namespace A174343.P330347406987660231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271367 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360799 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174343.P330347406987660231

/-!
# A174344: List of x-coordinates of point moving in clockwise square spiral.

The programs for A174344, the canonical program `A174344.P11196137563874825628` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174344 has offset 1).

The definition of A174344 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174344.P11196137563874825628

`a(n-1)+sin(floor(sqrt(4*(n-1)+1))%4*π/2)` with `a(0)=0, a(1)=1, a(2)=1, a(3)=0`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174344

/-- `a(n-1)+sin(floor(sqrt(4*(n-1)+1))%4*π/2)` -/
def P11196137563874825628.Spec : Prop :=
  ∀ n, P11196137563874825628.a n = (A174344 (n + 1) : ℝ)

end A174344

/-! ## A174344.P4755132043974982476

`A296030(Δ[n²])`
-/

namespace A174344.P4755132043974982476
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296030 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A174344.P4755132043974982476

namespace A174344

/-- `A296030(Δ[n²])` -/
def P4755132043974982476.Spec : Prop :=
  ∀ n, P4755132043974982476.a n = A174344 (n + 1)

end A174344

/-! ## A174344.P6593692480481785846

`2*∑[round(sqrt(n))%2]-n-A274923(n+1)`
-/

namespace A174344.P6593692480481785846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (Real.sqrt (n : ℝ))) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j) - (n : ℤ) - A274923 (n + 1)

end

end A174344.P6593692480481785846

namespace A174344

/-- `2*∑[round(sqrt(n))%2]-n-A274923(n+1)` -/
def P6593692480481785846.Spec : Prop :=
  ∀ n, P6593692480481785846.a n = A174344 (n + 1)

end A174344

/-! ## A174344.P10810854714658646099

`A274923(A020703(n+1))`
-/

namespace A174344.P10810854714658646099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274923 (A020703 (n + 1)).toNat

end

end A174344.P10810854714658646099

namespace A174344

/-- `A274923(A020703(n+1))` -/
def P10810854714658646099.Spec : Prop :=
  ∀ n, P10810854714658646099.a n = A174344 (n + 1)

end A174344

/-! ## A174344.P7389988093955168830

`A305575(A308081(n+1))`
-/

namespace A174344.P7389988093955168830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305575 (A308081 (n + 1)).toNat

end

end A174344.P7389988093955168830

namespace A174344

/-- `A305575(A308081(n+1))` -/
def P7389988093955168830.Spec : Prop :=
  ∀ n, P7389988093955168830.a n = A174344 (n + 1)

end A174344

/-! ## A174344.P392352648242082809

`A268038(n+1)+A180714(n)`
-/

namespace A174344.P392352648242082809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268038 (n + 1) + A180714 n

end

end A174344.P392352648242082809

namespace A174344

/-- `A268038(n+1)+A180714(n)` -/
def P392352648242082809.Spec : Prop :=
  ∀ n, P392352648242082809.a n = A174344 (n + 1)

end A174344

/-! ## A174344.P18046526541379380442

`A329116(n)+A274923(n+1)`
-/

namespace A174344.P18046526541379380442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329116 n + A274923 (n + 1)

end

end A174344.P18046526541379380442

namespace A174344

/-- `A329116(n)+A274923(n+1)` -/
def P18046526541379380442.Spec : Prop :=
  ∀ n, P18046526541379380442.a n = A174344 (n + 1)

end A174344

/-! ## A174344.P12068156758275506660

`A180714(n)-A274923(n+1)`
-/

namespace A174344.P12068156758275506660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180714 n - A274923 (n + 1)

end

end A174344.P12068156758275506660

namespace A174344

/-- `A180714(n)-A274923(n+1)` -/
def P12068156758275506660.Spec : Prop :=
  ∀ n, P12068156758275506660.a n = A174344 (n + 1)

end A174344

/-! ## A174344.P2472100183830118143

`A329116(n)-A268038(n+1)`
-/

namespace A174344.P2472100183830118143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329116 n - A268038 (n + 1)

end

end A174344.P2472100183830118143

namespace A174344

/-- `A329116(n)-A268038(n+1)` -/
def P2472100183830118143.Spec : Prop :=
  ∀ n, P2472100183830118143.a n = A174344 (n + 1)

end A174344

/-! ## A174344.P13859978048200465052

`(A329116(n)+A180714(n))/2`
-/

namespace A174344.P13859978048200465052
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A329116 n + A180714 n : ℚ) / 2

end

end A174344.P13859978048200465052

namespace A174344

/-- `(A329116(n)+A180714(n))/2` -/
def P13859978048200465052.Spec : Prop :=
  ∀ n, P13859978048200465052.a n = (A174344 (n + 1) : ℚ)

end A174344

/-! ## A174344.P12468933503550687324

`A180714(n)-A296030(2*(n+1))`
-/

namespace A174344.P12468933503550687324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180714 n - A296030 (2 * (n + 1))

end

end A174344.P12468933503550687324

namespace A174344

/-- `A180714(n)-A296030(2*(n+1))` -/
def P12468933503550687324.Spec : Prop :=
  ∀ n, P12468933503550687324.a n = A174344 (n + 1)

end A174344

/-! ## A174344.P6590661965718205005

`A010751(n-∑[char[A004202(n+1)]])`
-/

namespace A174344.P6590661965718205005
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004202 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010751 (n - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A174344.P6590661965718205005

namespace A174344

/-- `A010751(n-∑[char[A004202(n+1)]])` -/
def P6590661965718205005.Spec : Prop :=
  ∀ n, P6590661965718205005.a n = A174344 (n + 1)

end A174344

/-! ## A174344.P386019642983904991

`A180714(A053615(n)+n)/2`
-/

namespace A174344.P386019642983904991
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A180714 (A053615 n + (n : ℤ)).toNat : ℚ) / 2

end

end A174344.P386019642983904991

namespace A174344

/-- `A180714(A053615(n)+n)/2` -/
def P386019642983904991.Spec : Prop :=
  ∀ n, P386019642983904991.a n = (A174344 (n + 1) : ℚ)

end A174344

/-! ## A174344.P4635878630873359078

`A274923(n+1+floor(sqrt(n)+1/2))`
-/

namespace A174344.P4635878630873359078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274923 ((n + 1 : ℤ) + ⌊Real.sqrt (n : ℝ) + ((1 : ℚ) / 2 : ℝ)⌋).toNat

end

end A174344.P4635878630873359078

namespace A174344

/-- `A274923(n+1+floor(sqrt(n)+1/2))` -/
def P4635878630873359078.Spec : Prop :=
  ∀ n, P4635878630873359078.a n = A174344 (n + 1)

end A174344

/-! ## A174344.P7783378301179740685

`A359216(2*n)+A274923(n+1)`
-/

namespace A174344.P7783378301179740685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359216 (2 * n) + A274923 (n + 1)

end

end A174344.P7783378301179740685

namespace A174344

/-- `A359216(2*n)+A274923(n+1)` -/
def P7783378301179740685.Spec : Prop :=
  ∀ n, P7783378301179740685.a n = A174344 (n + 1)

end A174344

/-! ## A174344.P2936842543526002854

`A359216(2*n)+A296030(2*(n+1))`
-/

namespace A174344.P2936842543526002854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359216 (2 * n) + A296030 (2 * (n + 1))

end

end A174344.P2936842543526002854

namespace A174344

/-- `A359216(2*n)+A296030(2*(n+1))` -/
def P2936842543526002854.Spec : Prop :=
  ∀ n, P2936842543526002854.a n = A174344 (n + 1)

end A174344

/-! ## A174344.P3647789224450793370

`A359217(2*n)-A296030(2*(n+1))`
-/

namespace A174344.P3647789224450793370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359217 (2 * n) - A296030 (2 * (n + 1))

end

end A174344.P3647789224450793370

namespace A174344

/-- `A359217(2*n)-A296030(2*(n+1))` -/
def P3647789224450793370.Spec : Prop :=
  ∀ n, P3647789224450793370.a n = A174344 (n + 1)

end A174344

/-! ## A174344.P14469008541720723242

`A268038(A090915(n+1))`
-/

namespace A174344.P14469008541720723242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268038 (A090915 (n + 1)).toNat

end

end A174344.P14469008541720723242

namespace A174344

/-- `A268038(A090915(n+1))` -/
def P14469008541720723242.Spec : Prop :=
  ∀ n, P14469008541720723242.a n = A174344 (n + 1)

end A174344

/-! ## A174344.P17425485950772840738

`A343203(n)-(A329972(n)+A268038(n+1))`
-/

namespace A174344.P17425485950772840738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343203 n - (A329972 n + A268038 (n + 1))

end

end A174344.P17425485950772840738

namespace A174344

/-- `A343203(n)-(A329972(n)+A268038(n+1))` -/
def P17425485950772840738.Spec : Prop :=
  ∀ n, P17425485950772840738.a n = A174344 (n + 1)

end A174344

/-! ## A174344.P9525801042343313881

`A343203(n)+A274923(n+1)-A329972(n)`
-/

namespace A174344.P9525801042343313881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343203 n + A274923 (n + 1) - A329972 n

end

end A174344.P9525801042343313881

namespace A174344

/-- `A343203(n)+A274923(n+1)-A329972(n)` -/
def P9525801042343313881.Spec : Prop :=
  ∀ n, P9525801042343313881.a n = A174344 (n + 1)

end A174344

/-!
# A174345: Triangle T(n, k) = (1/k)*binomial(n-1, k-1)*binomial(n, k-1)*2^(k-1) if floor(n/2) >= k, otherwise (1/k)*binomial(n-1, k-1)*binomial(n, k-1)*2^(n-k), read by rows.

The programs for A174345, the canonical program `A174345.P3370696950160661343` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174345 has offset 1).

The definition of A174345 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1275 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A174345.P3370696950160661343

`A001263(1+n)*A144464(n)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A174345

/-- `A001263(1+n)*A144464(n)` -/
def P3370696950160661343.Spec : Prop :=
  ∀ n, P3370696950160661343.a n = A174345 (n + 1)

theorem P3370696950160661343.correct : P3370696950160661343.Spec := by
  intro n
  simp only [A174345, Nat.add_sub_cancel]

end A174345

/-! ## A174345.P5825866620356961156

`sqrt(A152716(n))*A001263(n+1)`
-/

namespace A174345.P5825866620356961156
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A152716 n : ℝ) * (A001263 (n + 1) : ℝ)

end

end A174345.P5825866620356961156

namespace A174345

/-- `sqrt(A152716(n))*A001263(n+1)` -/
def P5825866620356961156.Spec : Prop :=
  ∀ n, P5825866620356961156.a n = (A174345 (n + 1) : ℝ)

end A174345

/-! ## A174345.P17538586692484212269

`gcd(A114656(n+1), A114687(n+1))`
-/

namespace A174345.P17538586692484212269
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114656 (n + 1)) (A114687 (n + 1))

end

end A174345.P17538586692484212269

namespace A174345

/-- `gcd(A114656(n+1), A114687(n+1))` -/
def P17538586692484212269.Spec : Prop :=
  ∀ n, (P17538586692484212269.a n : ℤ) = A174345 (n + 1)

end A174345

/-! ## A174345.P2034586882773643962

`A000079(A004197(n))*A001263(n+1)`
-/

namespace A174345.P2034586882773643962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A004197 n).toNat * A001263 (n + 1)

end

end A174345.P2034586882773643962

namespace A174345

/-- `A000079(A004197(n))*A001263(n+1)` -/
def P2034586882773643962.Spec : Prop :=
  ∀ n, P2034586882773643962.a n = A174345 (n + 1)

end A174345

/-! ## A174345.P18147753769315251343

`A001263(n+1)*A130321(A286150(n))`
-/

namespace A174345.P18147753769315251343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001263 (n + 1) * A130321 (A286150 n).toNat

end

end A174345.P18147753769315251343

namespace A174345

/-- `A001263(n+1)*A130321(A286150(n))` -/
def P18147753769315251343.Spec : Prop :=
  ∀ n, P18147753769315251343.a n = A174345 (n + 1)

end A174345

/-! ## A174345.P2692136480732895333

`A001263(n+1)*A131577(A003983(n+1))`
-/

namespace A174345.P2692136480732895333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001263 (n + 1) * A131577 (A003983 (n + 1)).toNat

end

end A174345.P2692136480732895333

namespace A174345

/-- `A001263(n+1)*A131577(A003983(n+1))` -/
def P2692136480732895333.Spec : Prop :=
  ∀ n, P2692136480732895333.a n = A174345 (n + 1)

end A174345

/-! ## A174345.P11098904121255458430

`A001263(n+1)*A016116(A157454(n+1))`
-/

namespace A174345.P11098904121255458430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001263 (n + 1) * A016116 (A157454 (n + 1)).toNat

end

end A174345.P11098904121255458430

namespace A174345

/-- `A001263(n+1)*A016116(A157454(n+1))` -/
def P11098904121255458430.Spec : Prop :=
  ∀ n, P11098904121255458430.a n = A174345 (n + 1)

end A174345

/-! ## A174345.P2260290769240621155

`A001263(n+1)*A130321(A168281(n+1))`
-/

namespace A174345.P2260290769240621155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001263 (n + 1) * A130321 (A168281 (n + 1)).toNat

end

end A174345.P2260290769240621155

namespace A174345

/-- `A001263(n+1)*A130321(A168281(n+1))` -/
def P2260290769240621155.Spec : Prop :=
  ∀ n, P2260290769240621155.a n = A174345 (n + 1)

end A174345

/-! ## A174345.P3323698935857564714

`A001263(n+1)*A046523(A152714(n))`
-/

namespace A174345.P3323698935857564714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001263 (n + 1) * A046523 (A152714 n).toNat

end

end A174345.P3323698935857564714

namespace A174345

/-- `A001263(n+1)*A046523(A152714(n))` -/
def P3323698935857564714.Spec : Prop :=
  ∀ n, P3323698935857564714.a n = A174345 (n + 1)

end A174345

/-!
# A174346: Triangle T(n, k) = (binomial(n-1, k-1)*binomial(n, k-1)/k) * ( 3^(k-1) if floor(n/2) >= k, otherwise 3^(n-k) ), read by rows.

The programs for A174346, the canonical program `A174346.P13337656099763140009` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174346 has offset 1).

The definition of A174346 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1275 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A174346.P13337656099763140009

`A001263(1+n)*A152714(n)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A174346

/-- `A001263(1+n)*A152714(n)` -/
def P13337656099763140009.Spec : Prop :=
  ∀ n, P13337656099763140009.a n = A174346 (n + 1)

theorem P13337656099763140009.correct : P13337656099763140009.Spec := by
  intro n
  simp only [A174346, Nat.add_sub_cancel]

end A174346

/-! ## A174346.P5652877020660589304

`sqrt(A174158(n+1))*A152714(n)`
-/

namespace A174346.P5652877020660589304
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A174158 (n + 1) : ℝ) * (A152714 n : ℝ)

end

end A174346.P5652877020660589304

namespace A174346

/-- `sqrt(A174158(n+1))*A152714(n)` -/
def P5652877020660589304.Spec : Prop :=
  ∀ n, P5652877020660589304.a n = (A174346 (n + 1) : ℝ)

end A174346

/-! ## A174346.P2057970750351608493

`A000244(A004197(n))*A001263(n+1)`
-/

namespace A174346.P2057970750351608493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 (A004197 n).toNat * A001263 (n + 1)

end

end A174346.P2057970750351608493

namespace A174346

/-- `A000244(A004197(n))*A001263(n+1)` -/
def P2057970750351608493.Spec : Prop :=
  ∀ n, P2057970750351608493.a n = A174346 (n + 1)

end A174346

/-! ## A174346.P10400339812889537672

`A090181(A014132(n+1))*A152714(n)`
-/

namespace A174346.P10400339812889537672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090181 (A014132 (n + 1)).toNat * A152714 n

end

end A174346.P10400339812889537672

namespace A174346

/-- `A090181(A014132(n+1))*A152714(n)` -/
def P10400339812889537672.Spec : Prop :=
  ∀ n, P10400339812889537672.a n = A174346 (n + 1)

end A174346

/-! ## A174346.P6236408816396844752

`(A132789(n+1)-A014473(n))*A152714(n)`
-/

namespace A174346.P6236408816396844752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A132789 (n + 1) - A014473 n) * A152714 n

end

end A174346.P6236408816396844752

namespace A174346

/-- `(A132789(n+1)-A014473(n))*A152714(n)` -/
def P6236408816396844752.Spec : Prop :=
  ∀ n, P6236408816396844752.a n = A174346 (n + 1)

end A174346

/-! ## A174346.P18392371754873973053

`(A108838(n+2)-A119308(n))*A152714(n)`
-/

namespace A174346.P18392371754873973053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A108838 (n + 2) - A119308 n) * A152714 n

end

end A174346.P18392371754873973053

namespace A174346

/-- `(A108838(n+2)-A119308(n))*A152714(n)` -/
def P18392371754873973053.Spec : Prop :=
  ∀ n, P18392371754873973053.a n = A174346 (n + 1)

end A174346

/-! ## A174346.P926218194453998845

`A114656(n+1)/A130321(n)*A152714(n)`
-/

namespace A174346.P926218194453998845
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A114656 (n + 1) : ℚ) / (A130321 n : ℚ) * (A152714 n : ℚ)

end

end A174346.P926218194453998845

namespace A174346

/-- `A114656(n+1)/A130321(n)*A152714(n)` -/
def P926218194453998845.Spec : Prop :=
  ∀ n, P926218194453998845.a n = (A174346 (n + 1) : ℚ)

end A174346

/-! ## A174346.P5678914526939814117

`gcd(A155537(n+1), A174124(n))*A152714(n)`
-/

namespace A174346.P5678914526939814117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A155537 (n + 1)) (A174124 n) : ℤ) * A152714 n

end

end A174346.P5678914526939814117

namespace A174346

/-- `gcd(A155537(n+1), A174124(n))*A152714(n)` -/
def P5678914526939814117.Spec : Prop :=
  ∀ n, P5678914526939814117.a n = A174346 (n + 1)

end A174346

/-! ## A174346.P12551005241205177434

`A132812(n+1)/A002024(n+1)*A152714(n)`
-/

namespace A174346.P12551005241205177434
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A132812 (n + 1) : ℚ) / (A002024 (n + 1) : ℚ) * (A152714 n : ℚ)

end

end A174346.P12551005241205177434

namespace A174346

/-- `A132812(n+1)/A002024(n+1)*A152714(n)` -/
def P12551005241205177434.Spec : Prop :=
  ∀ n, P12551005241205177434.a n = (A174346 (n + 1) : ℚ)

end A174346

/-! ## A174346.P5498652826218135363

`A001263(n+1)*A003961(A144464(n))`
-/

namespace A174346.P5498652826218135363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001263 (n + 1) * A003961 (A144464 n).toNat

end

end A174346.P5498652826218135363

namespace A174346

/-- `A001263(n+1)*A003961(A144464(n))` -/
def P5498652826218135363.Spec : Prop :=
  ∀ n, P5498652826218135363.a n = A174346 (n + 1)

end A174346

/-!
# A174347: Expansion of (1 - 2*x - sqrt(1 - 8*x + 8*x^2))/(2*x*(1-x)).

The programs for A174347, the canonical program `A174347.P8876101279350428362` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174347 has offset 0).

The definition of A174347 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174347.P8876101279350428362

`∑{#}[n, C(n, #)*A006318(#)]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A174347

/-- `∑{#}[n, C(n, #)*A006318(#)]` -/
def P8876101279350428362.Spec : Prop :=
  ∀ n, P8876101279350428362.a n = A174347 n

theorem P8876101279350428362.correct : P8876101279350428362.Spec := by
  intro n
  simp only [A174347]

end A174347

/-! ## A174347.P7088539717223068027

`∑[A166229(n)]`
-/

namespace A174347.P7088539717223068027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166229 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174347.P7088539717223068027

namespace A174347

/-- `∑[A166229(n)]` -/
def P7088539717223068027.Spec : Prop :=
  ∀ n, P7088539717223068027.a n = A174347 n

end A174347

/-! ## A174347.P2685759105411672065

`A398994(∑[n])`
-/

namespace A174347.P2685759105411672065
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398994 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A174347.P2685759105411672065

namespace A174347

/-- `A398994(∑[n])` -/
def P2685759105411672065.Spec : Prop :=
  ∀ n, P2685759105411672065.a n = A174347 n

end A174347

/-! ## A174347.P1159367373903464137

`record[A398994(n)]`
-/

namespace A174347.P1159367373903464137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398994 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174347.P1159367373903464137

namespace A174347

/-- `record[A398994(n)]` -/
def P1159367373903464137.Spec : Prop :=
  ∀ n, P1159367373903464137.a n = A174347 n

end A174347

/-! ## A174347.P7129750103342191094

`∑[2*A068764(n)]-1`
-/

namespace A174347.P7129750103342191094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A068764 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A174347.P7129750103342191094

namespace A174347

/-- `∑[2*A068764(n)]-1` -/
def P7129750103342191094.Spec : Prop :=
  ∀ n, P7129750103342191094.a n = A174347 n

end A174347

/-! ## A174347.P3468504224958052756

`2*A118376(n+1)-1`
-/

namespace A174347.P3468504224958052756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A118376 (n + 1) - 1

end

end A174347.P3468504224958052756

namespace A174347

/-- `2*A118376(n+1)-1` -/
def P3468504224958052756.Spec : Prop :=
  ∀ n, P3468504224958052756.a n = A174347 n

end A174347

/-! ## A174347.P10809267493031370876

`∑[A040000(n)*A068764(n)]`
-/

namespace A174347.P10809267493031370876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A068764 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174347.P10809267493031370876

namespace A174347

/-- `∑[A040000(n)*A068764(n)]` -/
def P10809267493031370876.Spec : Prop :=
  ∀ n, P10809267493031370876.a n = A174347 n

end A174347

/-! ## A174347.P767281677841594942

`∑[A036453(n+1)*A068764(n)]`
-/

namespace A174347.P767281677841594942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036453 (n + 1) * A068764 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174347.P767281677841594942

namespace A174347

/-- `∑[A036453(n+1)*A068764(n)]` -/
def P767281677841594942.Spec : Prop :=
  ∀ n, P767281677841594942.a n = A174347 n

end A174347

/-! ## A174347.P16083111825125451579

`∑[A020639(A000118(n))*A068764(n)]`
-/

namespace A174347.P16083111825125451579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A000118 n).toNat * A068764 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174347.P16083111825125451579

namespace A174347

/-- `∑[A020639(A000118(n))*A068764(n)]` -/
def P16083111825125451579.Spec : Prop :=
  ∀ n, P16083111825125451579.a n = A174347 n

end A174347

/-! ## A174347.P11451167511034203506

`∑[A020639(A001316(n))*A068764(n)]`
-/

namespace A174347.P11451167511034203506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A001316 n).toNat * A068764 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174347.P11451167511034203506

namespace A174347

/-- `∑[A020639(A001316(n))*A068764(n)]` -/
def P11451167511034203506.Spec : Prop :=
  ∀ n, P11451167511034203506.a n = A174347 n

end A174347

/-! ## A174347.P17356213075416981510

`∑[A020639(A008458(n))*A068764(n)]`
-/

namespace A174347.P17356213075416981510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A008458 n).toNat * A068764 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174347.P17356213075416981510

namespace A174347

/-- `∑[A020639(A008458(n))*A068764(n)]` -/
def P17356213075416981510.Spec : Prop :=
  ∀ n, P17356213075416981510.a n = A174347 n

end A174347

/-! ## A174347.P16983695140484455824

`∑[A068764(n)+A068764(n)-A000007(n)]`
-/

namespace A174347.P16983695140484455824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068764 n + (A068764 n - A000007 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174347.P16983695140484455824

namespace A174347

/-- `∑[A068764(n)+A068764(n)-A000007(n)]` -/
def P16983695140484455824.Spec : Prop :=
  ∀ n, P16983695140484455824.a n = A174347 n

end A174347

/-!
# A174348: Alternately multiply and divide, with a(1)=3 and a(1)=7.

The programs for A174348, there is no canonical definition to state claims against.
-/

/-! ## A174348.P2398418649044098537

`a(n-2)*a(n-4)` with `a(0)=3, a(1)=7, a(2)=21, a(3)=3`
-/

namespace A174348.P2398418649044098537
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 7, 21, 3] fun n a =>
  a (n - 2) * a (n - 4)

end

end A174348.P2398418649044098537

/-! ## A174348.P14063029615864327392

`A297002(A115033(n+1))`
-/

namespace A174348.P14063029615864327392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297002 (A115033 (n + 1)).toNat

end

end A174348.P14063029615864327392

/-!
# A174349: Square array: row n gives the indices i for which prime(i+1) = prime(i) + 2n; read by falling antidiagonals.

The programs for A174349, there is no canonical definition to state claims against.
-/

/-! ## A174349.P5699465620586056971

`A000720(A174350(n+1))`
-/

namespace A174349.P5699465620586056971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A174350 (n + 1)).toNat

end

end A174349.P5699465620586056971

/-! ## A174349.P3410226728666395339

`∑{d}[A174350(1+n), A061395(#)]`
-/

namespace A174349.P3410226728666395339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174350 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A061395 d

end

end A174349.P3410226728666395339

/-! ## A174349.P10813269277668868298

`A061395(2*A174350(n+1))`
-/

namespace A174349.P10813269277668868298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (2 * A174350 (n + 1)).toNat

end

end A174349.P10813269277668868298

/-! ## A174349.P16899364318926760621

`A082460(A174350(n+1)-2)+2`
-/

namespace A174349.P16899364318926760621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082460 (A174350 (n + 1) - 2).toNat + 2

end

end A174349.P16899364318926760621

/-! ## A174349.P17233846318311743857

`A230980(A174350(n+1)+1)`
-/

namespace A174349.P17233846318311743857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 (A174350 (n + 1) + 1).toNat

end

end A174349.P17233846318311743857

/-! ## A174349.P2243089812864556800

`A036234(A174350(n+1)-1)`
-/

namespace A174349.P2243089812864556800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036234 (A174350 (n + 1) - 1).toNat

end

end A174349.P2243089812864556800

/-! ## A174349.P18372213833595789797

`∑{d}[A174350(n+1), A055396(#)]`
-/

namespace A174349.P18372213833595789797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174350 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A055396 d

end

end A174349.P18372213833595789797

/-! ## A174349.P3842889837701865582

`A079067(2*A174350(n+1))+2`
-/

namespace A174349.P3842889837701865582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079067 (2 * A174350 (n + 1)).toNat + 2

end

end A174349.P3842889837701865582

/-! ## A174349.P2718881632390183054

`1+A146941(n+1)`
-/

namespace A174349.P2718881632390183054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A146941 (n + 1)

end

end A174349.P2718881632390183054

/-! ## A174349.P8379225807229042218

`A020725(A146941(n+1))`
-/

namespace A174349.P8379225807229042218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A146941 (n + 1)).toNat

end

end A174349.P8379225807229042218

/-!
# A174350: Square array: row n >= 1 lists the primes p for which the next prime is p+2n; read by antidiagonals.

The programs for A174350, there is no canonical definition to state claims against.
-/

/-! ## A174350.P17025970897909600417

`A000040(A174349(n+1))`
-/

namespace A174350.P17025970897909600417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A174349 (n + 1)).toNat

end

end A174350.P17025970897909600417

/-! ## A174350.P5427533304701415937

`A231609(A038722(n+1))`
-/

namespace A174350.P5427533304701415937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231609 (A038722 (n + 1)).toNat

end

end A174350.P5427533304701415937

/-! ## A174350.P1967457671218995620

`sqrt(A001248(A174349(1+n)))`
-/

namespace A174350.P1967457671218995620
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001248 (A174349 (1 + n)).toNat : ℝ)

end

end A174350.P1967457671218995620

/-! ## A174350.P2997973597324296889

`A008578(A174349(n+1)+1)`
-/

namespace A174350.P2997973597324296889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A174349 (n + 1) + 1).toNat

end

end A174350.P2997973597324296889

/-! ## A174350.P6229674107346782862

`A182986(A174349(n+1)+1)`
-/

namespace A174350.P6229674107346782862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A174349 (n + 1) + 1).toNat

end

end A174350.P6229674107346782862

/-! ## A174350.P16673924170398945870

`A065091(A174349(n+1)-1)`
-/

namespace A174350.P16673924170398945870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A174349 (n + 1) - 1).toNat

end

end A174350.P16673924170398945870

/-! ## A174350.P18280841037518943858

`A065091(A146941(n+1))`
-/

namespace A174350.P18280841037518943858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A146941 (n + 1)).toNat

end

end A174350.P18280841037518943858

/-!
# A174351: a(n) = lambda(Fibonacci(n)).

The programs for A174351, the canonical program `A174351.P9013167995020315106` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174351 has offset 1).

The definition of A174351 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174351.P9013167995020315106

`(-1)^A001222(A000045(n+1))`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A174351

/-- `(-1)^A001222(A000045(n+1))` -/
def P9013167995020315106.Spec : Prop :=
  ∀ n, P9013167995020315106.a n = (A174351 (n + 1) : ℚ)

end A174351

/-! ## A174351.P6301259059360447342

`(-1)^A038575(n+1)`
-/

namespace A174351.P6301259059360447342
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A038575 (n + 1) : ℤ)

end

end A174351.P6301259059360447342

namespace A174351

/-- `(-1)^A038575(n+1)` -/
def P6301259059360447342.Spec : Prop :=
  ∀ n, P6301259059360447342.a n = (A174351 (n + 1) : ℚ)

end A174351

/-! ## A174351.P9795291462805860712

`A033999(A038575(n+1))`
-/

namespace A174351.P9795291462805860712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A038575 (n + 1)).toNat

end

end A174351.P9795291462805860712

namespace A174351

/-- `A033999(A038575(n+1))` -/
def P9795291462805860712.Spec : Prop :=
  ∀ n, P9795291462805860712.a n = A174351 (n + 1)

end A174351

/-! ## A174351.P14587984259410900169

`A087960(A038575(n+1)²)`
-/

namespace A174351.P14587984259410900169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087960 (A038575 (n + 1) ^ 2).toNat

end

end A174351.P14587984259410900169

namespace A174351

/-- `A087960(A038575(n+1)²)` -/
def P14587984259410900169.Spec : Prop :=
  ∀ n, P14587984259410900169.a n = A174351 (n + 1)

end A174351

/-! ## A174351.P9266311060939031473

`A219977(A038575(n+1)²)`
-/

namespace A174351.P9266311060939031473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219977 (A038575 (n + 1) ^ 2).toNat

end

end A174351.P9266311060939031473

namespace A174351

/-- `A219977(A038575(n+1)²)` -/
def P9266311060939031473.Spec : Prop :=
  ∀ n, P9266311060939031473.a n = A174351 (n + 1)

end A174351

/-!
# A174353: a(0)=1, a(1)=2, a(2)=1, and a(n)=a(abs(floor((1/4)*n-a(n-2)))) for n>=3.

The programs for A174353, the canonical program `A174353.P10568383364111855995` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174353 has offset 0).

The definition of A174353 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(abs(floor(1/4*n-a(n-2))))` (program `A174353.P10568383364111855995`, by `A174353.P10568383364111855995.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A174353.P6154875461250734518

`a(abs(floor(n/4-a(n-2))))` with `a(0)=1, a(1)=2, a(2)=1`
-/

namespace A174353.P6154875461250734518
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1] fun n a =>
  a |⌊(n : ℚ) / 4 - (a (n - 2) : ℚ)⌋|.toNat

end

end A174353.P6154875461250734518

namespace A174353

/-- `a(abs(floor(n/4-a(n-2))))` -/
def P6154875461250734518.Spec : Prop :=
  ∀ n, (P6154875461250734518.a n : ℤ) = A174353 n

/-- Found by the tactic `unfold_ring`. -/
theorem P6154875461250734518.correct : P6154875461250734518.Spec := by
  intro n
  simp only [A174353, Nat.add_sub_cancel, A174353.P6154875461250734518.a, A174353.P10568383364111855995.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A174353

/-! ## A174353.P10568383364111855995

`a(abs(floor(1/4*n-a(n-2))))` with `a(0)=1, a(1)=2, a(2)=1`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174353

/-- `a(abs(floor(1/4*n-a(n-2))))` -/
def P10568383364111855995.Spec : Prop :=
  ∀ n, (P10568383364111855995.a n : ℤ) = A174353 n

theorem P10568383364111855995.correct : P10568383364111855995.Spec := by
  intro n
  simp only [A174353]

end A174353

/-! ## A174353.P10413274470554103534

`a(floor(n/4-a(n-2)))` with `a(0)=1, a(1)=2, a(2)=1, a(3)=1`
-/

namespace A174353.P10413274470554103534
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1, 1] fun n a =>
  a ⌊(n : ℚ) / 4 - (a (n - 2) : ℚ)⌋.toNat

end

end A174353.P10413274470554103534

namespace A174353

/-- `a(floor(n/4-a(n-2)))` -/
def P10413274470554103534.Spec : Prop :=
  ∀ n, (P10413274470554103534.a n : ℤ) = A174353 n

end A174353

/-! ## A174353.P9546202182845840138

`a(A002265(n)-a(n-2))` with `a(0)=1, a(1)=2, a(2)=1, a(3)=1`
-/

namespace A174353.P9546202182845840138
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1, 1] fun n a =>
  a (A002265 n - (a (n - 2) : ℤ)).toNat

end

end A174353.P9546202182845840138

namespace A174353

/-- `a(A002265(n)-a(n-2))` -/
def P9546202182845840138.Spec : Prop :=
  ∀ n, (P9546202182845840138.a n : ℤ) = A174353 n

end A174353

/-! ## A174353.P8318744766190620138

`gcd(A177754(n+1), A235032(A025065(n)))`
-/

namespace A174353.P8318744766190620138
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A177754 (n + 1)) (A235032 (A025065 n).toNat)

end

end A174353.P8318744766190620138

namespace A174353

/-- `gcd(A177754(n+1), A235032(A025065(n)))` -/
def P8318744766190620138.Spec : Prop :=
  ∀ n, (P8318744766190620138.a n : ℤ) = A174353 n

end A174353

/-!
# A174354: a(0)=1, a(1)=a(2)=2, a(3)=8 and for n >= 4: if n == 0 (mod 4), a(n)=2, if n == 1 (mod 4), a(n)=8, if n == 2 (mod 4), a(n)=2, if n == 3 (mod 8), a(n)=32, if n = 16k + 15, a(n) = 128*4^k, and if n = 16k+7, a(n) = 128*4^(k-1).

The programs for A174354, there is no canonical definition to state claims against.
-/

/-! ## A174354.P9109056668204427225

`A081294(A091090(n)%A002956(n+1))`
-/

namespace A174354.P9109056668204427225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081294 (Int.tmod (A091090 n) (A002956 (n + 1))).toNat

end

end A174354.P9109056668204427225

/-! ## A174354.P5071840417478518620

`A002618(gcd(A001316(n), A102062(n+1)))`
-/

namespace A174354.P5071840417478518620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002618 (Int.gcd (A001316 n) (A102062 (n + 1)))

end

end A174354.P5071840417478518620

/-! ## A174354.P14601879749276512868

`gcd(A131136(A000292(n)), A163102(2*n+1))`
-/

namespace A174354.P14601879749276512868
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A131136 (A000292 n).toNat) (A163102 (2 * n + 1))

end

end A174354.P14601879749276512868

/-! ## A174354.P10232702368046727949

`A060632(A242585(n%2*a(floor(n/2))+2))` with `a(0)=1`
-/

namespace A174354.P10232702368046727949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A060632 (A242585 (((n % 2 : ℕ) : ℤ) * a ⌊(n : ℚ) / 2⌋.toNat + 2).toNat).toNat

end

end A174354.P10232702368046727949

/-! ## A174354.P12854636226429992699

`A006519(A304588(2*(n+1))*A304588(n+1))`
-/

namespace A174354.P12854636226429992699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (A304588 (2 * (n + 1)) * A304588 (n + 1)).toNat

end

end A174354.P12854636226429992699

/-!
# A174355: Natural numbers n such that the concatenations n//1331 and 1331//n are prime numbers.

The programs for A174355, there is no canonical definition to state claims against.
-/

/-! ## A174355.P16652011994304955781

`∩[A173579(n+1), A174213(n+1)]`
-/

namespace A174355.P16652011994304955781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173579 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174213 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174355.P16652011994304955781

/-!
# A174356: (-1)^(n+1)*n*A174276(n).

The programs for A174356, there is no canonical definition to state claims against.
-/

/-! ## A174356.P47990383606024513

`(-1)^(n+1)*n*A174276(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A174356.P47990383606024513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (n + 1) * (n : ℤ) * A174276 n

end

end A174356.P47990383606024513

/-! ## A174356.P2939440223373761308

`A174276(n)*A181983(n)`
-/

namespace A174356.P2939440223373761308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174276 n * A181983 n

end

end A174356.P2939440223373761308

/-! ## A174356.P8988314128505961921

`-(A038608(n)*A174276(n))`
-/

namespace A174356.P8988314128505961921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A038608 n * A174276 n)

end

end A174356.P8988314128505961921

/-! ## A174356.P11768260542995401324

`-(n*A174276(n)*A033999(n))`
-/

namespace A174356.P11768260542995401324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((n : ℤ) * A174276 n * A033999 n)

end

end A174356.P11768260542995401324

/-! ## A174356.P3674605322920872407

`A174289(n)-A174290(n)`
-/

namespace A174356.P3674605322920872407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174289 n - A174290 n

end

end A174356.P3674605322920872407

/-!
# A174357: Primes p such that 2*p^2+-9 are also prime.

The programs for A174357, there is no canonical definition to state claims against.
-/

/-! ## A174357.P8405467888446688872

`filter[A000978(n+2), A165191(#)]`
-/

namespace A174357.P8405467888446688872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000978 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A165191 (f1 j).toNat = 1) n)

end

end A174357.P8405467888446688872

/-! ## A174357.P15859499922925611517

`filter[A107036(n+2), A165191(#)]`
-/

namespace A174357.P15859499922925611517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107036 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A165191 (f1 j).toNat = 1) n)

end

end A174357.P15859499922925611517

/-!
# A174359: Numbers n such that 6n-1, 6n+1, and 6n+5 are prime.

The programs for A174359, the canonical program `A174359.P7225732033143165946` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174359 has offset 1).

The definition of A174359 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A174359.P7225732033143165946

`floor(A073648(1+n)/6)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A174359

/-- `floor(A073648(1+n)/6)` -/
def P7225732033143165946.Spec : Prop :=
  ∀ n, P7225732033143165946.a n = A174359 (n + 1)

theorem P7225732033143165946.correct : P7225732033143165946.Spec := by
  intro n
  simp only [A174359, Nat.add_sub_cancel]

end A174359

/-! ## A174359.P7916567150835979578

`floor(A098412(n+1)/6)`
-/

namespace A174359.P7916567150835979578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A098412 (n + 1) : ℚ) / 6⌋

end

end A174359.P7916567150835979578

namespace A174359

/-- `floor(A098412(n+1)/6)` -/
def P7916567150835979578.Spec : Prop :=
  ∀ n, P7916567150835979578.a n = A174359 (n + 1)

end A174359

/-! ## A174359.P13456986676760238907

`ceil(A022004(1+n)/6)`
-/

namespace A174359.P13456986676760238907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A022004 (1 + n) : ℚ) / 6⌉

end

end A174359.P13456986676760238907

namespace A174359

/-- `ceil(A022004(1+n)/6)` -/
def P13456986676760238907.Spec : Prop :=
  ∀ n, P13456986676760238907.a n = A174359 (n + 1)

end A174359

/-! ## A174359.P13027750327664761067

`round(A022004(n+1)/6)`
-/

namespace A174359.P13027750327664761067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A022004 (n + 1) : ℚ) / 6)

end

end A174359.P13027750327664761067

namespace A174359

/-- `round(A022004(n+1)/6)` -/
def P13027750327664761067.Spec : Prop :=
  ∀ n, P13027750327664761067.a n = A174359 (n + 1)

end A174359

/-! ## A174359.P7218853848417440678

`floor(A163635(n+1)/18)`
-/

namespace A174359.P7218853848417440678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A163635 (n + 1) : ℚ) / 18⌋

end

end A174359.P7218853848417440678

namespace A174359

/-- `floor(A163635(n+1)/18)` -/
def P7218853848417440678.Spec : Prop :=
  ∀ n, P7218853848417440678.a n = A174359 (n + 1)

end A174359

/-! ## A174359.P326181373514080199

`ceil(A073648(n+1)/6)-1`
-/

namespace A174359.P326181373514080199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A073648 (n + 1) : ℚ) / 6⌉ - 1

end

end A174359.P326181373514080199

namespace A174359

/-- `ceil(A073648(n+1)/6)-1` -/
def P326181373514080199.Spec : Prop :=
  ∀ n, P326181373514080199.a n = A174359 (n + 1)

end A174359

/-! ## A174359.P7087816538842648530

`∩[A002822(n+1), A056956(n+1)]`
-/

namespace A174359.P7087816538842648530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002822 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056956 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174359.P7087816538842648530

namespace A174359

/-- `∩[A002822(n+1), A056956(n+1)]` -/
def P7087816538842648530.Spec : Prop :=
  ∀ n, (P7087816538842648530.a n : ℤ) = A174359 (n + 1)

end A174359

/-! ## A174359.P7692668223184088088

`∩[A002822(n+1), A307561(n+1)]`
-/

namespace A174359.P7692668223184088088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002822 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307561 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174359.P7692668223184088088

namespace A174359

/-- `∩[A002822(n+1), A307561(n+1)]` -/
def P7692668223184088088.Spec : Prop :=
  ∀ n, (P7692668223184088088.a n : ℤ) = A174359 (n + 1)

end A174359

/-! ## A174359.P827769856255250882

`∩[A056956(n+1), A307561(n+1)]`
-/

namespace A174359.P827769856255250882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056956 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307561 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174359.P827769856255250882

namespace A174359

/-- `∩[A056956(n+1), A307561(n+1)]` -/
def P827769856255250882.Spec : Prop :=
  ∀ n, (P827769856255250882.a n : ℤ) = A174359 (n + 1)

end A174359

/-! ## A174359.P3845083152766003131

`floor(p?[A007529(n+1)+2]/6)`
-/

namespace A174359.P3845083152766003131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007529 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ) / 6⌋

end

end A174359.P3845083152766003131

namespace A174359

/-- `floor(p?[A007529(n+1)+2]/6)` -/
def P3845083152766003131.Spec : Prop :=
  ∀ n, P3845083152766003131.a n = A174359 (n + 1)

end A174359

/-! ## A174359.P15344940705251986328

`ceil(p?[A029710(n+1)-2]/6)`
-/

namespace A174359.P15344940705251986328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029710 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ) / 6⌉

end

end A174359.P15344940705251986328

namespace A174359

/-- `ceil(p?[A029710(n+1)-2]/6)` -/
def P15344940705251986328.Spec : Prop :=
  ∀ n, P15344940705251986328.a n = A174359 (n + 1)

end A174359

/-! ## A174359.P280677929190447257

`ceil(p?[A056772(n+1)-2]/6)`
-/

namespace A174359.P280677929190447257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056772 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ) / 6⌉

end

end A174359.P280677929190447257

namespace A174359

/-- `ceil(p?[A056772(n+1)-2]/6)` -/
def P280677929190447257.Spec : Prop :=
  ∀ n, P280677929190447257.a n = A174359 (n + 1)

end A174359

/-! ## A174359.P9693577068030880190

`∩[A056956(n+1), A392114(n+1)]`
-/

namespace A174359.P9693577068030880190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056956 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392114 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174359.P9693577068030880190

namespace A174359

/-- `∩[A056956(n+1), A392114(n+1)]` -/
def P9693577068030880190.Spec : Prop :=
  ∀ n, (P9693577068030880190.a n : ℤ) = A174359 (n + 1)

end A174359

/-! ## A174359.P3630907844722235843

`∩[A307561(n+1), A392114(n+1)]`
-/

namespace A174359.P3630907844722235843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307561 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392114 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174359.P3630907844722235843

namespace A174359

/-- `∩[A307561(n+1), A392114(n+1)]` -/
def P3630907844722235843.Spec : Prop :=
  ∀ n, (P3630907844722235843.a n : ℤ) = A174359 (n + 1)

end A174359

/-! ## A174359.P13283583247410790158

`∩[A024899(n+1), A307561(n+1)]`
-/

namespace A174359.P13283583247410790158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024899 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307561 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174359.P13283583247410790158

namespace A174359

/-- `∩[A024899(n+1), A307561(n+1)]` -/
def P13283583247410790158.Spec : Prop :=
  ∀ n, (P13283583247410790158.a n : ℤ) = A174359 (n + 1)

end A174359

/-! ## A174359.P5271915667712883136

`∩[A002822(n+1), A059325(n+1)]`
-/

namespace A174359.P5271915667712883136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002822 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059325 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174359.P5271915667712883136

namespace A174359

/-- `∩[A002822(n+1), A059325(n+1)]` -/
def P5271915667712883136.Spec : Prop :=
  ∀ n, (P5271915667712883136.a n : ℤ) = A174359 (n + 1)

end A174359

/-! ## A174359.P16913773088861185818

`∩[A024898(n+1), A056956(n+1)]`
-/

namespace A174359.P16913773088861185818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024898 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056956 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174359.P16913773088861185818

namespace A174359

/-- `∩[A024898(n+1), A056956(n+1)]` -/
def P16913773088861185818.Spec : Prop :=
  ∀ n, (P16913773088861185818.a n : ℤ) = A174359 (n + 1)

end A174359

/-! ## A174359.P12995220788470902670

`∩[A056956(n+1), A153196(n+1)+1]`
-/

namespace A174359.P12995220788470902670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056956 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153196 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174359.P12995220788470902670

namespace A174359

/-- `∩[A056956(n+1), A153196(n+1)+1]` -/
def P12995220788470902670.Spec : Prop :=
  ∀ n, (P12995220788470902670.a n : ℤ) = A174359 (n + 1)

end A174359

/-! ## A174359.P6654644188485894429

`∩[A107746(n+1), A307561(n+1)]`
-/

namespace A174359.P6654644188485894429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107746 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307561 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174359.P6654644188485894429

namespace A174359

/-- `∩[A107746(n+1), A307561(n+1)]` -/
def P6654644188485894429.Spec : Prop :=
  ∀ n, (P6654644188485894429.a n : ℤ) = A174359 (n + 1)

end A174359

/-! ## A174359.P9432520237653210282

`A000010(A022004(n+1)+2)/6`
-/

namespace A174359.P9432520237653210282
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (A022004 (n + 1) + 2).toNat : ℚ) / 6

end

end A174359.P9432520237653210282

namespace A174359

/-- `A000010(A022004(n+1)+2)/6` -/
def P9432520237653210282.Spec : Prop :=
  ∀ n, P9432520237653210282.a n = (A174359 (n + 1) : ℚ)

end A174359

/-!
# A174360: Primes p such that 2*p^2-+15 are also prime.

The programs for A174360, there is no canonical definition to state claims against.
-/

/-! ## A174360.P16260016695809959903

`A020602(A267372(n))`
-/

namespace A174360.P16260016695809959903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020602 (A267372 n).toNat

end

end A174360.P16260016695809959903

/-! ## A174360.P4235506148917642014

`A369331(A342126(n+3)+A002426(n))`
-/

namespace A174360.P4235506148917642014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369331 (A342126 (n + 3) + A002426 n).toNat

end

end A174360.P4235506148917642014

/-!
# A174362: Odd primes such that 2*p^2-+39 are also prime.

The programs for A174362, there is no canonical definition to state claims against.
-/

/-! ## A174362.P833336104585884091

`p?[A126440(n+1)+A096676(n+1)]`
-/

namespace A174362.P833336104585884091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126440 (n + 1) + A096676 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A174362.P833336104585884091

/-!
# A174363: Primes p such that 2*p^3 -+ 3 are also prime.

The programs for A174363, there is no canonical definition to state claims against.
-/

/-! ## A174363.P936417642132569161

`∩[A153507(n+1), A243630(n+1)]`
-/

namespace A174363.P936417642132569161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153507 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243630 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174363.P936417642132569161

/-!
# A174366: Primes p such that 2*p^4-+15 are also prime.

The programs for A174366, there is no canonical definition to state claims against.
-/

/-! ## A174366.P14819646747458800562

`p?[∑[xor(n², A293937(n))]]`
-/

namespace A174366.P14819646747458800562
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n ^ 2 : ℤ) (A293937 n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A174366.P14819646747458800562

/-!
# A174370: Lesser member p of a twin prime pair (p, p + 2) such that 2p + 3(p + 2) is a perfect square.

The programs for A174370, there is no canonical definition to state claims against.
-/

/-! ## A174370.P6087001074871581749

`∩[A071698(n+1), A154619(n+1)]`
-/

namespace A174370.P6087001074871581749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071698 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154619 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174370.P6087001074871581749

/-! ## A174370.P3090577618881346239

`∩[A061368(n+1), A154619(n+1)]`
-/

namespace A174370.P3090577618881346239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061368 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154619 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174370.P3090577618881346239

/-! ## A174370.P7581146558244526855

`p?[p?[floor(n/2)²+(1-n)²+n]-2]`
-/

namespace A174370.P7581146558244526855
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋ ^ 2 + ((1 - (n : ℤ)) ^ 2 + (n : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A174370.P7581146558244526855

/-! ## A174370.P13197198149104289493

`p?[A245042(n+1)-2]`
-/

namespace A174370.P13197198149104289493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245042 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A174370.P13197198149104289493

/-! ## A174370.P10736714183169715932

`p?[or(1, p?[A298950(n+1)])-2]`
-/

namespace A174370.P10736714183169715932
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298950 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A174370.P10736714183169715932

/-!
# A174371: a(n) = (6*n-1)^2.

The programs for A174371, the canonical program `A174371.P17431519558292009846` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174371 has offset 0).

The definition of A174371 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(6*n-1)²` (program `A174371.P17431519558292009846`, by `A174371.P17431519558292009846.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A174371.P17431519558292009846

`(6*n-1)²`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174371

/-- `(6*n-1)²` -/
def P17431519558292009846.Spec : Prop :=
  ∀ n, P17431519558292009846.a n = A174371 n

theorem P17431519558292009846.correct : P17431519558292009846.Spec := by
  intro n
  simp only [A174371]

end A174371

/-! ## A174371.P11002567725676800732

`ogf((1+22x+49x^2)/(1-3x+3x^2-x^3))`
-/

namespace A174371.P11002567725676800732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 22, 49] [1, -3, 3, -1] n

end

end A174371.P11002567725676800732

namespace A174371

/-- `ogf((1+22x+49x^2)/(1-3x+3x^2-x^3))` -/
def P11002567725676800732.Spec : Prop :=
  ∀ n, P11002567725676800732.a n = A174371 n

/-- Found by the tactic `generating_function`. -/
theorem P11002567725676800732.correct : P11002567725676800732.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174371, Nat.add_sub_cancel, A174371.P11002567725676800732.a, A174371.P17431519558292009846.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174371

/-! ## A174371.P4879344135178678568

`6*A033579(n)+1`
-/

namespace A174371.P4879344135178678568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A033579 n + 1

end

end A174371.P4879344135178678568

namespace A174371

/-- `6*A033579(n)+1` -/
def P4879344135178678568.Spec : Prop :=
  ∀ n, P4879344135178678568.a n = A174371 n

/-- Found by the tactic `unfold_references`. -/
theorem P4879344135178678568.correct : P4879344135178678568.Spec := by
  intro n
  simp only [A174371, Nat.add_sub_cancel, A174371.P4879344135178678568.a, A174371.P17431519558292009846.a, A033579, A033579.P8592719016639374159.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A174371

/-! ## A174371.P9145295368883144355

`1+8*C(3*n, 2)`
-/

namespace A174371.P9145295368883144355
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 8 * Nat.choose (3 * n) 2

end

end A174371.P9145295368883144355

namespace A174371

/-- `1+8*C(3*n, 2)` -/
def P9145295368883144355.Spec : Prop :=
  ∀ n, (P9145295368883144355.a n : ℤ) = A174371 n

/-- Found by the tactic `unfold_references`. -/
theorem P9145295368883144355.correct : P9145295368883144355.Spec := by
  intro n
  simp only [A174371, Nat.add_sub_cancel, A174371.P9145295368883144355.a, A174371.P17431519558292009846.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A174371

/-! ## A174371.P11918217928625062105

`(or(1, 6*n)-2)^2`
-/

namespace A174371.P11918217928625062105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.lor 1 (6 * n) : ℤ) - 2) ^ 2

end

end A174371.P11918217928625062105

namespace A174371

/-- `(or(1, 6*n)-2)^2` -/
def P11918217928625062105.Spec : Prop :=
  ∀ n, P11918217928625062105.a n = A174371 n

end A174371

/-! ## A174371.P11444271938467216080

`or(1, 8*C(3*n, 2))`
-/

namespace A174371.P11444271938467216080
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (8 * Nat.choose (3 * n) 2)

end

end A174371.P11444271938467216080

namespace A174371

/-- `or(1, 8*C(3*n, 2))` -/
def P11444271938467216080.Spec : Prop :=
  ∀ n, (P11444271938467216080.a n : ℤ) = A174371 n

end A174371

/-! ## A174371.P11588220478141770527

`∑[a(n-1)+72]` with `a(0)=1, a(1)=24`
-/

namespace A174371.P11588220478141770527
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 24] fun n f1 =>
  f1 (n - 1) + 72

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174371.P11588220478141770527

namespace A174371

/-- `∑[a(n-1)+72]` -/
def P11588220478141770527.Spec : Prop :=
  ∀ n, (P11588220478141770527.a n : ℤ) = A174371 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11588220478141770527.correct : P11588220478141770527.Spec := by
  sequence_tactic Tactics.keepers_merged [A174371] [A174371.P11588220478141770527.f1, A174371.P11588220478141770527.a, A174371.P17431519558292009846.a] []

end A174371

/-! ## A174371.P14909494690431116297

`record[gcd(n, (n+1)%6)²]`
-/

namespace A174371.P14909494690431116297
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n ((n + 1) % 6) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174371.P14909494690431116297

namespace A174371

/-- `record[gcd(n, (n+1)%6)²]` -/
def P14909494690431116297.Spec : Prop :=
  ∀ n, (P14909494690431116297.a n : ℤ) = A174371 n

end A174371

/-! ## A174371.P15690458525947437756

`record[gcd((1-n)², n%6)]`
-/

namespace A174371.P15690458525947437756
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((1 - (n : ℤ)) ^ 2) ((n % 6 : ℕ) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174371.P15690458525947437756

namespace A174371

/-- `record[gcd((1-n)², n%6)]` -/
def P15690458525947437756.Spec : Prop :=
  ∀ n, (P15690458525947437756.a n : ℤ) = A174371 n

end A174371

/-! ## A174371.P903609347344777386

`record[(lcm(2, 3*n+2)/2)²]`
-/

namespace A174371.P903609347344777386
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.lcm 2 (3 * n + 2) : ℚ) / 2) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174371.P903609347344777386

namespace A174371

/-- `record[(lcm(2, 3*n+2)/2)²]` -/
def P903609347344777386.Spec : Prop :=
  ∀ n, P903609347344777386.a n = (A174371 n : ℚ)

end A174371

/-! ## A174371.P7600813850198987301

`record[(gcd(6, 1-n)+n-2)²]`
-/

namespace A174371.P7600813850198987301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Int.gcd 6 (1 - (n : ℤ)) : ℤ) + ((n : ℤ) - 2)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174371.P7600813850198987301

namespace A174371

/-- `record[(gcd(6, 1-n)+n-2)²]` -/
def P7600813850198987301.Spec : Prop :=
  ∀ n, P7600813850198987301.a n = A174371 n

end A174371

/-! ## A174371.P14477203094910256102

`record[(3*n+2)^(2*and(1, n))]`
-/

namespace A174371.P14477203094910256102
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (3 * n + 2) ^ (2 * Nat.land 1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174371.P14477203094910256102

namespace A174371

/-- `record[(3*n+2)^(2*and(1, n))]` -/
def P14477203094910256102.Spec : Prop :=
  ∀ n, (P14477203094910256102.a n : ℤ) = A174371 n

end A174371

/-! ## A174371.P15395731126651039266

`record[(-(2*n+1))^((n+3)%3)]`
-/

namespace A174371.P15395731126651039266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-(2 * n + 1 : ℤ)) ^ ((n + 3) % 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174371.P15395731126651039266

namespace A174371

/-- `record[(-(2*n+1))^((n+3)%3)]` -/
def P15395731126651039266.Spec : Prop :=
  ∀ n, P15395731126651039266.a n = A174371 n

end A174371

/-! ## A174371.P16454222310188468149

`fp[(n+1)/3-a(n-1)]²` with `a(0)=0`
-/

namespace A174371.P16454222310188468149
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [0] fun n f1 =>
  (n + 1 : ℚ) / 3 - f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0 ^ 2

end

end A174371.P16454222310188468149

namespace A174371

/-- `fp[(n+1)/3-a(n-1)]²` -/
def P16454222310188468149.Spec : Prop :=
  ∀ n, (P16454222310188468149.a n : ℤ) = A174371 n

end A174371

/-! ## A174371.P17016097944859845122

`record[(2*n+1)^(gcd(3, n+1)-1)]`
-/

namespace A174371.P17016097944859845122
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℚ) ^ ((Nat.gcd 3 (n + 1) : ℤ) - 1 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174371.P17016097944859845122

namespace A174371

/-- `record[(2*n+1)^(gcd(3, n+1)-1)]` -/
def P17016097944859845122.Spec : Prop :=
  ∀ n, P17016097944859845122.a n = (A174371 n : ℚ)

end A174371

/-! ## A174371.P15398869581797708780

`record[(2*n+1)^(n-lcm(3, 2-n))]`
-/

namespace A174371.P15398869581797708780
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℚ) ^ ((n : ℤ) - (Int.lcm 3 (2 - (n : ℤ)) : ℤ) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174371.P15398869581797708780

namespace A174371

/-- `record[(2*n+1)^(n-lcm(3, 2-n))]` -/
def P15398869581797708780.Spec : Prop :=
  ∀ n, P15398869581797708780.a n = (A174371 n : ℚ)

end A174371

/-! ## A174371.P3037048173718714330

`record[(2*n+1)^dr((2*n+1)%3)]`
-/

namespace A174371.P3037048173718714330
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) ^ SequenceMachineLib.digitalRoot (((2 * n + 1) % 3 : ℕ) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174371.P3037048173718714330

namespace A174371

/-- `record[(2*n+1)^dr((2*n+1)%3)]` -/
def P3037048173718714330.Spec : Prop :=
  ∀ n, (P3037048173718714330.a n : ℤ) = A174371 n

end A174371

/-! ## A174371.P1852175023094219922

`2*A153792(n)+1`
-/

namespace A174371.P1852175023094219922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A153792 n + 1

end

end A174371.P1852175023094219922

namespace A174371

/-- `2*A153792(n)+1` -/
def P1852175023094219922.Spec : Prop :=
  ∀ n, P1852175023094219922.a n = A174371 n

/-- Found by the tactic `unfold_references`. -/
theorem P1852175023094219922.correct : P1852175023094219922.Spec := by
  intro n
  simp only [A174371, Nat.add_sub_cancel, A174371.P1852175023094219922.a, A174371.P17431519558292009846.a, A153792, A153792.P13758873412561183293.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A174371

/-! ## A174371.P15674693075116830987

`3*A014642(n)+1`
-/

namespace A174371.P15674693075116830987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A014642 n + 1

end

end A174371.P15674693075116830987

namespace A174371

/-- `3*A014642(n)+1` -/
def P15674693075116830987.Spec : Prop :=
  ∀ n, P15674693075116830987.a n = A174371 n

/-- Found by the tactic `unfold_references`. -/
theorem P15674693075116830987.correct : P15674693075116830987.Spec := by
  intro n
  simp only [A174371, Nat.add_sub_cancel, A174371.P15674693075116830987.a, A174371.P17431519558292009846.a, A014642, A014642.P1230047363248524840.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A174371

/-! ## A174371.P17626028436885971106

`2*A081589(n)-1`
-/

namespace A174371.P17626028436885971106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A081589 n - 1

end

end A174371.P17626028436885971106

namespace A174371

/-- `2*A081589(n)-1` -/
def P17626028436885971106.Spec : Prop :=
  ∀ n, P17626028436885971106.a n = A174371 n

/-- Found by the tactic `unfold_references`. -/
theorem P17626028436885971106.correct : P17626028436885971106.Spec := by
  intro n
  simp only [A174371, Nat.add_sub_cancel, A174371.P17626028436885971106.a, A174371.P17431519558292009846.a, A081589, A081589.P14858353134158145363.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A174371

/-!
# A174372: Numbers k such that 12*k - 5, 12*k - 1, 12*k + 1, and 12*k + 5 are primes.

The programs for A174372, there is no canonical definition to state claims against.
-/

/-! ## A174372.P4651435163501490898

`A003987(A224270(n)+A224269(n+1))`
-/

namespace A174372.P4651435163501490898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003987 (A224270 n + A224269 (n + 1)).toNat

end

end A174372.P4651435163501490898

/-!
# A174373: Triangle T(n,m) = nextprime(binomial(n,m)) read by rows.

The programs for A174373, the canonical program `A174373.P18021089655363768877` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174373 has offset 0).

The definition of A174373 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007918, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A174373.P18021089655363768877

`A007918(A007318(n))`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A174373

/-- `A007918(A007318(n))` -/
def P18021089655363768877.Spec : Prop :=
  ∀ n, P18021089655363768877.a n = A174373 n

theorem P18021089655363768877.correct : P18021089655363768877.Spec := by
  intro n
  simp only [A174373]

end A174373

/-! ## A174373.P16610939706735880120

`A151800(C(row(n), col(n))-1)`
-/

namespace A174373.P16610939706735880120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) - 1)

end

end A174373.P16610939706735880120

namespace A174373

/-- `A151800(C(row(n), col(n))-1)` -/
def P16610939706735880120.Spec : Prop :=
  ∀ n, P16610939706735880120.a n = A174373 n

end A174373

/-! ## A174373.P618745540082491914

`A007918(C(∑[char[∑[n+1]]], n-C(∑[char[∑[n]]], 2)))`
-/

namespace A174373.P618745540082491914
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f6 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f6 j

open Classical in
def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f5 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007918 (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f4 j) 2 : ℤ)).toNat)

end

end A174373.P618745540082491914

namespace A174373

/-- `A007918(C(∑[char[∑[n+1]]], n-C(∑[char[∑[n]]], 2)))` -/
def P618745540082491914.Spec : Prop :=
  ∀ n, P618745540082491914.a n = A174373 n

end A174373

/-! ## A174373.P1014127228117123110

`A308052(A028326(n))`
-/

namespace A174373.P1014127228117123110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308052 (A028326 n).toNat

end

end A174373.P1014127228117123110

namespace A174373

/-- `A308052(A028326(n))` -/
def P1014127228117123110.Spec : Prop :=
  ∀ n, P1014127228117123110.a n = A174373 n

end A174373

/-! ## A174373.P325315240505615690

`A230775(A008459(n))`
-/

namespace A174373.P325315240505615690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230775 (A008459 n).toNat

end

end A174373.P325315240505615690

namespace A174373

/-- `A230775(A008459(n))` -/
def P325315240505615690.Spec : Prop :=
  ∀ n, P325315240505615690.a n = A174373 n

end A174373

/-!
# A174374: Derivative Pascal's triangle (version 2) read by rows: smallest prime(n)>C(m,k)=binomial(m,k)=m!/(k!*(m-k)!), 0<=k<=m.

The programs for A174374, there is no canonical definition to state claims against.
-/

/-! ## A174374.P675095032356993945

`1+A081417(n)`
-/

namespace A174374.P675095032356993945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A081417 n

end

end A174374.P675095032356993945

/-! ## A174374.P11054746395557977896

`A036234(C(row(n), col(n)))`
-/

namespace A174374.P11054746395557977896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036234 (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n))

end

end A174374.P11054746395557977896

/-! ## A174374.P7359004403921725128

`A000720(C(row(n), col(n)))+1`
-/

namespace A174374.P7359004403921725128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n)) + 1

end

end A174374.P7359004403921725128

/-! ## A174374.P7564046433500995637

`A000720(A007318(n))+1`
-/

namespace A174374.P7564046433500995637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A007318 n).toNat + 1

end

end A174374.P7564046433500995637

/-! ## A174374.P12062646948768433003

`A055679(A028326(n))+1`
-/

namespace A174374.P12062646948768433003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055679 (A028326 n).toNat + 1

end

end A174374.P12062646948768433003

/-! ## A174374.P4434611954613121973

`A055679(A124927(n))+1`
-/

namespace A174374.P4434611954613121973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055679 (A124927 n).toNat + 1

end

end A174374.P4434611954613121973

/-!
# A174375: a(n) = n^2 - XOR(n^2, n).

The programs for A174375, the canonical program `A174375.P1173913946321922537` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174375 has offset 0).

The definition of A174375 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²-xor(n², n)` (program `A174375.P1173913946321922537`, by `A174375.P1173913946321922537.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A174375.P1173913946321922537

`n²-xor(n², n)`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174375

/-- `n²-xor(n², n)` -/
def P1173913946321922537.Spec : Prop :=
  ∀ n, P1173913946321922537.a n = A174375 n

theorem P1173913946321922537.correct : P1173913946321922537.Spec := by
  intro n
  simp only [A174375]

end A174375

/-! ## A174375.P5945111291618644739

`2*and(n, n²)-n`
-/

namespace A174375.P5945111291618644739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * Nat.land n (n ^ 2) : ℤ) - (n : ℤ)

end

end A174375.P5945111291618644739

namespace A174375

/-- `2*and(n, n²)-n` -/
def P5945111291618644739.Spec : Prop :=
  ∀ n, P5945111291618644739.a n = A174375 n

end A174375

/-! ## A174375.P6663026534276994839

`and(2*n, 2*n*n)-n`
-/

namespace A174375.P6663026534276994839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.land (2 * n) (2 * n * n) : ℤ) - (n : ℤ)

end

end A174375.P6663026534276994839

namespace A174375

/-- `and(2*n, 2*n*n)-n` -/
def P6663026534276994839.Spec : Prop :=
  ∀ n, P6663026534276994839.a n = A174375 n

end A174375

/-! ## A174375.P6576207953530545602

`or(2*n², -(2*n+1))+n+1`
-/

namespace A174375.P6576207953530545602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (2 * n ^ 2 : ℤ) (-(2 * n + 1 : ℤ)) + (n + 1 : ℤ)

end

end A174375.P6576207953530545602

namespace A174375

/-- `or(2*n², -(2*n+1))+n+1` -/
def P6576207953530545602.Spec : Prop :=
  ∀ n, P6576207953530545602.a n = A174375 n

end A174375

/-! ## A174375.P2122092206190310887

`or(-(n+1), n²)+n+1-(or(n, n²)-n²)`
-/

namespace A174375.P2122092206190310887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (-(n + 1 : ℤ)) (n ^ 2 : ℤ) + (n + 1 : ℤ) - ((Nat.lor n (n ^ 2) : ℤ) - (n ^ 2 : ℤ))

end

end A174375.P2122092206190310887

namespace A174375

/-- `or(-(n+1), n²)+n+1-(or(n, n²)-n²)` -/
def P2122092206190310887.Spec : Prop :=
  ∀ n, P2122092206190310887.a n = A174375 n

end A174375

/-! ## A174375.P3984438551653981456

`n²-A169810(n)`
-/

namespace A174375.P3984438551653981456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - A169810 n

end

end A174375.P3984438551653981456

namespace A174375

/-- `n²-A169810(n)` -/
def P3984438551653981456.Spec : Prop :=
  ∀ n, P3984438551653981456.a n = A174375 n

end A174375

/-! ## A174375.P4247638583943136186

`2*A213541(n)-n`
-/

namespace A174375.P4247638583943136186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A213541 n - (n : ℤ)

end

end A174375.P4247638583943136186

namespace A174375

/-- `2*A213541(n)-n` -/
def P4247638583943136186.Spec : Prop :=
  ∀ n, P4247638583943136186.a n = A174375 n

end A174375

/-! ## A174375.P8193339807383604655

`n-2*A396237(n)`
-/

namespace A174375.P8193339807383604655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2 * A396237 n

end

end A174375.P8193339807383604655

namespace A174375

/-- `n-2*A396237(n)` -/
def P8193339807383604655.Spec : Prop :=
  ∀ n, P8193339807383604655.a n = A174375 n

end A174375

/-! ## A174375.P16282712262283950636

`A005843(and(n, n²))-n`
-/

namespace A174375.P16282712262283950636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (Nat.land n (n ^ 2)) - (n : ℤ)

end

end A174375.P16282712262283950636

namespace A174375

/-- `A005843(and(n, n²))-n` -/
def P16282712262283950636.Spec : Prop :=
  ∀ n, P16282712262283950636.a n = A174375 n

end A174375

/-! ## A174375.P16667438368726028361

`A213541(n)-A396237(n)`
-/

namespace A174375.P16667438368726028361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213541 n - A396237 n

end

end A174375.P16667438368726028361

namespace A174375

/-- `A213541(n)-A396237(n)` -/
def P16667438368726028361.Spec : Prop :=
  ∀ n, P16667438368726028361.a n = A174375 n

end A174375

/-! ## A174375.P16616764040973976317

`A213541(n)+A396236(n)-A169810(n)`
-/

namespace A174375.P16616764040973976317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213541 n + (A396236 n - A169810 n)

end

end A174375.P16616764040973976317

namespace A174375

/-- `A213541(n)+A396236(n)-A169810(n)` -/
def P16616764040973976317.Spec : Prop :=
  ∀ n, P16616764040973976317.a n = A174375 n

end A174375

/-! ## A174375.P15705369162617902342

`A000290(n)-A245092(xor(n, A000290(n)))`
-/

namespace A174375.P15705369162617902342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n - A245092 (Int.xor (n : ℤ) (A000290 n)).toNat

end

end A174375.P15705369162617902342

namespace A174375

/-- `A000290(n)-A245092(xor(n, A000290(n)))` -/
def P15705369162617902342.Spec : Prop :=
  ∀ n, P15705369162617902342.a n = A174375 n

end A174375

/-! ## A174375.P14659423129993644044

`A000290(n)-A059029(xor(n, A000290(n)))`
-/

namespace A174375.P14659423129993644044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n - A059029 (Int.xor (n : ℤ) (A000290 n)).toNat

end

end A174375.P14659423129993644044

namespace A174375

/-- `A000290(n)-A059029(xor(n, A000290(n)))` -/
def P14659423129993644044.Spec : Prop :=
  ∀ n, P14659423129993644044.a n = A174375 n

end A174375

/-! ## A174375.P863371587417193385

`A000290(n)-A153733(xor(n, A000290(n)))`
-/

namespace A174375.P863371587417193385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n - A153733 (Int.xor (n : ℤ) (A000290 n)).toNat

end

end A174375.P863371587417193385

namespace A174375

/-- `A000290(n)-A153733(xor(n, A000290(n)))` -/
def P863371587417193385.Spec : Prop :=
  ∀ n, P863371587417193385.a n = A174375 n

end A174375

/-!
# A174376: Triangle T(n, k) = n!*q^k/(n-k)! if floor(n/2) > k-1 otherwise n!*q^(n-k)/k!, with q = 2, read by rows.

The programs for A174376, the canonical program `A174376.P921593247632662995` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174376 has offset 0).

The definition of A174376 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1326 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A174376.P15458445093469640776

`A144464(n)*A159623(n)`
-/

namespace A174376.P15458445093469640776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144464 n * A159623 n

end

end A174376.P15458445093469640776

namespace A174376

/-- `A144464(n)*A159623(n)` -/
def P15458445093469640776.Spec : Prop :=
  ∀ n, P15458445093469640776.a n = A174376 n

end A174376

/-! ## A174376.P7544359313683770002

`A174378(n)/A144464(n)`
-/

namespace A174376.P7544359313683770002
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A174378 n : ℚ) / (A144464 n : ℚ)

end

end A174376.P7544359313683770002

namespace A174376

/-- `A174378(n)/A144464(n)` -/
def P7544359313683770002.Spec : Prop :=
  ∀ n, P7544359313683770002.a n = (A174376 n : ℚ)

end A174376

/-! ## A174376.P13796323920952238194

`sqrt(A159623(n)*A174378(n))`
-/

namespace A174376.P13796323920952238194
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A159623 n * A174378 n : ℝ)

end

end A174376.P13796323920952238194

namespace A174376

/-- `sqrt(A159623(n)*A174378(n))` -/
def P13796323920952238194.Spec : Prop :=
  ∀ n, P13796323920952238194.a n = (A174376 n : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13796323920952238194.correct : P13796323920952238194.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174376] [A174376.P13796323920952238194.a, A174376.P921593247632662995.a] [A016116, A016116.P661627231399665482.a, A157454, A157454.P433853479728180456.a, A159623, A159623.P17951004885206147475.a, A174378, A174378.P1780650614204798079.a, A008279, A008279.P8600957270209025573.a, A094587, A094587.P6750998556998478269.a]

end A174376

/-! ## A174376.P1113612550908864243

`A000079(A004197(n))*A159623(n)`
-/

namespace A174376.P1113612550908864243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A004197 n).toNat * A159623 n

end

end A174376.P1113612550908864243

namespace A174376

/-- `A000079(A004197(n))*A159623(n)` -/
def P1113612550908864243.Spec : Prop :=
  ∀ n, P1113612550908864243.a n = A174376 n

end A174376

/-! ## A174376.P17545234192758788770

`A174378(n)/A000079(A004197(n))`
-/

namespace A174376.P17545234192758788770
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A174378 n : ℚ) / (A000079 (A004197 n).toNat : ℚ)

end

end A174376.P17545234192758788770

namespace A174376

/-- `A174378(n)/A000079(A004197(n))` -/
def P17545234192758788770.Spec : Prop :=
  ∀ n, P17545234192758788770.a n = (A174376 n : ℚ)

end A174376

/-! ## A174376.P4163129623547432408

`A011782(A003983(n+1))*A159623(n)`
-/

namespace A174376.P4163129623547432408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A003983 (n + 1)).toNat * A159623 n

end

end A174376.P4163129623547432408

namespace A174376

/-- `A011782(A003983(n+1))*A159623(n)` -/
def P4163129623547432408.Spec : Prop :=
  ∀ n, P4163129623547432408.a n = A174376 n

end A174376

/-! ## A174376.P921593247632662995

`A016116(A157454(n+1))*A159623(n)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A174376

/-- `A016116(A157454(n+1))*A159623(n)` -/
def P921593247632662995.Spec : Prop :=
  ∀ n, P921593247632662995.a n = A174376 n

theorem P921593247632662995.correct : P921593247632662995.Spec := by
  intro n
  simp only [A174376]

end A174376

/-! ## A174376.P1817382821008276030

`A174378(n)/A016116(A157454(n+1))`
-/

namespace A174376.P1817382821008276030
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A174378 n : ℚ) / (A016116 (A157454 (n + 1)).toNat : ℚ)

end

end A174376.P1817382821008276030

namespace A174376

/-- `A174378(n)/A016116(A157454(n+1))` -/
def P1817382821008276030.Spec : Prop :=
  ∀ n, P1817382821008276030.a n = (A174376 n : ℚ)

end A174376

/-! ## A174376.P11506579981290180104

`A140356(n)*A144463(n)`
-/

namespace A174376.P11506579981290180104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140356 n * A144463 n

end

end A174376.P11506579981290180104

namespace A174376

/-- `A140356(n)*A144463(n)` -/
def P11506579981290180104.Spec : Prop :=
  ∀ n, P11506579981290180104.a n = A174376 n

end A174376

/-! ## A174376.P6724925122983848274

`A004197(n)!*A144463(n)`
-/

namespace A174376.P6724925122983848274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A004197 n).toNat : ℤ) * A144463 n

end

end A174376.P6724925122983848274

namespace A174376

/-- `A004197(n)!*A144463(n)` -/
def P6724925122983848274.Spec : Prop :=
  ∀ n, P6724925122983848274.a n = A174376 n

end A174376

/-!
# A174377: Triangle T(n, k) = n!*q^k/(n-k)! if floor(n/2) > k-1 otherwise n!*q^(n-k)/k!, with q = 3, read by rows.

The programs for A174377, the canonical program `A174377.P13587580538317066246` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174377 has offset 0).

The definition of A174377 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1326 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A174377.P14539517183568574434

`A152714(n)*A159623(n)`
-/

namespace A174377.P14539517183568574434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152714 n * A159623 n

end

end A174377.P14539517183568574434

namespace A174377

/-- `A152714(n)*A159623(n)` -/
def P14539517183568574434.Spec : Prop :=
  ∀ n, P14539517183568574434.a n = A174377 n

end A174377

/-! ## A174377.P1998397177449489686

`A000244(A004197(n))*A159623(n)`
-/

namespace A174377.P1998397177449489686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 (A004197 n).toNat * A159623 n

end

end A174377.P1998397177449489686

namespace A174377

/-- `A000244(A004197(n))*A159623(n)` -/
def P1998397177449489686.Spec : Prop :=
  ∀ n, P1998397177449489686.a n = A174377 n

end A174377

/-! ## A174377.P13587580538317066246

`A108411(A157458(n))*A159623(n)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A174377

/-- `A108411(A157458(n))*A159623(n)` -/
def P13587580538317066246.Spec : Prop :=
  ∀ n, P13587580538317066246.a n = A174377 n

theorem P13587580538317066246.correct : P13587580538317066246.Spec := by
  intro n
  simp only [A174377]

end A174377

/-! ## A174377.P17701424656836621291

`A090880(A138139(n+1))*A159623(n)`
-/

namespace A174377.P17701424656836621291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090880 (A138139 (n + 1)).toNat * A159623 n

end

end A174377.P17701424656836621291

namespace A174377

/-- `A090880(A138139(n+1))*A159623(n)` -/
def P17701424656836621291.Spec : Prop :=
  ∀ n, P17701424656836621291.a n = A174377 n

end A174377

/-! ## A174377.P1409127119259631249

`A074324(A157454(n+1))*A159623(n)`
-/

namespace A174377.P1409127119259631249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074324 (A157454 (n + 1)).toNat * A159623 n

end

end A174377.P1409127119259631249

namespace A174377

/-- `A074324(A157454(n+1))*A159623(n)` -/
def P1409127119259631249.Spec : Prop :=
  ∀ n, P1409127119259631249.a n = A174377 n

end A174377

/-! ## A174377.P2447536480463465618

`A174346(n+1)/A174345(n+1)*A174376(n)`
-/

namespace A174377.P2447536480463465618
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A174346 (n + 1) : ℚ) / (A174345 (n + 1) : ℚ) * (A174376 n : ℚ)

end

end A174377.P2447536480463465618

namespace A174377

/-- `A174346(n+1)/A174345(n+1)*A174376(n)` -/
def P2447536480463465618.Spec : Prop :=
  ∀ n, P2447536480463465618.a n = (A174377 n : ℚ)

end A174377

/-! ## A174377.P3001526813542756988

`A003959(A144464(n))*A159623(n)`
-/

namespace A174377.P3001526813542756988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (A144464 n).toNat * A159623 n

end

end A174377.P3001526813542756988

namespace A174377

/-- `A003959(A144464(n))*A159623(n)` -/
def P3001526813542756988.Spec : Prop :=
  ∀ n, P3001526813542756988.a n = A174377 n

end A174377

/-! ## A174377.P682417159297139510

`A140356(n)*A144470(n)`
-/

namespace A174377.P682417159297139510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140356 n * A144470 n

end

end A174377.P682417159297139510

namespace A174377

/-- `A140356(n)*A144470(n)` -/
def P682417159297139510.Spec : Prop :=
  ∀ n, P682417159297139510.a n = A174377 n

end A174377

/-! ## A174377.P2237631758206418773

`A004197(n)!*A144470(n)`
-/

namespace A174377.P2237631758206418773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A004197 n).toNat : ℤ) * A144470 n

end

end A174377.P2237631758206418773

namespace A174377

/-- `A004197(n)!*A144470(n)` -/
def P2237631758206418773.Spec : Prop :=
  ∀ n, P2237631758206418773.a n = A174377 n

end A174377

/-! ## A174377.P13318518852265758261

`A144470(n)/A174301(n)*A174378(n)`
-/

namespace A174377.P13318518852265758261
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144470 n : ℚ) / (A174301 n : ℚ) * (A174378 n : ℚ)

end

end A174377.P13318518852265758261

namespace A174377

/-- `A144470(n)/A174301(n)*A174378(n)` -/
def P13318518852265758261.Spec : Prop :=
  ∀ n, P13318518852265758261.a n = (A174377 n : ℚ)

end A174377

/-!
# A174378: Triangle T(n, k) = n!*q^k/(n-k)! if floor(n/2) > k-1 otherwise n!*q^(n-k)/k!, with q = 4, read by rows.

The programs for A174378, the canonical program `A174378.P1780650614204798079` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174378 has offset 0).

The definition of A174378 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1326 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A174378.P10743287127915605109

`A152716(n)*A159623(n)`
-/

namespace A174378.P10743287127915605109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152716 n * A159623 n

end

end A174378.P10743287127915605109

namespace A174378

/-- `A152716(n)*A159623(n)` -/
def P10743287127915605109.Spec : Prop :=
  ∀ n, P10743287127915605109.a n = A174378 n

end A174378

/-! ## A174378.P14869969152890085358

`A144464(n)*A174376(n)`
-/

namespace A174378.P14869969152890085358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144464 n * A174376 n

end

end A174378.P14869969152890085358

namespace A174378

/-- `A144464(n)*A174376(n)` -/
def P14869969152890085358.Spec : Prop :=
  ∀ n, P14869969152890085358.a n = A174378 n

end A174378

/-! ## A174378.P5044922036842316100

`A144464(n)²*A159623(n)`
-/

namespace A174378.P5044922036842316100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144464 n ^ 2 * A159623 n

end

end A174378.P5044922036842316100

namespace A174378

/-- `A144464(n)²*A159623(n)` -/
def P5044922036842316100.Spec : Prop :=
  ∀ n, P5044922036842316100.a n = A174378 n

end A174378

/-! ## A174378.P10829774897523449344

`A174376(n)²/A159623(n)`
-/

namespace A174378.P10829774897523449344
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A174376 n ^ 2 : ℚ) / (A159623 n : ℚ)

end

end A174378.P10829774897523449344

namespace A174378

/-- `A174376(n)²/A159623(n)` -/
def P10829774897523449344.Spec : Prop :=
  ∀ n, P10829774897523449344.a n = (A174378 n : ℚ)

end A174378

/-! ## A174378.P13030124823531142419

`A004197(n)!*A174301(n)`
-/

namespace A174378.P13030124823531142419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A004197 n).toNat : ℤ) * A174301 n

end

end A174378.P13030124823531142419

namespace A174378

/-- `A004197(n)!*A174301(n)` -/
def P13030124823531142419.Spec : Prop :=
  ∀ n, P13030124823531142419.a n = A174378 n

end A174378

/-! ## A174378.P5290054817398611270

`A000079(A004197(n))*A174376(n)`
-/

namespace A174378.P5290054817398611270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A004197 n).toNat * A174376 n

end

end A174378.P5290054817398611270

namespace A174378

/-- `A000079(A004197(n))*A174376(n)` -/
def P5290054817398611270.Spec : Prop :=
  ∀ n, P5290054817398611270.a n = A174378 n

end A174378

/-! ## A174378.P16721450048602079069

`A000079(A004197(n))²*A159623(n)`
-/

namespace A174378.P16721450048602079069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A004197 n).toNat ^ 2 * A159623 n

end

end A174378.P16721450048602079069

namespace A174378

/-- `A000079(A004197(n))²*A159623(n)` -/
def P16721450048602079069.Spec : Prop :=
  ∀ n, P16721450048602079069.a n = A174378 n

end A174378

/-! ## A174378.P2611978047470298267

`A011782(A003983(n+1))*A174376(n)`
-/

namespace A174378.P2611978047470298267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A003983 (n + 1)).toNat * A174376 n

end

end A174378.P2611978047470298267

namespace A174378

/-- `A011782(A003983(n+1))*A174376(n)` -/
def P2611978047470298267.Spec : Prop :=
  ∀ n, P2611978047470298267.a n = A174378 n

end A174378

/-! ## A174378.P6731587522379393078

`A000079(2*A004197(n))*A159623(n)`
-/

namespace A174378.P6731587522379393078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (2 * A004197 n).toNat * A159623 n

end

end A174378.P6731587522379393078

namespace A174378

/-- `A000079(2*A004197(n))*A159623(n)` -/
def P6731587522379393078.Spec : Prop :=
  ∀ n, P6731587522379393078.a n = A174378 n

end A174378

/-! ## A174378.P13198844020207294128

`A011782(A003983(n+1))²*A159623(n)`
-/

namespace A174378.P13198844020207294128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A003983 (n + 1)).toNat ^ 2 * A159623 n

end

end A174378.P13198844020207294128

namespace A174378

/-- `A011782(A003983(n+1))²*A159623(n)` -/
def P13198844020207294128.Spec : Prop :=
  ∀ n, P13198844020207294128.a n = A174378 n

end A174378

/-! ## A174378.P1780650614204798079

`A016116(A157454(n+1))²*A159623(n)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A174378

/-- `A016116(A157454(n+1))²*A159623(n)` -/
def P1780650614204798079.Spec : Prop :=
  ∀ n, P1780650614204798079.a n = A174378 n

theorem P1780650614204798079.correct : P1780650614204798079.Spec := by
  intro n
  simp only [A174378]

end A174378

/-! ## A174378.P12423420566229753972

`A174376(n)²/gcd(A174376(n), A174377(n))`
-/

namespace A174378.P12423420566229753972
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A174376 n ^ 2 : ℚ) / (Int.gcd (A174376 n) (A174377 n) : ℚ)

end

end A174378.P12423420566229753972

namespace A174378

/-- `A174376(n)²/gcd(A174376(n), A174377(n))` -/
def P12423420566229753972.Spec : Prop :=
  ∀ n, P12423420566229753972.a n = (A174378 n : ℚ)

end A174378

/-!
# A174381: Triangle for denominators of half extended Rydberg-Ritz spectrum of the hydrogenic spectra. a(n) is an antidiagonal writing of array in A171522 without first column.

The programs for A174381, there is no canonical definition to state claims against.
-/

/-! ## A174381.P17026288087351090341

`(A002262(n)*A277227(A187829(n+1)))²`
-/

namespace A174381.P17026288087351090341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002262 n * A277227 (A187829 (n + 1)).toNat) ^ 2

end

end A174381.P17026288087351090341

/-! ## A174381.P13336612335079189744

`(A002262(n)*A005087(A320917(n+1)))²`
-/

namespace A174381.P13336612335079189744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002262 n * A005087 (A320917 (n + 1)).toNat) ^ 2

end

end A174381.P13336612335079189744

/-! ## A174381.P16082468948073895199

`A001222(A036035(n)^A339677(n+1))²`
-/

namespace A174381.P16082468948073895199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.roundAway ((A036035 n : ℚ) ^ (A339677 (n + 1) : ℤ))).toNat ^ 2

end

end A174381.P16082468948073895199

/-!
# A174383: Product of two consecutive odd numbers k, k+2 such that (k*(k+2))+-2 are primes.

The programs for A174383, there is no canonical definition to state claims against.
-/

/-! ## A174383.P3057510313273915436

`A114335(n+1)²-1`
-/

namespace A174383.P3057510313273915436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114335 (n + 1) ^ 2 - 1

end

end A174383.P3057510313273915436

/-! ## A174383.P7813645786659838502

`A056928(A114335(1+n))`
-/

namespace A174383.P7813645786659838502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056928 (A114335 (1 + n)).toNat

end

end A174383.P7813645786659838502

/-! ## A174383.P12191705879895670378

`A067998(A114335(n+1)+1)`
-/

namespace A174383.P12191705879895670378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067998 (A114335 (n + 1) + 1).toNat

end

end A174383.P12191705879895670378

/-! ## A174383.P8439750573901119445

`A106230(A114335(n+1)+1)`
-/

namespace A174383.P8439750573901119445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106230 (A114335 (n + 1) + 1).toNat

end

end A174383.P8439750573901119445

/-! ## A174383.P3866794584096383378

`A005563(A114335(n+1)-1)`
-/

namespace A174383.P3866794584096383378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005563 (A114335 (n + 1) - 1).toNat

end

end A174383.P3866794584096383378

/-!
# A174385: Product of 3 consecutive odd numbers n such that n+-2 are primes.

The programs for A174385, there is no canonical definition to state claims against.
-/

/-! ## A174385.P16772480049240298917

`A061550(∑[A298280(2^n)])`
-/

namespace A174385.P16772480049240298917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298280 (2 ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061550 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A174385.P16772480049240298917

/-!
# A174386: Smallest possible area for a perfect isosceles right triangled square of order n; or 0 if no such square exists.

The programs for A174386, there is no canonical definition to state claims against.
-/

/-! ## A174386.P11505701890554992560

`A381895(A000335(n+1))%A097074(n)`
-/

namespace A174386.P11505701890554992560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A381895 (A000335 (n + 1)).toNat) (A097074 n)

end

end A174386.P11505701890554992560

/-! ## A174386.P15851138160032047651

`A177083(A300157(n+2))*A376989(n+1)`
-/

namespace A174386.P15851138160032047651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177083 (A300157 (n + 2)).toNat * A376989 (n + 1)

end

end A174386.P15851138160032047651

/-! ## A174386.P5423207933466455802

`A090093(A078858(n+1))*A219055(2*(n+2))`
-/

namespace A174386.P5423207933466455802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090093 (A078858 (n + 1)).toNat * A219055 (2 * (n + 2))

end

end A174386.P5423207933466455802

/-!
# A174387: Triangle T(n, k) = c(n, q)/c(k, q) if k <= floor(n/2), otherwise c(n, q)/c(n-k, q), where c(n, q) = Product_{j=1..n} (1 - q^j) and q = 2, read by rows.

The programs for A174387, there is no canonical definition to state claims against.
-/

/-! ## A174387.P15501303913928832137

`A000265(A296548(n))*A204020(A204026(n+1))`
-/

namespace A174387.P15501303913928832137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A296548 n).toNat * A204020 (A204026 (n + 1)).toNat

end

end A174387.P15501303913928832137

/-!
# A174388: Triangle T(n, k) = c(n, q)/c(k, q) if k <= floor(n/2), otherwise c(n, q)/c(n-k, q), where c(n, q) = Product_{j=1..n} (1 - q^j) and q = 3, read by rows.

The programs for A174388, there is no canonical definition to state claims against.
-/

/-! ## A174388.P8915357304026992402

`2-A176552(A176468(n))`
-/

namespace A174388.P8915357304026992402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A176552 (A176468 n).toNat

end

end A174388.P8915357304026992402

/-! ## A174388.P6688361722228620861

`3-A270097(A060187(n+1))`
-/

namespace A174388.P6688361722228620861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A270097 (A060187 (n + 1)).toNat

end

end A174388.P6688361722228620861

/-! ## A174388.P16328003639378370321

`3-A342566(A137754(n+1))`
-/

namespace A174388.P16328003639378370321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A342566 (A137754 (n + 1)).toNat

end

end A174388.P16328003639378370321

/-! ## A174388.P12724161128554031379

`A328929(A173047(n))-A173047(n)`
-/

namespace A174388.P12724161128554031379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328929 (A173047 n).toNat - A173047 n

end

end A174388.P12724161128554031379

/-!
# A174389: Triangle T(n, k) = c(n, q)/c(k, q) if k <= floor(n/2), otherwise c(n, q)/c(n-k, q), where c(n, q) = Product_{j=1..n} (1 - q^j) and q = 4, read by rows.

The programs for A174389, there is no canonical definition to state claims against.
-/

/-! ## A174389.P15671395122648219856

`A143348(A144464(n)^A004396(n))`
-/

namespace A174389.P15671395122648219856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143348 (SequenceMachineLib.roundAway ((A144464 n : ℚ) ^ (A004396 n : ℤ))).toNat

end

end A174389.P15671395122648219856

/-!
# A174390: a(2n) = -n, a(2n+1) = 2*n+4.

The programs for A174390, the canonical program `A174390.P10967133255524097014` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174390 has offset 0).

The definition of A174390 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174390.P13184569127983414656

`ogf((4x-x^2-2x^3)/(1-2x^2+x^4))`
-/

namespace A174390.P13184569127983414656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, -1, -2] [1, 0, -2, 0, 1] n

end

end A174390.P13184569127983414656

namespace A174390

/-- `ogf((4x-x^2-2x^3)/(1-2x^2+x^4))` -/
def P13184569127983414656.Spec : Prop :=
  ∀ n, P13184569127983414656.a n = A174390 n

/-- Found by the tactic `generating_function`. -/
theorem P13184569127983414656.correct : P13184569127983414656.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174390, Nat.add_sub_cancel, A174390.P13184569127983414656.a, A174390.P10967133255524097014.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A174390

/-! ## A174390.P10967133255524097014

`2*a(n-2)-a(n-4)` with `a(0)=0, a(1)=4, a(2)=-1, a(3)=6`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174390

/-- `2*a(n-2)-a(n-4)` -/
def P10967133255524097014.Spec : Prop :=
  ∀ n, P10967133255524097014.a n = A174390 n

theorem P10967133255524097014.correct : P10967133255524097014.Spec := by
  intro n
  simp only [A174390]

end A174390

/-! ## A174390.P2046140979565287932

`1/4*(n+6-3*(-1)^n*(n+2))`
-/

namespace A174390.P2046140979565287932
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 4 * ((n + 6 : ℤ) - 3 * (-1) ^ n * (n + 2 : ℤ) : ℚ)

end

end A174390.P2046140979565287932

namespace A174390

/-- `1/4*(n+6-3*(-1)^n*(n+2))` -/
def P2046140979565287932.Spec : Prop :=
  ∀ n, P2046140979565287932.a n = (A174390 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P2046140979565287932.correct : P2046140979565287932.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A174390, Nat.add_sub_cancel, A174390.P2046140979565287932.a, A174390.P10967133255524097014.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h2 := ih (m + 2) (by omega)
      have h4 := ih m (by omega)
      simp only [A174390, Nat.add_sub_cancel, A174390.P2046140979565287932.a, A174390.P10967133255524097014.a, SequenceMachineLib.memo_apply] at h2 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 2 = m + 2 by omega, show m + 4 - 4 = m by omega, show m + 2 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h2 h4 ⊢
      rw [← h2, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A174390

/-! ## A174390.P16679172300925023554

`Δ[lcm(2, n+1)]/gcd(2, n)`
-/

namespace A174390.P16679172300925023554
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ) / (Nat.gcd 2 n : ℚ)

end

end A174390.P16679172300925023554

namespace A174390

/-- `Δ[lcm(2, n+1)]/gcd(2, n)` -/
def P16679172300925023554.Spec : Prop :=
  ∀ n, P16679172300925023554.a n = (A174390 n : ℚ)

end A174390

/-! ## A174390.P5845008420771699487

`(n+2)/(2-gcd(4, n²))+1`
-/

namespace A174390.P5845008420771699487
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (2 - (Nat.gcd 4 (n ^ 2) : ℤ) : ℚ) + 1

end

end A174390.P5845008420771699487

namespace A174390

/-- `(n+2)/(2-gcd(4, n²))+1` -/
def P5845008420771699487.Spec : Prop :=
  ∀ n, P5845008420771699487.a n = (A174390 n : ℚ)

end A174390

/-! ## A174390.P16490444697701096503

`(n+2)/(3*n%2-2)+1`
-/

namespace A174390.P16490444697701096503
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (((3 * (n % 2) : ℕ) : ℤ) - 2 : ℚ) + 1

end

end A174390.P16490444697701096503

namespace A174390

/-- `(n+2)/(3*n%2-2)+1` -/
def P16490444697701096503.Spec : Prop :=
  ∀ n, P16490444697701096503.a n = (A174390 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P16490444697701096503.correct : P16490444697701096503.Spec := by
  sequence_tactic Tactics.offset_window_closers [A174390] [A174390.P16490444697701096503.a, A174390.P10967133255524097014.a] []

end A174390

/-! ## A174390.P6969978814282403620

`(n+2)/(3*and(1, n)-2)+1`
-/

namespace A174390.P6969978814282403620
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / ((3 * Nat.land 1 n : ℤ) - 2 : ℚ) + 1

end

end A174390.P6969978814282403620

namespace A174390

/-- `(n+2)/(3*and(1, n)-2)+1` -/
def P6969978814282403620.Spec : Prop :=
  ∀ n, P6969978814282403620.a n = (A174390 n : ℚ)

end A174390

/-! ## A174390.P6717282530437606411

`a(n-2)-(-2)^and(1, n)` with `a(0)=0, a(1)=4`
-/

namespace A174390.P6717282530437606411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 4] fun n a =>
  a (n - 2) - (-2) ^ Nat.land 1 n

end

end A174390.P6717282530437606411

namespace A174390

/-- `a(n-2)-(-2)^and(1, n)` -/
def P6717282530437606411.Spec : Prop :=
  ∀ n, P6717282530437606411.a n = A174390 n

end A174390

/-! ## A174390.P16477687709333869675

`(2-a(n-1))/2^(-1)^n` with `a(0)=0`
-/

namespace A174390.P16477687709333869675
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  (2 - a (n - 1)) / (2 : ℚ) ^ ((-1) ^ n : ℤ)

end

end A174390.P16477687709333869675

namespace A174390

/-- `(2-a(n-1))/2^(-1)^n` -/
def P16477687709333869675.Spec : Prop :=
  ∀ n, P16477687709333869675.a n = (A174390 n : ℚ)

end A174390

/-! ## A174390.P16628063739598757692

`((n+2)*a(n-2)-2)/n` with `a(0)=0, a(1)=4`
-/

namespace A174390.P16628063739598757692
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 4] fun n a =>
  ((n + 2 : ℚ) * a (n - 2) - 2) / (n : ℚ)

end

end A174390.P16628063739598757692

namespace A174390

/-- `((n+2)*a(n-2)-2)/n` -/
def P16628063739598757692.Spec : Prop :=
  ∀ n, P16628063739598757692.a n = (A174390 n : ℚ)

end A174390

/-! ## A174390.P4987517179984970455

`∑[n+1]/(1-a(n-1))+1` with `a(0)=0`
-/

namespace A174390.P4987517179984970455
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (1 - a (n - 1)) + 1

end

end A174390.P4987517179984970455

namespace A174390

/-- `∑[n+1]/(1-a(n-1))+1` -/
def P4987517179984970455.Spec : Prop :=
  ∀ n, P4987517179984970455.a n = (A174390 n : ℚ)

end A174390

/-! ## A174390.P10249586345275473057

`1-(n+2)/Δ[n+1-a(n-1)]` with `a(0)=0`
-/

namespace A174390.P10249586345275473057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  (n + 1 : ℤ) - f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 - (n + 2 : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A174390.P10249586345275473057

namespace A174390

/-- `1-(n+2)/Δ[n+1-a(n-1)]` -/
def P10249586345275473057.Spec : Prop :=
  ∀ n, P10249586345275473057.a n = (A174390 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P10249586345275473057.correct : P10249586345275473057.Spec := by
  sequence_tactic Tactics.offset_window_closers [A174390] [A174390.P10249586345275473057.f1, A174390.P10249586345275473057.a, A174390.P10967133255524097014.a] []

end A174390

/-! ## A174390.P4501520754410015064

`floor(a(n-2)+(1-n)/a(n-1))` with `a(0)=0, a(1)=4`
-/

namespace A174390.P4501520754410015064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 4] fun n a =>
  ⌊(a (n - 2) : ℚ) + (1 - (n : ℤ) : ℚ) / (a (n - 1) : ℚ)⌋

end

end A174390.P4501520754410015064

namespace A174390

/-- `floor(a(n-2)+(1-n)/a(n-1))` -/
def P4501520754410015064.Spec : Prop :=
  ∀ n, P4501520754410015064.a n = A174390 n

end A174390

/-! ## A174390.P1919853471255283146

`a(n-2)+(n+1)/(1-a(n-1))` with `a(0)=0, a(1)=4`
-/

namespace A174390.P1919853471255283146
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 4] fun n a =>
  a (n - 2) + (n + 1 : ℚ) / (1 - a (n - 1))

end

end A174390.P1919853471255283146

namespace A174390

/-- `a(n-2)+(n+1)/(1-a(n-1))` -/
def P1919853471255283146.Spec : Prop :=
  ∀ n, P1919853471255283146.a n = (A174390 n : ℚ)

end A174390

/-! ## A174390.P12904776096064159701

`1-(n/(1-a(n-2))-a(n-2))` with `a(0)=0, a(1)=4`
-/

namespace A174390.P12904776096064159701
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 4] fun n a =>
  1 - ((n : ℚ) / (1 - a (n - 2)) - a (n - 2))

end

end A174390.P12904776096064159701

namespace A174390

/-- `1-(n/(1-a(n-2))-a(n-2))` -/
def P12904776096064159701.Spec : Prop :=
  ∀ n, P12904776096064159701.a n = (A174390 n : ℚ)

end A174390

/-! ## A174390.P7903624335002974537

`a(n-2)+(1-a(n-1)+n)%3` with `a(0)=0, a(1)=4`
-/

namespace A174390.P7903624335002974537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 4] fun n a =>
  a (n - 2) + Int.tmod (1 - a (n - 1) + (n : ℤ)) 3

end

end A174390.P7903624335002974537

namespace A174390

/-- `a(n-2)+(1-a(n-1)+n)%3` -/
def P7903624335002974537.Spec : Prop :=
  ∀ n, P7903624335002974537.a n = A174390 n

end A174390

/-! ## A174390.P2542252126736661221

`1-((a(n-1)-n)%3-a(n-2))` with `a(0)=0, a(1)=4`
-/

namespace A174390.P2542252126736661221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 4] fun n a =>
  1 - (Int.tmod (a (n - 1) - (n : ℤ)) 3 - a (n - 2))

end

end A174390.P2542252126736661221

namespace A174390

/-- `1-((a(n-1)-n)%3-a(n-2))` -/
def P2542252126736661221.Spec : Prop :=
  ∀ n, P2542252126736661221.a n = A174390 n

end A174390

/-! ## A174390.P12067995521183282645

`∑[2-a(n-1)]+a(n-2)-(n+1)` with `a(0)=0, a(1)=4`
-/

namespace A174390.P12067995521183282645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 4] fun n f1 =>
  2 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 4] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (a (n - 2) - (n + 1 : ℤ))

end

end A174390.P12067995521183282645

namespace A174390

/-- `∑[2-a(n-1)]+a(n-2)-(n+1)` -/
def P12067995521183282645.Spec : Prop :=
  ∀ n, P12067995521183282645.a n = A174390 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12067995521183282645.correct : P12067995521183282645.Spec := by
  sequence_tactic Tactics.keepers_merged [A174390] [A174390.P12067995521183282645.f1, A174390.P12067995521183282645.a, A174390.P10967133255524097014.a] []

end A174390

/-! ## A174390.P2018619615049284042

`Δ[A008795(n)]+1`
-/

namespace A174390.P2018619615049284042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008795 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A174390.P2018619615049284042

namespace A174390

/-- `Δ[A008795(n)]+1` -/
def P2018619615049284042.Spec : Prop :=
  ∀ n, P2018619615049284042.a n = A174390 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2018619615049284042.correct : P2018619615049284042.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174390] [A174390.P2018619615049284042.f1, A174390.P2018619615049284042.a, A174390.P10967133255524097014.a] [A008795, A008795.P16567676001428834522.a]

end A174390

/-! ## A174390.P9214848084073551679

`A176447(n)+A010674(n)`
-/

namespace A174390.P9214848084073551679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176447 n + A010674 n

end

end A174390.P9214848084073551679

namespace A174390

/-- `A176447(n)+A010674(n)` -/
def P9214848084073551679.Spec : Prop :=
  ∀ n, P9214848084073551679.a n = A174390 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9214848084073551679.correct : P9214848084073551679.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174390] [A174390.P9214848084073551679.a, A174390.P10967133255524097014.a] [A010674, A010674.P10505680542551797590.a, A176447, A176447.P3925027959972573313.a]

end A174390

/-!
# A174391: Triangle, read by row, of constant term of X^k modulo n-th cyclotomic polynomial.

The programs for A174391, there is no canonical definition to state claims against.
-/

/-! ## A174391.P6736985284488887277

`A333248(∑[char[∑[n]]]²+1-n)`
-/

namespace A174391.P6736985284488887277
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333248 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 + 1 - n)

end

end A174391.P6736985284488887277

/-! ## A174391.P12176854587520751780

`A103226(A257992(2*n+5)+A245049(n)+1)`
-/

namespace A174391.P12176854587520751780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103226 (A257992 (2 * n + 5) + A245049 n + 1).toNat

end

end A174391.P12176854587520751780

/-! ## A174391.P6644648688225628089

`A014149(A230044(n+1)*A230049(n))`
-/

namespace A174391.P6644648688225628089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014149 (A230044 (n + 1) * A230049 n).toNat

end

end A174391.P6644648688225628089

/-! ## A174391.P5888226998950644703

`A010815(A155864(3*n+4)*A180662(n))`
-/

namespace A174391.P5888226998950644703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010815 (A155864 (3 * n + 4) * A180662 n).toNat

end

end A174391.P5888226998950644703

/-! ## A174391.P3093692079325100034

`A121454(A308569(n+1))`
-/

namespace A174391.P3093692079325100034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121454 (A308569 (n + 1)).toNat

end

end A174391.P3093692079325100034

/-!
# A174392: Neither n-1 nor n+1 is prime.

The programs for A174392, there is no canonical definition to state claims against.
-/

/-! ## A174392.P18041756371367114156

`comp[p?[floor(n/2)]+(-1)^n]`
-/

namespace A174392.P18041756371367114156
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) + (-1) ^ n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A174392.P18041756371367114156

/-! ## A174392.P2570758110812354723

`comp[abs(p?[floor(n/2)]-(-1)^n)]`
-/

namespace A174392.P2570758110812354723
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) - (-1) ^ n|

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A174392.P2570758110812354723

/-! ## A174392.P3114481652913788210

`comp[A045718(n)]`
-/

namespace A174392.P3114481652913788210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045718 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A174392.P3114481652913788210

/-! ## A174392.P15725967913273191138

`lt[1, A051700(n)]`
-/

namespace A174392.P15725967913273191138
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051700 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A174392.P15725967913273191138

/-! ## A174392.P7050663470307945563

`lt[1, abs(n-A051698(n))]`
-/

namespace A174392.P7050663470307945563
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) - A051698 n|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A174392.P7050663470307945563

/-! ## A174392.P1574721425148178488

`comp[A013634(xor(1, n))-n]`
-/

namespace A174392.P1574721425148178488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013634 (Nat.xor 1 n) - (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A174392.P1574721425148178488

/-! ## A174392.P5453088911215605313

`comp[A006530(n+1)+1-and(2, n)]`
-/

namespace A174392.P5453088911215605313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1) + (1 - (Nat.land 2 n : ℤ))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A174392.P5453088911215605313

/-! ## A174392.P17473110572276983153

`comp[A006530(2*(n+1))+(-1)^n]`
-/

namespace A174392.P17473110572276983153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (2 * (n + 1)) + (-1) ^ n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A174392.P17473110572276983153

/-! ## A174392.P2860989810536459344

`comp[A020639(floor(n/2)+2)-(-1)^n]`
-/

namespace A174392.P2860989810536459344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (⌊(n : ℚ) / 2⌋ + 2).toNat - (-1) ^ n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A174392.P2860989810536459344

/-! ## A174392.P5227571350700383889

`comp[A000040(ceil(lcm(2, n+1)/4))+(-1)^n]`
-/

namespace A174392.P5227571350700383889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 ⌈(Nat.lcm 2 (n + 1) : ℚ) / 4⌉.toNat + (-1) ^ n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A174392.P5227571350700383889

/-!
# A174393: Numbers k such that 6*prime(k) -+ {1,5} are all prime.

The programs for A174393, there is no canonical definition to state claims against.
-/

/-! ## A174393.P17136434937974873111

`record[gcd(A110745(n+1), A321119(n))]`
-/

namespace A174393.P17136434937974873111
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A110745 (n + 1)) (A321119 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174393.P17136434937974873111

/-!
# A174394: Fourth root of largest n-digit number with exactly five divisors.

The programs for A174394, there is no canonical definition to state claims against.
-/

/-! ## A174394.P10928313959763263812

`sqrt(sqrt(A182647(n+2)))`
-/

namespace A174394.P10928313959763263812
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Real.sqrt (A182647 (n + 2) : ℝ))

end

end A174394.P10928313959763263812

/-! ## A174394.P1382776745447736337

`A151799(A018074(n+2))`
-/

namespace A174394.P1382776745447736337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (A018074 (n + 2)).toNat

end

end A174394.P1382776745447736337

/-! ## A174394.P4690962135170836315

`A000040(A210518(n+2))`
-/

namespace A174394.P4690962135170836315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A210518 (n + 2)).toNat

end

end A174394.P4690962135170836315

/-! ## A174394.P6505165974580496726

`A008578(A210518(n+2)+1)`
-/

namespace A174394.P6505165974580496726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A210518 (n + 2) + 1).toNat

end

end A174394.P6505165974580496726

/-!
# A174395: The number of different 4-colorings for the vertices of all triangulated planar polygons on a base with n vertices if the colors of two adjacent boundary vertices are fixed.

The programs for A174395, the canonical program `A174395.P6344206987944996349` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174395 has offset 3).

The definition of A174395 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174395.P16716620978146024607

`ogf(2x/(1-5x+5x^2+5x^3-6x^4))`
-/

namespace A174395.P16716620978146024607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2] [1, -5, 5, 5, -6] n

end

end A174395.P16716620978146024607

namespace A174395

/-- `ogf(2x/(1-5x+5x^2+5x^3-6x^4))` -/
def P16716620978146024607.Spec : Prop :=
  ∀ n, P16716620978146024607.a n = A174395 (n + 3)

/-- Found by the tactic `generating_function`. -/
theorem P16716620978146024607.correct : P16716620978146024607.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174395, Nat.add_sub_cancel, A174395.P16716620978146024607.a, A174395.P6344206987944996349.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174395

/-! ## A174395.P6344206987944996349

`5*a(n-1)-5*a(n-2)-5*a(n-3)+6*a(n-4)` with `a(0)=0, a(1)=2, a(2)=10, a(3)=40`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174395

/-- `5*a(n-1)-5*a(n-2)-5*a(n-3)+6*a(n-4)` -/
def P6344206987944996349.Spec : Prop :=
  ∀ n, P6344206987944996349.a n = A174395 (n + 3)

theorem P6344206987944996349.correct : P6344206987944996349.Spec := by
  intro n
  simp only [A174395, Nat.add_sub_cancel]

end A174395

/-! ## A174395.P5321989567755593025

`(3^(n+3)-2^(n+5)+6+(-1)^(n+3))/12`
-/

namespace A174395.P5321989567755593025
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 ^ (n + 3) : ℤ) - (2 ^ (n + 5) : ℤ) + 6 + (-1) ^ (n + 3) : ℚ) / 12

end

end A174395.P5321989567755593025

namespace A174395

/-- `(3^(n+3)-2^(n+5)+6+(-1)^(n+3))/12` -/
def P5321989567755593025.Spec : Prop :=
  ∀ n, P5321989567755593025.a n = (A174395 (n + 3) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P5321989567755593025.correct : P5321989567755593025.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A174395, Nat.add_sub_cancel, A174395.P5321989567755593025.a, A174395.P6344206987944996349.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A174395, Nat.add_sub_cancel, A174395.P5321989567755593025.a, A174395.P6344206987944996349.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A174395

/-! ## A174395.P17901018501751444849

`∑[ogf(2x/(1-4x+x^2+6x^3))]`
-/

namespace A174395.P17901018501751444849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2] [1, -4, 1, 6] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174395.P17901018501751444849

namespace A174395

/-- `∑[ogf(2x/(1-4x+x^2+6x^3))]` -/
def P17901018501751444849.Spec : Prop :=
  ∀ n, P17901018501751444849.a n = A174395 (n + 3)

/-- Found by the tactic `keepers_merged`. -/
theorem P17901018501751444849.correct : P17901018501751444849.Spec := by
  sequence_tactic Tactics.keepers_merged [A174395] [A174395.P17901018501751444849.f1, A174395.P17901018501751444849.a, A174395.P6344206987944996349.a] []

end A174395

/-! ## A174395.P16856757455247956022

`2*∑[3^n-(a(n-1)+2^n)]` with `a(0)=0`
-/

namespace A174395.P16856757455247956022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  (3 ^ n : ℤ) - (f1 (n - 1) + (2 ^ n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A174395.P16856757455247956022

namespace A174395

/-- `2*∑[3^n-(a(n-1)+2^n)]` -/
def P16856757455247956022.Spec : Prop :=
  ∀ n, P16856757455247956022.a n = A174395 (n + 3)

/-- Found by the tactic `keepers_merged`. -/
theorem P16856757455247956022.correct : P16856757455247956022.Spec := by
  sequence_tactic Tactics.keepers_merged [A174395] [A174395.P16856757455247956022.f1, A174395.P16856757455247956022.a, A174395.P6344206987944996349.a] []

end A174395

/-! ## A174395.P4383564249250224215

`∑[2*A094705(n)]`
-/

namespace A174395.P4383564249250224215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A094705 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174395.P4383564249250224215

namespace A174395

/-- `∑[2*A094705(n)]` -/
def P4383564249250224215.Spec : Prop :=
  ∀ n, P4383564249250224215.a n = A174395 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4383564249250224215.correct : P4383564249250224215.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174395] [A174395.P4383564249250224215.f1, A174395.P4383564249250224215.a, A174395.P6344206987944996349.a] [A094705, A094705.P6205004324361361156.a]

end A174395

/-! ## A174395.P18226222182334693961

`∑[∑[3^n]-A000975(n+1)]`
-/

namespace A174395.P18226222182334693961
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - A000975 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174395.P18226222182334693961

namespace A174395

/-- `∑[∑[3^n]-A000975(n+1)]` -/
def P18226222182334693961.Spec : Prop :=
  ∀ n, P18226222182334693961.a n = A174395 (n + 3)

end A174395

/-! ## A174395.P4269287355016406915

`∑[∑[3^n-A001045(n+1)]]`
-/

namespace A174395.P4269287355016406915
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) - A001045 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174395.P4269287355016406915

namespace A174395

/-- `∑[∑[3^n-A001045(n+1)]]` -/
def P4269287355016406915.Spec : Prop :=
  ∀ n, P4269287355016406915.a n = A174395 (n + 3)

end A174395

/-! ## A174395.P5768450809996109337

`∑[round((∑[A001047(n+1)]-1)/3)]`
-/

namespace A174395.P5768450809996109337
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001047 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((∑ j ∈ Finset.range (n + 1), f2 j - 1 : ℤ) : ℚ) / 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174395.P5768450809996109337

namespace A174395

/-- `∑[round((∑[A001047(n+1)]-1)/3)]` -/
def P5768450809996109337.Spec : Prop :=
  ∀ n, P5768450809996109337.a n = A174395 (n + 3)

end A174395

/-! ## A174395.P18135862153849848097

`A000340(n)-A011377(n)`
-/

namespace A174395.P18135862153849848097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000340 n - A011377 n

end

end A174395.P18135862153849848097

namespace A174395

/-- `A000340(n)-A011377(n)` -/
def P18135862153849848097.Spec : Prop :=
  ∀ n, P18135862153849848097.a n = A174395 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18135862153849848097.correct : P18135862153849848097.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174395] [A174395.P18135862153849848097.a, A174395.P6344206987944996349.a] [A000340, A000340.P8002258449431788932.a, A011377, A011377.P14299930839064781988.a]

end A174395

/-! ## A174395.P15550462362672582509

`A094705(n)+A000392(n+2)`
-/

namespace A174395.P15550462362672582509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094705 n + A000392 (n + 2)

end

end A174395.P15550462362672582509

namespace A174395

/-- `A094705(n)+A000392(n+2)` -/
def P15550462362672582509.Spec : Prop :=
  ∀ n, P15550462362672582509.a n = A174395 (n + 3)

end A174395

/-! ## A174395.P1402992949000085436

`A133510(n+1)-A048573(n)`
-/

namespace A174395.P1402992949000085436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133510 (n + 1) - A048573 n

end

end A174395.P1402992949000085436

namespace A174395

/-- `A133510(n+1)-A048573(n)` -/
def P1402992949000085436.Spec : Prop :=
  ∀ n, P1402992949000085436.a n = A174395 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1402992949000085436.correct : P1402992949000085436.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174395] [A174395.P1402992949000085436.a, A174395.P6344206987944996349.a] [A048573, A048573.P2715505086605759479.a, A133510, A133510.P7408293318646455158.a]

end A174395

/-! ## A174395.P7031958885920629970

`∑[∑[A004054(n)-A046717(n)]]`
-/

namespace A174395.P7031958885920629970
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004054 n - A046717 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174395.P7031958885920629970

namespace A174395

/-- `∑[∑[A004054(n)-A046717(n)]]` -/
def P7031958885920629970.Spec : Prop :=
  ∀ n, P7031958885920629970.a n = A174395 (n + 3)

end A174395

/-! ## A174395.P7663233231216300285

`∑[A053156(n+1)-A005578(n)]`
-/

namespace A174395.P7663233231216300285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053156 (n + 1) - A005578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174395.P7663233231216300285

namespace A174395

/-- `∑[A053156(n+1)-A005578(n)]` -/
def P7663233231216300285.Spec : Prop :=
  ∀ n, P7663233231216300285.a n = A174395 (n + 3)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7663233231216300285.correct : P7663233231216300285.Spec := by
  sequence_tactic Tactics.window7_closers_references [A174395] [A174395.P7663233231216300285.f1, A174395.P7663233231216300285.a, A174395.P6344206987944996349.a] [A005578, A005578.P2291364383458398663.a, A053156, A053156.P18088028875847038235.a]

end A174395

/-! ## A174395.P1743814438755482554

`∑[A029858(n+1)-A084639(n)]`
-/

namespace A174395.P1743814438755482554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029858 (n + 1) - A084639 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174395.P1743814438755482554

namespace A174395

/-- `∑[A029858(n+1)-A084639(n)]` -/
def P1743814438755482554.Spec : Prop :=
  ∀ n, P1743814438755482554.a n = A174395 (n + 3)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1743814438755482554.correct : P1743814438755482554.Spec := by
  sequence_tactic Tactics.window7_closers_references [A174395] [A174395.P1743814438755482554.f1, A174395.P1743814438755482554.a, A174395.P6344206987944996349.a] [A029858, A029858.P4049020238019730915.a, A084639, A084639.P1953741775173059332.a]

end A174395

/-! ## A174395.P17621857913623697845

`Δ[A033113(n+1)-A011377(n)]`
-/

namespace A174395.P17621857913623697845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033113 (n + 1) - A011377 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A174395.P17621857913623697845

namespace A174395

/-- `Δ[A033113(n+1)-A011377(n)]` -/
def P17621857913623697845.Spec : Prop :=
  ∀ n, P17621857913623697845.a n = A174395 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17621857913623697845.correct : P17621857913623697845.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174395] [A174395.P17621857913623697845.f1, A174395.P17621857913623697845.a, A174395.P6344206987944996349.a] [A011377, A011377.P14299930839064781988.a, A033113, A033113.P18069470244266137004.a]

end A174395

/-! ## A174395.P6753109667801570739

`A094705(n+1)-A000975(n+1)`
-/

namespace A174395.P6753109667801570739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094705 (n + 1) - A000975 (n + 1)

end

end A174395.P6753109667801570739

namespace A174395

/-- `A094705(n+1)-A000975(n+1)` -/
def P6753109667801570739.Spec : Prop :=
  ∀ n, P6753109667801570739.a n = A174395 (n + 3)

end A174395

/-! ## A174395.P5509291342972079186

`A081251(n+1)-A026644(n+1)`
-/

namespace A174395.P5509291342972079186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081251 (n + 1) - A026644 (n + 1)

end

end A174395.P5509291342972079186

namespace A174395

/-- `A081251(n+1)-A026644(n+1)` -/
def P5509291342972079186.Spec : Prop :=
  ∀ n, P5509291342972079186.a n = A174395 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5509291342972079186.correct : P5509291342972079186.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174395] [A174395.P5509291342972079186.a, A174395.P6344206987944996349.a] [A026644, A026644.P16501472109801589792.a, A081251, A081251.P14502691980658541489.a]

end A174395

/-! ## A174395.P310036275165398761

`A140420(n+1)-A001045(n+1)`
-/

namespace A174395.P310036275165398761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140420 (n + 1) - A001045 (n + 1)

end

end A174395.P310036275165398761

namespace A174395

/-- `A140420(n+1)-A001045(n+1)` -/
def P310036275165398761.Spec : Prop :=
  ∀ n, P310036275165398761.a n = A174395 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P310036275165398761.correct : P310036275165398761.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174395] [A174395.P310036275165398761.a, A174395.P6344206987944996349.a] [A001045, A001045.P7867134490160464591.a, A140420, A140420.P302690239160810475.a]

end A174395

/-! ## A174395.P441188775586690319

`A015518(n+2)-A000975(n+2)`
-/

namespace A174395.P441188775586690319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015518 (n + 2) - A000975 (n + 2)

end

end A174395.P441188775586690319

namespace A174395

/-- `A015518(n+2)-A000975(n+2)` -/
def P441188775586690319.Spec : Prop :=
  ∀ n, P441188775586690319.a n = A174395 (n + 3)

end A174395

/-!
# A174396: Numbers congruent to {1,4,5,8} mod 9.

The programs for A174396, the canonical program `A174396.P8242938457203770348` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174396 has offset 1).

The definition of A174396 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174396.P15541575507936493403

`ogf((1+3x+x^2+3x^3+x^4)/(1-x-x^4+x^5))`
-/

namespace A174396.P15541575507936493403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 1, 3, 1] [1, -1, 0, 0, -1, 1] n

end

end A174396.P15541575507936493403

namespace A174396

/-- `ogf((1+3x+x^2+3x^3+x^4)/(1-x-x^4+x^5))` -/
def P15541575507936493403.Spec : Prop :=
  ∀ n, P15541575507936493403.a n = A174396 (n + 1)

end A174396

/-! ## A174396.P8242938457203770348

`3*(n-floor(n/4))+(-1)^floor(n/2)`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174396

/-- `3*(n-floor(n/4))+(-1)^floor(n/2)` -/
def P8242938457203770348.Spec : Prop :=
  ∀ n, P8242938457203770348.a n = (A174396 (n + 1) : ℚ)

end A174396

/-! ## A174396.P9588207215764525570

`a(n-1)+a(n-4)-a(n-5)` with `a(0)=1, a(1)=4, a(2)=5, a(3)=8, a(4)=10`
-/

namespace A174396.P9588207215764525570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 5, 8, 10] fun n a =>
  a (n - 1) + a (n - 4) - a (n - 5)

end

end A174396.P9588207215764525570

namespace A174396

/-- `a(n-1)+a(n-4)-a(n-5)` -/
def P9588207215764525570.Spec : Prop :=
  ∀ n, P9588207215764525570.a n = A174396 (n + 1)

end A174396

/-! ## A174396.P8381609357487645029

`eq[1, val(n²+5, 3)]`
-/

namespace A174396.P8381609357487645029
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n ^ 2 + 5) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A174396.P8381609357487645029

namespace A174396

/-- `eq[1, val(n²+5, 3)]` -/
def P8381609357487645029.Spec : Prop :=
  ∀ n, (P8381609357487645029.a n : ℤ) = A174396 (n + 1)

end A174396

/-! ## A174396.P727328455033569526

`ceil(∑[ratio[gcd(2, n)]]+n)`
-/

namespace A174396.P727328455033569526
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j + (n : ℚ)⌉

end

end A174396.P727328455033569526

namespace A174396

/-- `ceil(∑[ratio[gcd(2, n)]]+n)` -/
def P727328455033569526.Spec : Prop :=
  ∀ n, P727328455033569526.a n = A174396 (n + 1)

end A174396

/-! ## A174396.P14851632417336796459

`∑[C(2, and(5, n²))]+n`
-/

namespace A174396.P14851632417336796459
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (Nat.land 5 (n ^ 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A174396.P14851632417336796459

namespace A174396

/-- `∑[C(2, and(5, n²))]+n` -/
def P14851632417336796459.Spec : Prop :=
  ∀ n, (P14851632417336796459.a n : ℤ) = A174396 (n + 1)

end A174396

/-! ## A174396.P4495165601188079050

`a(n-4)+9` with `a(0)=1, a(1)=4, a(2)=5, a(3)=8`
-/

namespace A174396.P4495165601188079050
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 5, 8] fun n a =>
  a (n - 4) + 9

end

end A174396.P4495165601188079050

namespace A174396

/-- `a(n-4)+9` -/
def P4495165601188079050.Spec : Prop :=
  ∀ n, (P4495165601188079050.a n : ℤ) = A174396 (n + 1)

end A174396

/-! ## A174396.P6959209615286780525

`∑[C(2, gcd(4, n+2))]+n`
-/

namespace A174396.P6959209615286780525
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (Nat.gcd 4 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A174396.P6959209615286780525

namespace A174396

/-- `∑[C(2, gcd(4, n+2))]+n` -/
def P6959209615286780525.Spec : Prop :=
  ∀ n, (P6959209615286780525.a n : ℤ) = A174396 (n + 1)

end A174396

/-! ## A174396.P2242738755101117634

`∑[abs(a(n-4))]` with `a(0)=1, a(1)=3, a(2)=1, a(3)=3, a(4)=2`
-/

namespace A174396.P2242738755101117634
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 1, 3, 2] fun n f1 =>
  f1 (n - 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174396.P2242738755101117634

namespace A174396

/-- `∑[abs(a(n-4))]` -/
def P2242738755101117634.Spec : Prop :=
  ∀ n, (P2242738755101117634.a n : ℤ) = A174396 (n + 1)

end A174396

/-! ## A174396.P9487533887092509584

`∑[dr(a(n-4))]` with `a(0)=1, a(1)=3, a(2)=1, a(3)=3, a(4)=2`
-/

namespace A174396.P9487533887092509584
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 1, 3, 2] fun n f1 =>
  SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174396.P9487533887092509584

namespace A174396

/-- `∑[dr(a(n-4))]` -/
def P9487533887092509584.Spec : Prop :=
  ∀ n, (P9487533887092509584.a n : ℤ) = A174396 (n + 1)

end A174396

/-! ## A174396.P16241817184241968079

`∑[floor(a(n-4))]` with `a(0)=1, a(1)=3, a(2)=1, a(3)=3, a(4)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A174396.P16241817184241968079
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 1, 3, 2] fun n f1 =>
  f1 (n - 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174396.P16241817184241968079

namespace A174396

/-- `∑[floor(a(n-4))]` -/
def P16241817184241968079.Spec : Prop :=
  ∀ n, (P16241817184241968079.a n : ℤ) = A174396 (n + 1)

end A174396

/-! ## A174396.P554153579665718612

`∑[ceil(a(n-4))]` with `a(0)=1, a(1)=3, a(2)=1, a(3)=3, a(4)=2`

`ceil` is left out, it is the identity on integers.
-/

namespace A174396.P554153579665718612
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 1, 3, 2] fun n f1 =>
  f1 (n - 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174396.P554153579665718612

namespace A174396

/-- `∑[ceil(a(n-4))]` -/
def P554153579665718612.Spec : Prop :=
  ∀ n, (P554153579665718612.a n : ℤ) = A174396 (n + 1)

end A174396

/-! ## A174396.P5990534477236220007

`∑[round(a(n-4))]` with `a(0)=1, a(1)=3, a(2)=1, a(3)=3, a(4)=2`

`round` is left out, it is the identity on integers.
-/

namespace A174396.P5990534477236220007
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 1, 3, 2] fun n f1 =>
  f1 (n - 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174396.P5990534477236220007

namespace A174396

/-- `∑[round(a(n-4))]` -/
def P5990534477236220007.Spec : Prop :=
  ∀ n, (P5990534477236220007.a n : ℤ) = A174396 (n + 1)

end A174396

/-! ## A174396.P4832700238123346025

`∑[a(n-4)%4]` with `a(0)=1, a(1)=3, a(2)=1, a(3)=3, a(4)=2`
-/

namespace A174396.P4832700238123346025
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 1, 3, 2] fun n f1 =>
  f1 (n - 4) % 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174396.P4832700238123346025

namespace A174396

/-- `∑[a(n-4)%4]` -/
def P4832700238123346025.Spec : Prop :=
  ∀ n, (P4832700238123346025.a n : ℤ) = A174396 (n + 1)

end A174396

/-! ## A174396.P8178333807302921286

`∑[gcd(6, a(n-4))]` with `a(0)=1, a(1)=3, a(2)=1, a(3)=3, a(4)=2`
-/

namespace A174396.P8178333807302921286
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 1, 3, 2] fun n f1 =>
  Nat.gcd 6 (f1 (n - 4))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174396.P8178333807302921286

namespace A174396

/-- `∑[gcd(6, a(n-4))]` -/
def P8178333807302921286.Spec : Prop :=
  ∀ n, (P8178333807302921286.a n : ℤ) = A174396 (n + 1)

end A174396

/-! ## A174396.P10084728429874888930

`ceil(xor(1, n+3)/4+2*n)`
-/

namespace A174396.P10084728429874888930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.xor 1 (n + 3) : ℚ) / 4 + (2 * n : ℚ)⌉

end

end A174396.P10084728429874888930

namespace A174396

/-- `ceil(xor(1, n+3)/4+2*n)` -/
def P10084728429874888930.Spec : Prop :=
  ∀ n, P10084728429874888930.a n = A174396 (n + 1)

end A174396

/-! ## A174396.P9642827624733672681

`fp[ceil(2*n/3)²/(n+2)]`
-/

namespace A174396.P9642827624733672681
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌈(2 * n : ℚ) / 3⌉ ^ 2 : ℚ) / (n + 2 : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A174396.P9642827624733672681

namespace A174396

/-- `fp[ceil(2*n/3)²/(n+2)]` -/
def P9642827624733672681.Spec : Prop :=
  ∀ n, (P9642827624733672681.a n : ℤ) = A174396 (n + 1)

end A174396

/-! ## A174396.P16336270511626762559

`∑[∑[2/a(n-2)]]` with `a(0)=1, a(1)=2, a(2)=-2, a(3)=2`
-/

namespace A174396.P16336270511626762559
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [1, 2, -2, 2] fun n f2 =>
  2 / f2 (n - 2)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174396.P16336270511626762559

namespace A174396

/-- `∑[∑[2/a(n-2)]]` -/
def P16336270511626762559.Spec : Prop :=
  ∀ n, P16336270511626762559.a n = (A174396 (n + 1) : ℚ)

end A174396

/-! ## A174396.P10933261544396284728

`record[n+2-dr(2*n+1)%5]`
-/

namespace A174396.P10933261544396284728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - ((SequenceMachineLib.digitalRoot (2 * n + 1 : ℤ) % 5 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174396.P10933261544396284728

namespace A174396

/-- `record[n+2-dr(2*n+1)%5]` -/
def P10933261544396284728.Spec : Prop :=
  ∀ n, P10933261544396284728.a n = A174396 (n + 1)

end A174396

/-! ## A174396.P12191419519144413753

`∑[dr(A040770(n))]`
-/

namespace A174396.P12191419519144413753
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A040770 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174396.P12191419519144413753

namespace A174396

/-- `∑[dr(A040770(n))]` -/
def P12191419519144413753.Spec : Prop :=
  ∀ n, (P12191419519144413753.a n : ℤ) = A174396 (n + 1)

end A174396

/-!
# A174397: Sum of any three adjacent digits of n^2 is a square.

The programs for A174397, there is no canonical definition to state claims against.
-/

/-! ## A174397.P7229278718923362078

`lt[A051801(n), A338881(A219209(n))]`
-/

namespace A174397.P7229278718923362078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051801 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338881 (A219209 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A174397.P7229278718923362078

/-! ## A174397.P11775334864343131307

`lt[A325680(A007954(n)), A319656(n)]`
-/

namespace A174397.P11775334864343131307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325680 (A007954 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319656 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A174397.P11775334864343131307

/-! ## A174397.P1914643837104292226

`lt[A325680(A051801(n)), A319656(n)]`
-/

namespace A174397.P1914643837104292226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325680 (A051801 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319656 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A174397.P1914643837104292226

/-! ## A174397.P7272201771326542700

`eq[A000122(A004159(n)), A111891(n+1)]`
-/

namespace A174397.P7272201771326542700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 (A004159 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111891 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A174397.P7272201771326542700

/-!
# A174398: Numbers that are congruent to {1, 4, 5, 8} mod 12.

The programs for A174398, the canonical program `A174398.P18375947674406659080` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174398 has offset 1).

The definition of A174398 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174398.P18375947674406659080

`3*n+(-1)^floor(n/2)`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174398

/-- `3*n+(-1)^floor(n/2)` -/
def P18375947674406659080.Spec : Prop :=
  ∀ n, P18375947674406659080.a n = (A174398 (n + 1) : ℚ)

end A174398

/-! ## A174398.P1596398351474835454

`ogf((1+2x-x^2+4x^3)/(1-2x+2x^2-2x^3+x^4))`
-/

namespace A174398.P1596398351474835454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -1, 4] [1, -2, 2, -2, 1] n

end

end A174398.P1596398351474835454

namespace A174398

/-- `ogf((1+2x-x^2+4x^3)/(1-2x+2x^2-2x^3+x^4))` -/
def P1596398351474835454.Spec : Prop :=
  ∀ n, P1596398351474835454.a n = A174398 (n + 1)

end A174398

/-! ## A174398.P577109351024383451

`2*a(n-1)-2*a(n-2)+2*a(n-3)-a(n-4)` with `a(0)=1, a(1)=4, a(2)=5, a(3)=8`
-/

namespace A174398.P577109351024383451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 5, 8] fun n a =>
  2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)

end

end A174398.P577109351024383451

namespace A174398

/-- `2*a(n-1)-2*a(n-2)+2*a(n-3)-a(n-4)` -/
def P577109351024383451.Spec : Prop :=
  ∀ n, P577109351024383451.a n = A174398 (n + 1)

end A174398

/-! ## A174398.P12348785813162716728

`comp[lcm(or(n, -3), n)]`
-/

namespace A174398.P12348785813162716728
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (Int.lor (n : ℤ) (-3)) (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A174398.P12348785813162716728

namespace A174398

/-- `comp[lcm(or(n, -3), n)]` -/
def P12348785813162716728.Spec : Prop :=
  ∀ n, (P12348785813162716728.a n : ℤ) = A174398 (n + 1)

end A174398

/-! ## A174398.P2884718497636751680

`and(1+3*n, -3)`
-/

namespace A174398.P2884718497636751680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (1 + 3 * n : ℤ) (-3)

end

end A174398.P2884718497636751680

namespace A174398

/-- `and(1+3*n, -3)` -/
def P2884718497636751680.Spec : Prop :=
  ∀ n, P2884718497636751680.a n = A174398 (n + 1)

end A174398

/-! ## A174398.P948336558626800778

`round(xor(2, 9*n)/3)`
-/

namespace A174398.P948336558626800778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.xor 2 (9 * n) : ℚ) / 3)

end

end A174398.P948336558626800778

namespace A174398

/-- `round(xor(2, 9*n)/3)` -/
def P948336558626800778.Spec : Prop :=
  ∀ n, P948336558626800778.a n = A174398 (n + 1)

end A174398

/-! ## A174398.P11849228248778228217

`Δ[n²]+and(n, -3)`
-/

namespace A174398.P11849228248778228217
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + Int.land (n : ℤ) (-3)

end

end A174398.P11849228248778228217

namespace A174398

/-- `Δ[n²]+and(n, -3)` -/
def P11849228248778228217.Spec : Prop :=
  ∀ n, P11849228248778228217.a n = A174398 (n + 1)

end A174398

/-! ## A174398.P16522341800994745429

`or(2, 3*(n-1))+2`
-/

namespace A174398.P16522341800994745429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (3 * ((n : ℤ) - 1)) + 2

end

end A174398.P16522341800994745429

namespace A174398

/-- `or(2, 3*(n-1))+2` -/
def P16522341800994745429.Spec : Prop :=
  ∀ n, P16522341800994745429.a n = A174398 (n + 1)

end A174398

/-! ## A174398.P14986833849638518917

`xor(2, or(2, 3*n+1))`
-/

namespace A174398.P14986833849638518917
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (Nat.lor 2 (3 * n + 1))

end

end A174398.P14986833849638518917

namespace A174398

/-- `xor(2, or(2, 3*n+1))` -/
def P14986833849638518917.Spec : Prop :=
  ∀ n, (P14986833849638518917.a n : ℤ) = A174398 (n + 1)

end A174398

/-! ## A174398.P11020723455825774458

`or(2, n)+n-1+n`
-/

namespace A174398.P11020723455825774458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 2 n : ℤ) + ((n : ℤ) - 1) + (n : ℤ)

end

end A174398.P11020723455825774458

namespace A174398

/-- `or(2, n)+n-1+n` -/
def P11020723455825774458.Spec : Prop :=
  ∀ n, P11020723455825774458.a n = A174398 (n + 1)

end A174398

/-! ## A174398.P9218231774783475727

`a(n-4)+12` with `a(0)=1, a(1)=4, a(2)=5, a(3)=8`
-/

namespace A174398.P9218231774783475727
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 5, 8] fun n a =>
  a (n - 4) + 12

end

end A174398.P9218231774783475727

namespace A174398

/-- `a(n-4)+12` -/
def P9218231774783475727.Spec : Prop :=
  ∀ n, (P9218231774783475727.a n : ℤ) = A174398 (n + 1)

end A174398

/-! ## A174398.P14133178890417789400

`∑[6-a(n-2)]` with `a(0)=1, a(1)=3, a(2)=1`
-/

namespace A174398.P14133178890417789400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 1] fun n f1 =>
  6 - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174398.P14133178890417789400

namespace A174398

/-- `∑[6-a(n-2)]` -/
def P14133178890417789400.Spec : Prop :=
  ∀ n, P14133178890417789400.a n = A174398 (n + 1)

end A174398

/-! ## A174398.P11400979886491222935

`2*n-or(2, xor(n, -3))`
-/

namespace A174398.P11400979886491222935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - Int.lor 2 (Int.xor (n : ℤ) (-3))

end

end A174398.P11400979886491222935

namespace A174398

/-- `2*n-or(2, xor(n, -3))` -/
def P11400979886491222935.Spec : Prop :=
  ∀ n, P11400979886491222935.a n = A174398 (n + 1)

end A174398

/-! ## A174398.P15781486141746918065

`and(n, -3)+n+1+n`
-/

namespace A174398.P15781486141746918065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-3) + (n + 1 : ℤ) + (n : ℤ)

end

end A174398.P15781486141746918065

namespace A174398

/-- `and(n, -3)+n+1+n` -/
def P15781486141746918065.Spec : Prop :=
  ∀ n, P15781486141746918065.a n = A174398 (n + 1)

end A174398

/-! ## A174398.P995657913270609355

`abs(or(2, -(n+1)))+2*n`
-/

namespace A174398.P995657913270609355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor 2 (-(n + 1 : ℤ))| + (2 * n : ℤ)

end

end A174398.P995657913270609355

namespace A174398

/-- `abs(or(2, -(n+1)))+2*n` -/
def P995657913270609355.Spec : Prop :=
  ∀ n, P995657913270609355.a n = A174398 (n + 1)

end A174398

/-! ## A174398.P2985725186790283363

`6*(n-1)-a(n-2)` with `a(0)=1, a(1)=4`
-/

namespace A174398.P2985725186790283363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  6 * ((n : ℤ) - 1) - a (n - 2)

end

end A174398.P2985725186790283363

namespace A174398

/-- `6*(n-1)-a(n-2)` -/
def P2985725186790283363.Spec : Prop :=
  ∀ n, P2985725186790283363.a n = A174398 (n + 1)

end A174398

/-! ## A174398.P7040792141078874909

`eq[2, and(n+2, gcd(3, n)-(n+2))]`
-/

namespace A174398.P7040792141078874909
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 2 : ℤ) ((Nat.gcd 3 n : ℤ) - (n + 2 : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A174398.P7040792141078874909

namespace A174398

/-- `eq[2, and(n+2, gcd(3, n)-(n+2))]` -/
def P7040792141078874909.Spec : Prop :=
  ∀ n, (P7040792141078874909.a n : ℤ) = A174398 (n + 1)

end A174398

/-! ## A174398.P6092341068200841212

`lt[xor(n, n+2), (2*n+1)%6]`
-/

namespace A174398.P6092341068200841212
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) % 6

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A174398.P6092341068200841212

namespace A174398

/-- `lt[xor(n, n+2), (2*n+1)%6]` -/
def P6092341068200841212.Spec : Prop :=
  ∀ n, (P6092341068200841212.a n : ℤ) = A174398 (n + 1)

end A174398

/-! ## A174398.P4356113631614392615

`eq[n+3, gcd(2*(n+3), C(n+3, 3))]`
-/

namespace A174398.P4356113631614392615
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (2 * (n + 3)) (Nat.choose (n + 3) 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A174398.P4356113631614392615

namespace A174398

/-- `eq[n+3, gcd(2*(n+3), C(n+3, 3))]` -/
def P4356113631614392615.Spec : Prop :=
  ∀ n, (P4356113631614392615.a n : ℤ) = A174398 (n + 1)

end A174398

/-! ## A174398.P12327356093700198749

`(A269819(n+1)-3)/2`
-/

namespace A174398.P12327356093700198749
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A269819 (n + 1) - 3 : ℚ) / 2

end

end A174398.P12327356093700198749

namespace A174398

/-- `(A269819(n+1)-3)/2` -/
def P12327356093700198749.Spec : Prop :=
  ∀ n, P12327356093700198749.a n = (A174398 (n + 1) : ℚ)

end A174398

