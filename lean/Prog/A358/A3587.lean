import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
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
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C050
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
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
# A358700: a(n) is the number of binary digits of n^2.

The programs for A358700, the canonical program `A358700.P15587326783897008239` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358700 has offset 0).

The definition of A358700 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A358700.P10596352960228412977

`fp[sqrt(2^n)]`
-/

namespace A358700.P10596352960228412977
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (2 ^ n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A358700.P10596352960228412977

namespace A358700

/-- `fp[sqrt(2^n)]` -/
def P10596352960228412977.Spec : Prop :=
  ∀ n, (P10596352960228412977.a n : ℤ) = A358700 n

end A358700

/-! ## A358700.P5529279743552295728

`ceil(log2(1+n²))`
-/

namespace A358700.P5529279743552295728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (1 + n ^ 2 : ℝ)⌉

end

end A358700.P5529279743552295728

namespace A358700

/-- `ceil(log2(1+n²))` -/
def P5529279743552295728.Spec : Prop :=
  ∀ n, P5529279743552295728.a n = A358700 n

end A358700

/-! ## A358700.P8455620193465859085

`abs(floor(log2(acot(n²))))`
-/

namespace A358700.P8455620193465859085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |⌊Real.logb 2 (SequenceMachineLib.acot (n ^ 2 : ℝ))⌋|

end

end A358700.P8455620193465859085

namespace A358700

/-- `abs(floor(log2(acot(n²))))` -/
def P8455620193465859085.Spec : Prop :=
  ∀ n, P8455620193465859085.a n = A358700 n

end A358700

/-! ## A358700.P12731408688940771819

`-floor(log2(acot(n²)))`
-/

namespace A358700.P12731408688940771819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -⌊Real.logb 2 (SequenceMachineLib.acot (n ^ 2 : ℝ))⌋

end

end A358700.P12731408688940771819

namespace A358700

/-- `-floor(log2(acot(n²)))` -/
def P12731408688940771819.Spec : Prop :=
  ∀ n, P12731408688940771819.a n = A358700 n

end A358700

/-! ## A358700.P17498083839499784008

`and(ceil(log2(n*n+1)), -1)`
-/

namespace A358700.P17498083839499784008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ⌈Real.logb 2 (n * n + 1 : ℝ)⌉ (-1)

end

end A358700.P17498083839499784008

namespace A358700

/-- `and(ceil(log2(n*n+1)), -1)` -/
def P17498083839499784008.Spec : Prop :=
  ∀ n, P17498083839499784008.a n = A358700 n

end A358700

/-! ## A358700.P3955352936118510272

`floor(log2(lcm(2, 2*n²)+1))`
-/

namespace A358700.P3955352936118510272
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (Nat.lcm 2 (2 * n ^ 2) + 1)

end

end A358700.P3955352936118510272

namespace A358700

/-- `floor(log2(lcm(2, 2*n²)+1))` -/
def P3955352936118510272.Spec : Prop :=
  ∀ n, (P3955352936118510272.a n : ℤ) = A358700 n

end A358700

/-! ## A358700.P11941105757662552063

`floor(log2(-xor(2*n², -1)))`
-/

namespace A358700.P11941105757662552063
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (-Int.xor (2 * n ^ 2 : ℤ) (-1)).toNat

end

end A358700.P11941105757662552063

namespace A358700

/-- `floor(log2(-xor(2*n², -1)))` -/
def P11941105757662552063.Spec : Prop :=
  ∀ n, (P11941105757662552063.a n : ℤ) = A358700 n

end A358700

/-! ## A358700.P12416674821585524165

`floor(log2(C(2*n, 2)+1+n))`
-/

namespace A358700.P12416674821585524165
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (Nat.choose (2 * n) 2 + 1 + n)

end

end A358700.P12416674821585524165

namespace A358700

/-- `floor(log2(C(2*n, 2)+1+n))` -/
def P12416674821585524165.Spec : Prop :=
  ∀ n, (P12416674821585524165.a n : ℤ) = A358700 n

end A358700

/-! ## A358700.P10314708830812637534

`floor(log2(xor(2*n², char[9])+1))`
-/

namespace A358700.P10314708830812637534
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (Nat.xor (2 * n ^ 2) (if ∃ j, f1 j = n then 1 else 0) + 1)

end

end A358700.P10314708830812637534

namespace A358700

/-- `floor(log2(xor(2*n², char[9])+1))` -/
def P10314708830812637534.Spec : Prop :=
  ∀ n, (P10314708830812637534.a n : ℤ) = A358700 n

end A358700

/-! ## A358700.P13489241072278449571

`floor(a(n-1)+n²/2^a(n-1))` with `a(0)=0`
-/

namespace A358700.P13489241072278449571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(a (n - 1) : ℚ) + (n ^ 2 : ℚ) / (2 : ℚ) ^ (a (n - 1) : ℤ)⌋

end

end A358700.P13489241072278449571

namespace A358700

/-- `floor(a(n-1)+n²/2^a(n-1))` -/
def P13489241072278449571.Spec : Prop :=
  ∀ n, P13489241072278449571.a n = A358700 n

end A358700

/-! ## A358700.P15587326783897008239

`floor(log2(A058331(n)))`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A358700

/-- `floor(log2(A058331(n)))` -/
def P15587326783897008239.Spec : Prop :=
  ∀ n, (P15587326783897008239.a n : ℤ) = A358700 n

theorem P15587326783897008239.correct : P15587326783897008239.Spec := by
  intro n
  simp only [A358700]

end A358700

/-! ## A358700.P12000574564863170483

`floor(log2(A317298(n)-n))`
-/

namespace A358700.P12000574564863170483
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A317298 n - (n : ℤ)).toNat

end

end A358700.P12000574564863170483

namespace A358700

/-- `floor(log2(A317298(n)-n))` -/
def P12000574564863170483.Spec : Prop :=
  ∀ n, (P12000574564863170483.a n : ℤ) = A358700 n

end A358700

/-! ## A358700.P15474245189261840008

`floor(log2(A099392(2*n+1)))`
-/

namespace A358700.P15474245189261840008
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A099392 (2 * n + 1)).toNat

end

end A358700.P15474245189261840008

namespace A358700

/-- `floor(log2(A099392(2*n+1)))` -/
def P15474245189261840008.Spec : Prop :=
  ∀ n, (P15474245189261840008.a n : ℤ) = A358700 n

end A358700

/-! ## A358700.P1744561558150886007

`floor(log2(A061925(2*n)))`
-/

namespace A358700.P1744561558150886007
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A061925 (2 * n)).toNat

end

end A358700.P1744561558150886007

namespace A358700

/-- `floor(log2(A061925(2*n)))` -/
def P1744561558150886007.Spec : Prop :=
  ∀ n, (P1744561558150886007.a n : ℤ) = A358700 n

end A358700

/-! ## A358700.P11342108778290892535

`floor(log2(A097063(2*n)))`
-/

namespace A358700.P11342108778290892535
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A097063 (2 * n)).toNat

end

end A358700.P11342108778290892535

namespace A358700

/-- `floor(log2(A097063(2*n)))` -/
def P11342108778290892535.Spec : Prop :=
  ∀ n, (P11342108778290892535.a n : ℤ) = A358700 n

end A358700

/-! ## A358700.P705936231618969525

`floor(log2(A075855(2*n+1)))`
-/

namespace A358700.P705936231618969525
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A075855 (2 * n + 1)).toNat

end

end A358700.P705936231618969525

namespace A358700

/-- `floor(log2(A075855(2*n+1)))` -/
def P705936231618969525.Spec : Prop :=
  ∀ n, (P705936231618969525.a n : ℤ) = A358700 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P705936231618969525.correct : P705936231618969525.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A358700] [A358700.P705936231618969525.a, A358700.P15587326783897008239.a] [A058331, A058331.P11448505833250118096.a, A075855, A075855.P12372021429780826060.a]

end A358700

/-! ## A358700.P13536126952014837141

`floor(log2(A247375(2*n+1)))`
-/

namespace A358700.P13536126952014837141
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A247375 (2 * n + 1)).toNat

end

end A358700.P13536126952014837141

namespace A358700

/-- `floor(log2(A247375(2*n+1)))` -/
def P13536126952014837141.Spec : Prop :=
  ∀ n, (P13536126952014837141.a n : ℤ) = A358700 n

end A358700

/-! ## A358700.P16681497152988808410

`A213711(A071542(n²))`
-/

namespace A358700.P16681497152988808410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213711 (A071542 (n ^ 2)).toNat

end

end A358700.P16681497152988808410

namespace A358700

/-- `A213711(A071542(n²))` -/
def P16681497152988808410.Spec : Prop :=
  ∀ n, P16681497152988808410.a n = A358700 n

end A358700

/-! ## A358700.P12613079158760132031

`A303597(A372060(n²))`
-/

namespace A358700.P12613079158760132031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303597 (A372060 (n ^ 2)).toNat

end

end A358700.P12613079158760132031

namespace A358700

/-- `A303597(A372060(n²))` -/
def P12613079158760132031.Spec : Prop :=
  ∀ n, P12613079158760132031.a n = A358700 n

end A358700

/-! ## A358700.P3320842400235776126

`A130250(A229093(n+1))`
-/

namespace A358700.P3320842400235776126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130250 (A229093 (n + 1)).toNat

end

end A358700.P3320842400235776126

namespace A358700

/-- `A130250(A229093(n+1))` -/
def P3320842400235776126.Spec : Prop :=
  ∀ n, P3320842400235776126.a n = A358700 n

end A358700

/-!
# A358701: a(n) is the least number > 1 that needs n toggles in the trailing bits of its binary representation to become a square.

The programs for A358701, there is no canonical definition to state claims against.
-/

/-! ## A358701.P9588069566895826902

`A324475(n+4)+A324475(A116956(n))`
-/

namespace A358701.P9588069566895826902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324475 (n + 4) + A324475 (A116956 n).toNat

end

end A358701.P9588069566895826902

/-! ## A358701.P1736071217203128264

`A376214(A259114(n+1))+A270890(n+4)`
-/

namespace A358701.P1736071217203128264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376214 (A259114 (n + 1)).toNat + A270890 (n + 4)

end

end A358701.P1736071217203128264

/-!
# A358702: a(n) is the least k > 0 such that the sum of the decimal digits of k^2 is n, or 0 if no such k exists.

The programs for A358702, there is no canonical definition to state claims against.
-/

/-! ## A358702.P7932429567718667685

`sqrt(A062685(1+n))`
-/

namespace A358702.P7932429567718667685
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A062685 (1 + n) : ℝ)

end

end A358702.P7932429567718667685

/-! ## A358702.P17740282009129151981

`root(A062685(n+1), 2)`
-/

namespace A358702.P17740282009129151981
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A062685 (n + 1) : ℝ) ^ (1 / (2 : ℝ))

end

end A358702.P17740282009129151981

/-! ## A358702.P14161838019828556833

`A062685(n+1)^abs((A000122(n)-1)/2)`
-/

namespace A358702.P14161838019828556833
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A062685 (n + 1) : ℝ) ^ (|(A000122 n - 1 : ℚ) / 2| : ℝ)

end

end A358702.P14161838019828556833

/-! ## A358702.P18301274696694906187

`A062685(n+1)/A389004(n+1)`
-/

namespace A358702.P18301274696694906187
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062685 (n + 1) : ℚ) / (A389004 (n + 1) : ℚ)

end

end A358702.P18301274696694906187

/-! ## A358702.P3645223373153529874

`A056926(A062685(n+1))`
-/

namespace A358702.P3645223373153529874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (A062685 (n + 1)).toNat

end

end A358702.P3645223373153529874

/-!
# A358703: Sliding numbers: totals, without repetitions, of sums r + s, r >= s, such that 1/r + 1/s = (r + s)/10^k for some k >= 0.

The programs for A358703, there is no canonical definition to state claims against.
-/

/-! ## A358703.P8556596343409274779

`record[A103182(A103391(1+n))]`
-/

namespace A358703.P8556596343409274779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103182 (A103391 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A358703.P8556596343409274779

/-! ## A358703.P8161527040285289952

`record[A103182(A318891(1+n))]`
-/

namespace A358703.P8161527040285289952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103182 (A318891 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A358703.P8161527040285289952

/-! ## A358703.P2043795783348379873

`record[A103182(A336390(n+1))]`
-/

namespace A358703.P2043795783348379873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103182 (A336390 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A358703.P2043795783348379873

/-! ## A358703.P10592608065213778262

`record[A103182(n+1)%A103182(n+2)]`
-/

namespace A358703.P10592608065213778262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A103182 (n + 1)) (A103182 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A358703.P10592608065213778262

/-! ## A358703.P780643248995187386

`record[A103182(A269364(n+1))]`
-/

namespace A358703.P780643248995187386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103182 (A269364 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A358703.P780643248995187386

/-! ## A358703.P15751137233777337237

`record[A103182(A103221(n+2))]`
-/

namespace A358703.P15751137233777337237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103182 (A103221 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A358703.P15751137233777337237

/-! ## A358703.P2702073108791244325

`record[A103182(A290103(n+1))]`
-/

namespace A358703.P2702073108791244325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103182 (A290103 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A358703.P2702073108791244325

/-! ## A358703.P16383783018280803199

`record[A103182(A193592(n))]`
-/

namespace A358703.P16383783018280803199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103182 (A193592 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A358703.P16383783018280803199

/-! ## A358703.P16456125700774730149

`record[A103182(A002262(n)+1)]`
-/

namespace A358703.P16456125700774730149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103182 (A002262 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A358703.P16456125700774730149

/-!
# A358707: Number of cycles in the grid graph P_10 X P_n.

The programs for A358707, there is no canonical definition to state claims against.
-/

/-! ## A358707.P14099874636647601449

`A231829(A374010(n+1))`
-/

namespace A358707.P14099874636647601449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231829 (A374010 (n + 1)).toNat

end

end A358707.P14099874636647601449

/-!
# A358709: a(n) is the number of free, tree-like polyiamonds, of size 3*n+1, with 120-degree rotational symmetry formed of a central triangle and identical, non-intersecting snakes leading from each of its sides.

The programs for A358709, there is no canonical definition to state claims against.
-/

/-! ## A358709.P15945276727248376208

`A094820(A193919(∑[n]))`
-/

namespace A358709.P15945276727248376208
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094820 (A193919 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A358709.P15945276727248376208

/-! ## A358709.P17181892129520125485

`A111654(A151401(n+1))`
-/

namespace A358709.P17181892129520125485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111654 (A151401 (n + 1)).toNat

end

end A358709.P17181892129520125485

/-! ## A358709.P4084263350622096164

`A232746(A025268(n+2))`
-/

namespace A358709.P4084263350622096164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232746 (A025268 (n + 2)).toNat

end

end A358709.P4084263350622096164

/-! ## A358709.P16012085892159112442

`round(A074000(2*n+1)/A000351(n))`
-/

namespace A358709.P16012085892159112442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A074000 (2 * n + 1) : ℚ) / (A000351 n : ℚ))

end

end A358709.P16012085892159112442

/-! ## A358709.P15056292539327226196

`A000196(A061922(n))`
-/

namespace A358709.P15056292539327226196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A061922 n).toNat

end

end A358709.P15056292539327226196

/-!
# A358712: Number of self-avoiding closed paths on an n X 6 grid which pass through four corners ((0,0), (0,5), (n-1,5), (n-1,0)).

The programs for A358712, there is no canonical definition to state claims against.
-/

/-! ## A358712.P12146755231447081540

`A333513(Δ[A111396(n)])`
-/

namespace A358712.P12146755231447081540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111396 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333513 (f1 (n + 1) - f1 n).toNat

end

end A358712.P12146755231447081540

/-!
# A358713: Number of self-avoiding closed paths on an n X 7 grid which pass through four corners ((0,0), (0,6), (n-1,6), (n-1,0)).

The programs for A358713, there is no canonical definition to state claims against.
-/

/-! ## A358713.P1188498089894273010

`A333513(A046691(n+4))`
-/

namespace A358713.P1188498089894273010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333513 (A046691 (n + 4)).toNat

end

end A358713.P1188498089894273010

/-!
# A358714: a(n) = phi(n)^3.

The programs for A358714, the canonical program `A358714.P18170188776639681660` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358714 has offset 1).

The definition of A358714 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000010(n+1)^3` (program `A358714.P18170188776639681660`, by `A358714.P18170188776639681660.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A358714.P18170188776639681660

`A000010(n+1)^3`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A358714

/-- `A000010(n+1)^3` -/
def P18170188776639681660.Spec : Prop :=
  ∀ n, P18170188776639681660.a n = A358714 (n + 1)

theorem P18170188776639681660.correct : P18170188776639681660.Spec := by
  intro n
  simp only [A358714, Nat.add_sub_cancel]

end A358714

/-! ## A358714.P14155159306661443571

`((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])^3`
-/

namespace A358714.P14155159306661443571
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ)) ^ 3

end

end A358714.P14155159306661443571

namespace A358714

/-- `((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])^3` -/
def P14155159306661443571.Spec : Prop :=
  ∀ n, P14155159306661443571.a n = (A358714 (n + 1) : ℚ)

end A358714

/-! ## A358714.P8289815620949767035

`(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]*((n+1)/∏{p}[n+1, #]*∏{p}[1+n, #-1])²`
-/

namespace A358714.P8289815620949767035
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) * ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f3 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f4 n), ((p : ℤ) - 1) : ℤ) : ℚ)) ^ 2

end

end A358714.P8289815620949767035

namespace A358714

/-- `(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]*((n+1)/∏{p}[n+1, #]*∏{p}[1+n, #-1])²` -/
def P8289815620949767035.Spec : Prop :=
  ∀ n, P8289815620949767035.a n = (A358714 (n + 1) : ℚ)

end A358714

/-! ## A358714.P1914900439784192283

`Δ[A002088(n)]^3`
-/

namespace A358714.P1914900439784192283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 3

end

end A358714.P1914900439784192283

namespace A358714

/-- `Δ[A002088(n)]^3` -/
def P1914900439784192283.Spec : Prop :=
  ∀ n, P1914900439784192283.a n = A358714 (n + 1)

end A358714

/-! ## A358714.P4836666128784423622

`Δ[A005728(n)]^3`
-/

namespace A358714.P4836666128784423622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 3

end

end A358714.P4836666128784423622

namespace A358714

/-- `Δ[A005728(n)]^3` -/
def P4836666128784423622.Spec : Prop :=
  ∀ n, P4836666128784423622.a n = A358714 (n + 1)

end A358714

/-! ## A358714.P10852895826516900877

`A349137(Δ[n²])^3`
-/

namespace A358714.P10852895826516900877
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349137 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat ^ 3

end

end A358714.P10852895826516900877

namespace A358714

/-- `A349137(Δ[n²])^3` -/
def P10852895826516900877.Spec : Prop :=
  ∀ n, P10852895826516900877.a n = A358714 (n + 1)

end A358714

/-! ## A358714.P4829623855610802776

`sqrt(A127473(n+1)^3)`
-/

namespace A358714.P4829623855610802776
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A127473 (n + 1) ^ 3 : ℝ)

end

end A358714.P4829623855610802776

namespace A358714

/-- `sqrt(A127473(n+1)^3)` -/
def P4829623855610802776.Spec : Prop :=
  ∀ n, P4829623855610802776.a n = (A358714 (n + 1) : ℝ)

end A358714

/-! ## A358714.P18362589633168040757

`abs((-A000010(2*n-(n-1)))^3)`
-/

namespace A358714.P18362589633168040757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(-A000010 ((2 * n : ℤ) - ((n : ℤ) - 1)).toNat) ^ 3|

end

end A358714.P18362589633168040757

namespace A358714

/-- `abs((-A000010(2*n-(n-1)))^3)` -/
def P18362589633168040757.Spec : Prop :=
  ∀ n, P18362589633168040757.a n = A358714 (n + 1)

end A358714

/-! ## A358714.P11457343396132534123

`∑{d}[n+1, (n+1)/#*A008683(#)]^3`
-/

namespace A358714.P11457343396132534123
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), (n + 1 : ℚ) / (d : ℚ) * (A008683 d : ℚ)) ^ 3

end

end A358714.P11457343396132534123

namespace A358714

/-- `∑{d}[n+1, (n+1)/#*A008683(#)]^3` -/
def P11457343396132534123.Spec : Prop :=
  ∀ n, P11457343396132534123.a n = (A358714 (n + 1) : ℚ)

end A358714

/-! ## A358714.P14905930676487319138

`A000578(A000010(n+1))`
-/

namespace A358714.P14905930676487319138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (A000010 (n + 1)).toNat

end

end A358714.P14905930676487319138

namespace A358714

/-- `A000578(A000010(n+1))` -/
def P14905930676487319138.Spec : Prop :=
  ∀ n, P14905930676487319138.a n = A358714 (n + 1)

end A358714

/-! ## A358714.P17681647276843395898

`A000010(n+1)*A127473(n+1)`
-/

namespace A358714.P17681647276843395898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) * A127473 (n + 1)

end

end A358714.P17681647276843395898

namespace A358714

/-- `A000010(n+1)*A127473(n+1)` -/
def P17681647276843395898.Spec : Prop :=
  ∀ n, P17681647276843395898.a n = A358714 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17681647276843395898.correct : P17681647276843395898.Spec := by
  intro n
  simp only [A358714, Nat.add_sub_cancel, A358714.P17681647276843395898.a, A358714.P18170188776639681660.a, A000010, A000010.P4673923239450215316.a, A127473, A127473.P9698007400369304439.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A358714

/-! ## A358714.P17450952378901155736

`A361148(n+1)/A000010(n+1)`
-/

namespace A358714.P17450952378901155736
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A361148 (n + 1) : ℚ) / (A000010 (n + 1) : ℚ)

end

end A358714.P17450952378901155736

namespace A358714

/-- `A361148(n+1)/A000010(n+1)` -/
def P17450952378901155736.Spec : Prop :=
  ∀ n, P17450952378901155736.a n = (A358714 (n + 1) : ℚ)

end A358714

/-! ## A358714.P15356080250150668110

`A000010(n+1)²*Δ[A002088(n)]`
-/

namespace A358714.P15356080250150668110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) ^ 2 * (f1 (n + 1) - f1 n)

end

end A358714.P15356080250150668110

namespace A358714

/-- `A000010(n+1)²*Δ[A002088(n)]` -/
def P15356080250150668110.Spec : Prop :=
  ∀ n, P15356080250150668110.a n = A358714 (n + 1)

end A358714

/-! ## A358714.P5184921154366553918

`A000010(n+1)²*Δ[A005728(n)]`
-/

namespace A358714.P5184921154366553918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) ^ 2 * (f1 (n + 1) - f1 n)

end

end A358714.P5184921154366553918

namespace A358714

/-- `A000010(n+1)²*Δ[A005728(n)]` -/
def P5184921154366553918.Spec : Prop :=
  ∀ n, P5184921154366553918.a n = A358714 (n + 1)

end A358714

/-! ## A358714.P4842208921110185999

`A002618(n+1)²²/A238533(n+1)`
-/

namespace A358714.P4842208921110185999
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A002618 (n + 1) ^ 2) ^ 2 : ℚ) / (A238533 (n + 1) : ℚ)

end

end A358714.P4842208921110185999

namespace A358714

/-- `A002618(n+1)²²/A238533(n+1)` -/
def P4842208921110185999.Spec : Prop :=
  ∀ n, P4842208921110185999.a n = (A358714 (n + 1) : ℚ)

end A358714

/-! ## A358714.P6477091751765008339

`A053191(n+1)²²/A239443(n+1)`
-/

namespace A358714.P6477091751765008339
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A053191 (n + 1) ^ 2) ^ 2 : ℚ) / (A239443 (n + 1) : ℚ)

end

end A358714.P6477091751765008339

namespace A358714

/-- `A053191(n+1)²²/A239443(n+1)` -/
def P6477091751765008339.Spec : Prop :=
  ∀ n, P6477091751765008339.a n = (A358714 (n + 1) : ℚ)

end A358714

/-! ## A358714.P3657815178918377723

`A000010(lcm(2, n+1))²*A000010(n+1)`
-/

namespace A358714.P3657815178918377723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (Nat.lcm 2 (n + 1)) ^ 2 * A000010 (n + 1)

end

end A358714.P3657815178918377723

namespace A358714

/-- `A000010(lcm(2, n+1))²*A000010(n+1)` -/
def P3657815178918377723.Spec : Prop :=
  ∀ n, P3657815178918377723.a n = A358714 (n + 1)

end A358714

/-! ## A358714.P17843227960421158834

`∑{d}[n+1, A008683(#)*A338997((n+1)/#)]`
-/

namespace A358714.P17843227960421158834
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A338997 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A358714.P17843227960421158834

namespace A358714

/-- `∑{d}[n+1, A008683(#)*A338997((n+1)/#)]` -/
def P17843227960421158834.Spec : Prop :=
  ∀ n, P17843227960421158834.a n = A358714 (n + 1)

end A358714

/-! ## A358714.P438877621924471007

`∑{d}[n+1, A023900(#)*A342535((n+1)/#)]`
-/

namespace A358714.P438877621924471007
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A023900 d * A342535 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A358714.P438877621924471007

namespace A358714

/-- `∑{d}[n+1, A023900(#)*A342535((n+1)/#)]` -/
def P438877621924471007.Spec : Prop :=
  ∀ n, P438877621924471007.a n = A358714 (n + 1)

end A358714

/-! ## A358714.P11300578632816354749

`(A005728(n+1)-A005728(n))*A127473(n+1)`
-/

namespace A358714.P11300578632816354749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A005728 (n + 1) - A005728 n) * A127473 (n + 1)

end

end A358714.P11300578632816354749

namespace A358714

/-- `(A005728(n+1)-A005728(n))*A127473(n+1)` -/
def P11300578632816354749.Spec : Prop :=
  ∀ n, P11300578632816354749.a n = A358714 (n + 1)

end A358714

/-!
# A358715: a(n) is the number of distinct ways to cut an equilateral triangle with edges of size n into equilateral triangles with integer sides.

The programs for A358715, there is no canonical definition to state claims against.
-/

/-! ## A358715.P9263317585789679433

`(A073453((n+1)^(n+1))+2)/2`
-/

namespace A358715.P9263317585789679433
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A073453 ((n + 1) ^ (n + 1)) + 2 : ℚ) / 2

end

end A358715.P9263317585789679433

/-!
# A358716: a(n) is the number of inequivalent ways to cut an equilateral triangle with edges of size n into equilateral triangles with integer sides.

The programs for A358716, there is no canonical definition to state claims against.
-/

/-! ## A358716.P7186096906146369038

`A000174(A015451(n))*A087061(n+4)`
-/

namespace A358716.P7186096906146369038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000174 (A015451 n).toNat * A087061 (n + 4)

end

end A358716.P7186096906146369038

/-!
# A358717: A sequence of sorted primes 2 = p_1 < p_2 < ... < p_m such that (p_i + 1)/2 divides the product p_1*p_2*...*p_(i-1) of the earlier primes and each prime factor of (p_i-1)/2 is a prime factor of the product.

The programs for A358717, there is no canonical definition to state claims against.
-/

/-! ## A358717.P13030626670914937726

`A358719(A276156(n)+1)`
-/

namespace A358717.P13030626670914937726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358719 (A276156 n + 1).toNat

end

end A358717.P13030626670914937726

/-! ## A358717.P5944105083195278003

`A304713(A067847(n+1)+1)`
-/

namespace A358717.P5944105083195278003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304713 (A067847 (n + 1) + 1).toNat

end

end A358717.P5944105083195278003

/-! ## A358717.P1404420753722108017

`filter[A358719(n+1), A189141(#)]`
-/

namespace A358717.P1404420753722108017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358719 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A189141 (f1 j).toNat = 1) n)

end

end A358717.P1404420753722108017

/-! ## A358717.P2967828591416549547

`A328603(A246588(n)+A067847(n+1))`
-/

namespace A358717.P2967828591416549547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328603 (A246588 n + A067847 (n + 1)).toNat

end

end A358717.P2967828591416549547

/-!
# A358718: A sequence of sorted primes p_1 = 2, p_2 = 3, p_3 = 5, p_4 =7, p_5 < ... < p_m such that, for i >= 5, (p_i + 1)/2 divides the product p_1*p_2*...*p_(i-1) of the earlier primes and each prime factor of (p_i-1)/2 is a prime factor of the product p_1*p_2*...*p_(i-1).

The programs for A358718, there is no canonical definition to state claims against.
-/

/-! ## A358718.P12085971164370077982

`eq[A143098(A204454(n+1)), A363723(n)]`
-/

namespace A358718.P12085971164370077982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143098 (A204454 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363723 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358718.P12085971164370077982

/-! ## A358718.P6197196811967530101

`A050921(A339736(n+1))`
-/

namespace A358718.P6197196811967530101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050921 (A339736 (n + 1)).toNat

end

end A358718.P6197196811967530101

/-! ## A358718.P5697398479559661502

`eq[A321452(n), A350103(n)]`
-/

namespace A358718.P5697398479559661502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321452 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350103 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358718.P5697398479559661502

/-! ## A358718.P15892483358491943041

`eq[1, char[A000040(A154929(n))]]`
-/

namespace A358718.P15892483358491943041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A154929 n).toNat

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358718.P15892483358491943041

/-! ## A358718.P10296841894946486839

`filter[A385856(n+1), A267959(#)]`
-/

namespace A358718.P10296841894946486839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385856 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267959 (f1 j).toNat = 1) n)

end

end A358718.P10296841894946486839

/-!
# A358720: The lowest positive-integer center for a square spiral whose center lies in an n X n square of nonprimes.

The programs for A358720, there is no canonical definition to state claims against.
-/

/-! ## A358720.P13334958251178666365

`A062778(A288016(n))+A059826(n)`
-/

namespace A358720.P13334958251178666365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062778 (A288016 n).toNat + A059826 n

end

end A358720.P13334958251178666365

/-!
# A358723: Number of n-node rooted trees of edge-height equal to their number of leaves.

The programs for A358723, there is no canonical definition to state claims against.
-/

/-! ## A358723.P5919202033188386752

`A276429(A124625(n))+A266715(A042047(n))`
-/

namespace A358723.P5919202033188386752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276429 (A124625 n).toNat + A266715 (A042047 n).toNat

end

end A358723.P5919202033188386752

/-!
# A358724: Difference between the number of internal (non-leaf) nodes and the edge-height of the rooted tree with Matula-Goebel number n.

The programs for A358724, the canonical program `A358724.P6669633908810563997` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358724 has offset 1).

The definition of A358724 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A109082, A342507, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A358724.P6669633908810563997

`A342507(n+1)-A109082(n+1)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A358724

/-- `A342507(n+1)-A109082(n+1)` -/
def P6669633908810563997.Spec : Prop :=
  ∀ n, P6669633908810563997.a n = A358724 (n + 1)

theorem P6669633908810563997.correct : P6669633908810563997.Spec := by
  intro n
  simp only [A358724, Nat.add_sub_cancel]

end A358724

/-! ## A358724.P3240202213168635635

`A358729(A198328(1+n))`
-/

namespace A358724.P3240202213168635635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358729 (A198328 (1 + n)).toNat

end

end A358724.P3240202213168635635

namespace A358724

/-- `A358729(A198328(1+n))` -/
def P3240202213168635635.Spec : Prop :=
  ∀ n, P3240202213168635635.a n = A358724 (n + 1)

end A358724

/-! ## A358724.P12165263620658982622

`A366386(A198328(n+1))`
-/

namespace A358724.P12165263620658982622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366386 (A198328 (n + 1)).toNat

end

end A358724.P12165263620658982622

namespace A358724

/-- `A366386(A198328(n+1))` -/
def P12165263620658982622.Spec : Prop :=
  ∀ n, P12165263620658982622.a n = A358724 (n + 1)

end A358724

/-! ## A358724.P14022078192439111634

`A342507(n+1)+1-A358552(n+1)`
-/

namespace A358724.P14022078192439111634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342507 (n + 1) + (1 - A358552 (n + 1))

end

end A358724.P14022078192439111634

namespace A358724

/-- `A342507(n+1)+1-A358552(n+1)` -/
def P14022078192439111634.Spec : Prop :=
  ∀ n, P14022078192439111634.a n = A358724 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14022078192439111634.correct : P14022078192439111634.Spec := by
  intro n
  simp only [A358724, Nat.add_sub_cancel, A358724.P14022078192439111634.a, A358724.P6669633908810563997.a, A109082, A109082.P2849542924064461301.a, A342507, A342507.P14713030360092801855.a, A358552, A358552.P818502783784525105.a, A003963, A003963.P6853423646423809573.a, A103517, A103517.P5904106709824261984.a, A109129, A109129.P5306028924478752351.a, A196050, A196050.P11943135614677890186.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, A324922, A324922.P11869538492641672189.f1, A324922.P11869538492641672189.a, A366385, A366385.P9857088472437292857.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A003977, A003977.P11857829048812260673.f1, A003977.P11857829048812260673.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A023416, A023416.P8124303482289229133.a, A052126, A052126.P1944428405920482243.a, A053645, A053645.P13234994043849603743.a, A061395, A061395.P8431317036300486107.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A358724

/-! ## A358724.P9810738880736302584

`A358729(2*(n+1))-A109129(n+1)`
-/

namespace A358724.P9810738880736302584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358729 (2 * (n + 1)) - A109129 (n + 1)

end

end A358724.P9810738880736302584

namespace A358724

/-- `A358729(2*(n+1))-A109129(n+1)` -/
def P9810738880736302584.Spec : Prop :=
  ∀ n, P9810738880736302584.a n = A358724 (n + 1)

end A358724

/-! ## A358724.P14765467971683463402

`A366388(A000040(n+1))-A109082(n+1)`
-/

namespace A358724.P14765467971683463402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366388 (A000040 (n + 1)).toNat - A109082 (n + 1)

end

end A358724.P14765467971683463402

namespace A358724

/-- `A366388(A000040(n+1))-A109082(n+1)` -/
def P14765467971683463402.Spec : Prop :=
  ∀ n, P14765467971683463402.a n = A358724 (n + 1)

end A358724

/-! ## A358724.P247281519565198716

`A342507(A000040(n+1))-A358552(n+1)`
-/

namespace A358724.P247281519565198716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342507 (A000040 (n + 1)).toNat - A358552 (n + 1)

end

end A358724.P247281519565198716

namespace A358724

/-- `A342507(A000040(n+1))-A358552(n+1)` -/
def P247281519565198716.Spec : Prop :=
  ∀ n, P247281519565198716.a n = A358724 (n + 1)

end A358724

/-! ## A358724.P16095576470680352227

`A048379(A342507(n+1))-A358552(n+1)`
-/

namespace A358724.P16095576470680352227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048379 (A342507 (n + 1)).toNat - A358552 (n + 1)

end

end A358724.P16095576470680352227

namespace A358724

/-- `A048379(A342507(n+1))-A358552(n+1)` -/
def P16095576470680352227.Spec : Prop :=
  ∀ n, P16095576470680352227.a n = A358724 (n + 1)

end A358724

/-! ## A358724.P13935844820525237199

`A196050(n+1)+1-A109129(A000040(n+1))-A109082(n+1)`
-/

namespace A358724.P13935844820525237199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196050 (n + 1) + (1 - A109129 (A000040 (n + 1)).toNat) - A109082 (n + 1)

end

end A358724.P13935844820525237199

namespace A358724

/-- `A196050(n+1)+1-A109129(A000040(n+1))-A109082(n+1)` -/
def P13935844820525237199.Spec : Prop :=
  ∀ n, P13935844820525237199.a n = A358724 (n + 1)

end A358724

/-!
# A358725: Matula-Goebel numbers of rooted trees with a greater number of internal (non-leaf) vertices than edge-height.

The programs for A358725, there is no canonical definition to state claims against.
-/

/-! ## A358725.P16864208834148994542

`comp[A209636(n)-1]+1`
-/

namespace A358725.P16864208834148994542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209636 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A358725.P16864208834148994542

/-! ## A358725.P9234691757524201140

`comp[A209638(n)-1]+1`
-/

namespace A358725.P9234691757524201140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209638 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A358725.P9234691757524201140

/-! ## A358725.P13995990544793760188

`comp[∪[A080778(n+1), A209638(n)]]`
-/

namespace A358725.P13995990544793760188
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080778 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209638 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A358725.P13995990544793760188

/-! ## A358725.P14836934794072648329

`comp[∪[A296367(n+1), A209638(n)]]`
-/

namespace A358725.P14836934794072648329
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296367 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209638 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A358725.P14836934794072648329

/-! ## A358725.P545766288800772258

`comp[∪[A028668(n)-1, A209638(n)]]`
-/

namespace A358725.P545766288800772258
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028668 n - 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209638 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A358725.P545766288800772258

/-! ## A358725.P18085281672851338246

`comp[∪[n*A004171(n), A209638(n)]]`
-/

namespace A358725.P18085281672851338246
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A004171 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209638 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A358725.P18085281672851338246

/-! ## A358725.P14943576414791617446

`comp[∪[n*A190331(n), A209638(n)]]`
-/

namespace A358725.P14943576414791617446
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A190331 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209638 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A358725.P14943576414791617446

/-! ## A358725.P6090382866164753822

`comp[∪[n*A390334(n), A209638(n)]]`
-/

namespace A358725.P6090382866164753822
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A390334 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209638 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A358725.P6090382866164753822

/-! ## A358725.P8402779013865002574

`comp[∪[n*A270763(n+9), A209638(n)]]`
-/

namespace A358725.P8402779013865002574
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A270763 (n + 9)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209638 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A358725.P8402779013865002574

/-!
# A358726: Difference between the node-height and the number of leaves in the rooted tree with Matula-Goebel number n.

The programs for A358726, there is no canonical definition to state claims against.
-/

/-! ## A358726.P13688845841819669896

`A342507(1+n)-A358729(n+1)`
-/

namespace A358726.P13688845841819669896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342507 (1 + n) - A358729 (n + 1)

end

end A358726.P13688845841819669896

/-! ## A358726.P13476847316945673203

`A358552(n+1)-A109129(Δ[A007504(n)])`
-/

namespace A358726.P13476847316945673203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358552 (n + 1) - A109129 (f1 (n + 1) - f1 n).toNat

end

end A358726.P13476847316945673203

/-! ## A358726.P1879766888973035066

`A358552(n+1)-A109129(A000040(n+1))`
-/

namespace A358726.P1879766888973035066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358552 (n + 1) - A109129 (A000040 (n + 1)).toNat

end

end A358726.P1879766888973035066

/-! ## A358726.P17117761620773865669

`A358552(n+1)-A028310(A109129(n+1))`
-/

namespace A358726.P17117761620773865669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358552 (n + 1) - A028310 (A109129 (n + 1)).toNat

end

end A358726.P17117761620773865669

/-! ## A358726.P920549521149800511

`A366388(A000040(n+1))-A358729(n+1)`
-/

namespace A358726.P920549521149800511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366388 (A000040 (n + 1)).toNat - A358729 (n + 1)

end

end A358726.P920549521149800511

/-! ## A358726.P9986379144903786657

`A358552(n+1)-A109129(sqrt(A001248(n+1)))`
-/

namespace A358726.P9986379144903786657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358552 (n + 1) - A109129 (SequenceMachineLib.roundAway (Real.sqrt (A001248 (n + 1) : ℝ))).toNat

end

end A358726.P9986379144903786657

/-! ## A358726.P15169487927542331341

`A366388(A006093(n+1)+1)-A358729(n+1)`
-/

namespace A358726.P15169487927542331341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366388 (A006093 (n + 1) + 1).toNat - A358729 (n + 1)

end

end A358726.P15169487927542331341

/-! ## A358726.P8372685676661381068

`A366388(A040976(n+1)+2)-A358729(n+1)`
-/

namespace A358726.P8372685676661381068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366388 (A040976 (n + 1) + 2).toNat - A358729 (n + 1)

end

end A358726.P8372685676661381068

/-! ## A358726.P15617745530206420448

`A366388(A001748(n+1)/3)-A358729(n+1)`
-/

namespace A358726.P15617745530206420448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366388 (SequenceMachineLib.roundAway ((A001748 (n + 1) : ℚ) / 3)).toNat - A358729 (n + 1)

end

end A358726.P15617745530206420448

/-! ## A358726.P7138661893124987335

`A366388(A014692(n+1)+n)-A358729(n+1)`
-/

namespace A358726.P7138661893124987335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366388 (A014692 (n + 1) + (n : ℤ)).toNat - A358729 (n + 1)

end

end A358726.P7138661893124987335

/-!
# A358727: Matula-Goebel numbers of rooted trees with greater number of leaves (width) than node-height.

The programs for A358727, there is no canonical definition to state claims against.
-/

/-! ## A358727.P17316801135693561984

`lt[A358552(n+1), A109129(n+1)]+1`
-/

namespace A358727.P17316801135693561984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358552 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109129 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A358727.P17316801135693561984

/-! ## A358727.P18429304686856081248

`lt[A342507(n+1), A358729(n+1)]+1`
-/

namespace A358727.P18429304686856081248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342507 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358729 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A358727.P18429304686856081248

/-! ## A358727.P5840391580461681670

`A020725(lt[A342507(n+1), A358729(n+1)])`
-/

namespace A358727.P5840391580461681670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342507 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358729 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A358727.P5840391580461681670

/-! ## A358727.P3182838689730155217

`lt[A358726(n+1), 0]+1`
-/

namespace A358727.P3182838689730155217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358726 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A358727.P3182838689730155217

/-! ## A358727.P15487713533354988224

`lt[A358726(A028310(n))+1, 1]`
-/

namespace A358727.P15487713533354988224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358726 (A028310 n).toNat + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A358727.P15487713533354988224

/-!
# A358728: Number of n-node rooted trees whose node-height is less than their number of leaves.

The programs for A358728, there is no canonical definition to state claims against.
-/

/-! ## A358728.P17735161022282795034

`A360244(A291778(n))%A008705(n)`
-/

namespace A358728.P17735161022282795034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A360244 (A291778 n).toNat) (A008705 n)

end

end A358728.P17735161022282795034

/-! ## A358728.P1056060404957756223

`A209315((A000007(n)+n)*A277041(n))`
-/

namespace A358728.P1056060404957756223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209315 ((A000007 n + (n : ℤ)) * A277041 n).toNat

end

end A358728.P1056060404957756223

/-! ## A358728.P10220576375517261461

`A329257(A250099(n+1)+A074664(n+1))`
-/

namespace A358728.P10220576375517261461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329257 (A250099 (n + 1) + A074664 (n + 1)).toNat

end

end A358728.P10220576375517261461

/-! ## A358728.P11581746697070767256

`A024317(A267800(2*n+1)+A262126(n))`
-/

namespace A358728.P11581746697070767256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024317 (A267800 (2 * n + 1) + A262126 n).toNat

end

end A358728.P11581746697070767256

/-! ## A358728.P14625243483094439652

`A276571(A296533(n))-A296533(A276571(n))`
-/

namespace A358728.P14625243483094439652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276571 (A296533 n).toNat - A296533 (A276571 n).toNat

end

end A358728.P14625243483094439652

/-!
# A358729: Difference between the number of nodes and the node-height of the rooted tree with Matula-Goebel number n.

The programs for A358729, the canonical program `A358729.P14469414811249503562` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358729 has offset 1).

The definition of A358729 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A109082, A196050, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A358729.P14469414811249503562

`A196050(n+1)-A109082(n+1)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A358729

/-- `A196050(n+1)-A109082(n+1)` -/
def P14469414811249503562.Spec : Prop :=
  ∀ n, P14469414811249503562.a n = A358729 (n + 1)

theorem P14469414811249503562.correct : P14469414811249503562.Spec := by
  intro n
  simp only [A358729, Nat.add_sub_cancel]

end A358729

/-! ## A358729.P11824457847340146436

`A061775(n+1)-A358552(n+1)`
-/

namespace A358729.P11824457847340146436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061775 (n + 1) - A358552 (n + 1)

end

end A358729.P11824457847340146436

namespace A358729

/-- `A061775(n+1)-A358552(n+1)` -/
def P11824457847340146436.Spec : Prop :=
  ∀ n, P11824457847340146436.a n = A358729 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11824457847340146436.correct : P11824457847340146436.Spec := by
  intro n
  simp only [A358729, Nat.add_sub_cancel, A358729.P11824457847340146436.a, A358729.P14469414811249503562.a, A061775, A061775.P427790365559022256.a, A109082, A109082.P2849542924064461301.a, A196050, A196050.P11943135614677890186.a, A358552, A358552.P818502783784525105.a, A003963, A003963.P6853423646423809573.a, A366385, A366385.P9857088472437292857.a, A052126, A052126.P1944428405920482243.a, A061395, A061395.P8431317036300486107.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A006530, A006530.P7497384957521200611.a, A023416, A023416.P8124303482289229133.a, A029837, A029837.P1050578713049589.a, A053645, A053645.P13234994043849603743.a, A087207, A087207.P11502774318173954539.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A358729

/-! ## A358729.P3764951770625510625

`A061775(n+1)-(A109082(n+1)+1)`
-/

namespace A358729.P3764951770625510625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061775 (n + 1) - (A109082 (n + 1) + 1)

end

end A358729.P3764951770625510625

namespace A358729

/-- `A061775(n+1)-(A109082(n+1)+1)` -/
def P3764951770625510625.Spec : Prop :=
  ∀ n, P3764951770625510625.a n = A358729 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3764951770625510625.correct : P3764951770625510625.Spec := by
  intro n
  simp only [A358729, Nat.add_sub_cancel, A358729.P3764951770625510625.a, A358729.P14469414811249503562.a, A061775, A061775.P427790365559022256.a, A109082, A109082.P2849542924064461301.a, A196050, A196050.P11943135614677890186.a, A358552, A358552.P818502783784525105.a, A366385, A366385.P9857088472437292857.a, A003963, A003963.P6853423646423809573.a, A052126, A052126.P1944428405920482243.a, A061395, A061395.P8431317036300486107.a, A006530, A006530.P7497384957521200611.a, A029837, A029837.P1050578713049589.a, A087207, A087207.P11502774318173954539.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A358729

/-! ## A358729.P16901189084287496344

`A196050(n+1)+1-A358552(n+1)`
-/

namespace A358729.P16901189084287496344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196050 (n + 1) + (1 - A358552 (n + 1))

end

end A358729.P16901189084287496344

namespace A358729

/-- `A196050(n+1)+1-A358552(n+1)` -/
def P16901189084287496344.Spec : Prop :=
  ∀ n, P16901189084287496344.a n = A358729 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16901189084287496344.correct : P16901189084287496344.Spec := by
  intro n
  simp only [A358729, Nat.add_sub_cancel, A358729.P16901189084287496344.a, A358729.P14469414811249503562.a, A109082, A109082.P2849542924064461301.a, A196050, A196050.P11943135614677890186.a, A358552, A358552.P818502783784525105.a, A003963, A003963.P6853423646423809573.a, A366385, A366385.P9857088472437292857.a, A052126, A052126.P1944428405920482243.a, A061395, A061395.P8431317036300486107.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A006530, A006530.P7497384957521200611.a, A023416, A023416.P8124303482289229133.a, A029837, A029837.P1050578713049589.a, A053645, A053645.P13234994043849603743.a, A087207, A087207.P11502774318173954539.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A358729

/-! ## A358729.P14046429524636568033

`A061775(n+1)-A109082(A000040(n+1))`
-/

namespace A358729.P14046429524636568033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061775 (n + 1) - A109082 (A000040 (n + 1)).toNat

end

end A358729.P14046429524636568033

namespace A358729

/-- `A061775(n+1)-A109082(A000040(n+1))` -/
def P14046429524636568033.Spec : Prop :=
  ∀ n, P14046429524636568033.a n = A358729 (n + 1)

end A358729

/-! ## A358729.P11164605181848886888

`A072828(n+1)%A061775(n+1)-(A196058(A008593(n+1))-4)`
-/

namespace A358729.P11164605181848886888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A072828 (n + 1)) (A061775 (n + 1)) - (A196058 (A008593 (n + 1)).toNat - 4)

end

end A358729.P11164605181848886888

namespace A358729

/-- `A072828(n+1)%A061775(n+1)-(A196058(A008593(n+1))-4)` -/
def P11164605181848886888.Spec : Prop :=
  ∀ n, P11164605181848886888.a n = A358729 (n + 1)

end A358729

/-! ## A358729.P14643493426565412597

`A196050(n+1)-A196058((n+1)²)/2`
-/

namespace A358729.P14643493426565412597
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A196050 (n + 1) : ℚ) - (A196058 ((n + 1) ^ 2) : ℚ) / 2

end

end A358729.P14643493426565412597

namespace A358729

/-- `A196050(n+1)-A196058((n+1)²)/2` -/
def P14643493426565412597.Spec : Prop :=
  ∀ n, P14643493426565412597.a n = (A358729 (n + 1) : ℚ)

end A358729

/-! ## A358729.P1673138972241224598

`A342507(n+1)-A358726(n+1)`
-/

namespace A358729.P1673138972241224598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342507 (n + 1) - A358726 (n + 1)

end

end A358729.P1673138972241224598

namespace A358729

/-- `A342507(n+1)-A358726(n+1)` -/
def P1673138972241224598.Spec : Prop :=
  ∀ n, P1673138972241224598.a n = A358729 (n + 1)

end A358729

/-!
# A358730: Positions of first appearances in A358729 (number of nodes minus node-height).

The programs for A358730, there is no canonical definition to state claims against.
-/

/-! ## A358730.P5079383702818934296

`ogf((1+4x+5x^2+4x^3+3x^4+6x^5)/(1-3x^2))`
-/

namespace A358730.P5079383702818934296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, 5, 4, 3, 6] [1, 0, -3] n

end

end A358730.P5079383702818934296

/-!
# A358731: Matula-Goebel numbers of rooted trees whose number of nodes is one more than their node-height.

The programs for A358731, there is no canonical definition to state claims against.
-/

/-! ## A358731.P6318552498238400606

`eq[1, A358729(n+1)]+1`
-/

namespace A358731.P6318552498238400606
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358729 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A358731.P6318552498238400606

/-! ## A358731.P3278859770206785941

`eq[1, A358729(A028310(n))]`
-/

namespace A358731.P3278859770206785941
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358729 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A358731.P3278859770206785941

/-! ## A358731.P18431912568753610097

`eq[1, A358729(A008578(n+1))]`
-/

namespace A358731.P18431912568753610097
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358729 (A008578 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A358731.P18431912568753610097

/-! ## A358731.P14025646929784419738

`A020725(eq[1, A358729(n+1)])`
-/

namespace A358731.P14025646929784419738
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358729 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A358731.P14025646929784419738

/-! ## A358731.P15411752307433190594

`eq[1, A358729(A233583(n+1))]`
-/

namespace A358731.P15411752307433190594
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358729 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A358731.P15411752307433190594

/-!
# A358732: Number of labeled trees covering 2n nodes, half of which are leaves.

The programs for A358732, there is no canonical definition to state claims against.
-/

/-! ## A358732.P5334514531050523893

`4*A211402(A001844(n))`
-/

namespace A358732.P5334514531050523893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A211402 (A001844 n).toNat

end

end A358732.P5334514531050523893

/-! ## A358732.P17614224298691599293

`record[A000122(2*n+3)*A055302(n+1)]`
-/

namespace A358732.P17614224298691599293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 (2 * n + 3) * A055302 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A358732.P17614224298691599293

/-!
# A358734: Number of down-steps (1,-1) among all n-length nondecreasing Dyck paths with air pockets.

The programs for A358734, the canonical program `A358734.P14021583140207721852` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358734 has offset 2).

The definition of A358734 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358734.P14021583140207721852

`ogf((1-5x+9x^2-7x^3+2x^4+x^5-x^6)/(1-5x+7x^2-4x^4))`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A358734

/-- `ogf((1-5x+9x^2-7x^3+2x^4+x^5-x^6)/(1-5x+7x^2-4x^4))` -/
def P14021583140207721852.Spec : Prop :=
  ∀ n, P14021583140207721852.a n = A358734 (n + 2)

theorem P14021583140207721852.correct : P14021583140207721852.Spec := by
  intro n
  simp only [A358734, Nat.add_sub_cancel]

end A358734

/-! ## A358734.P5142631028275823930

`A276581(A323930(n+1))-A079955(n+1)`
-/

namespace A358734.P5142631028275823930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276581 (A323930 (n + 1)).toNat - A079955 (n + 1)

end

end A358734.P5142631028275823930

namespace A358734

/-- `A276581(A323930(n+1))-A079955(n+1)` -/
def P5142631028275823930.Spec : Prop :=
  ∀ n, P5142631028275823930.a n = A358734 (n + 2)

end A358734

/-!
# A358735: Triangular array read by rows. T(n, k) is the coefficient of x^k in a(n+3) where a(1) = a(2) = a(3) = 1 and a(m+2) = (m*x + 2)*a(m+1) - a(m) for all m in Z.

The programs for A358735, there is no canonical definition to state claims against.
-/

/-! ## A358735.P5532882898338033982

`row(n)*T(n-1,k-1)+2*T(n-1,k)-T(n-2,k)` with `a(0)=1, a(1)=1`
-/

namespace A358735.P5532882898338033982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (SequenceMachineLib.triRow n : ℤ) * SequenceMachineLib.triUpLeft a n + 2 * SequenceMachineLib.triUp a n - SequenceMachineLib.triUp2 a n

end

end A358735.P5532882898338033982

/-!
# A358737: a(n) is the greatest prime number dividing A359098(n).

The programs for A358737, there is no canonical definition to state claims against.
-/

/-! ## A358737.P8903579122672374813

`A006530(A359098(n+1))`
-/

namespace A358737.P8903579122672374813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A359098 (n + 1)).toNat

end

end A358737.P8903579122672374813

/-! ## A358737.P6308735839728031477

`A070229(A359098(n+1))-A162672(A359651(n+1))`
-/

namespace A358737.P6308735839728031477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070229 (A359098 (n + 1)).toNat - A162672 (A359651 (n + 1)).toNat

end

end A358737.P6308735839728031477

/-! ## A358737.P6409873588695558980

`A025492(A002260(3*n+2)*A359098(n+1))`
-/

namespace A358737.P6409873588695558980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025492 (A002260 (3 * n + 2) * A359098 (n + 1)).toNat

end

end A358737.P6409873588695558980

/-! ## A358737.P1702106313298305526

`A025492(lcm(A061554(n+3), A359098(n+1)))`
-/

namespace A358737.P1702106313298305526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025492 (Int.lcm (A061554 (n + 3)) (A359098 (n + 1)))

end

end A358737.P1702106313298305526

/-!
# A358738: Expansion of Sum_{k>=0} k! * ( x/(1 - k*x) )^k.

The programs for A358738, there is no canonical definition to state claims against.
-/

/-! ## A358738.P6975732073913340287

`A006153(n)-(n-1)*a(n-1)` with `a(0)=1`
-/

namespace A358738.P6975732073913340287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A006153 n - ((n : ℤ) - 1) * a (n - 1)

end

end A358738.P6975732073913340287

/-! ## A358738.P13187422779565312127

`A023055(A000670(n))`
-/

namespace A358738.P13187422779565312127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023055 (A000670 n).toNat

end

end A358738.P13187422779565312127

/-!
# A358739: Triangular array read by rows. T(n,k) is the number of n X n matrices A over F_2 such that Sum_{phi} nullity(phi(A)) = k where the sum is over all monic irreducible polynomials in F_2[x] that divide the characteristic polynomial of A, n >= 1, 1 <= k <= n.

The programs for A358739, there is no canonical definition to state claims against.
-/

/-! ## A358739.P11055045356637380412

`A384442(A084221(n))`
-/

namespace A358739.P11055045356637380412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384442 (A084221 n).toNat

end

end A358739.P11055045356637380412

/-!
# A358740: Expansion of Sum_{k>=0} k! * ( k * x/(1 - k*x) )^k.

The programs for A358740, there is no canonical definition to state claims against.
-/

/-! ## A358740.P13528441695383427256

`A096174(A001044(n))-A389321(n)`
-/

namespace A358740.P13528441695383427256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096174 (A001044 n).toNat - A389321 n

end

end A358740.P13528441695383427256

/-!
# A358741: Expansion of Sum_{k>=0} k! * ( k * x/(1 - x) )^k.

The programs for A358741, there is no canonical definition to state claims against.
-/

/-! ## A358741.P13926680361493349355

`A076610(A111491(n)-A124765(n))`
-/

namespace A358741.P13926680361493349355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (A111491 n - A124765 n).toNat

end

end A358741.P13926680361493349355

/-!
# A358742: First of three consecutive primes p,q,r such that p^3 + q^3 - r^3 is prime.

The programs for A358742, there is no canonical definition to state claims against.
-/

/-! ## A358742.P8216505044394690031

`p?[A064353(2*n+3)*A342779(2*n+1)]`
-/

namespace A358742.P8216505044394690031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064353 (2 * n + 3) * A342779 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A358742.P8216505044394690031

/-! ## A358742.P4073822277534674589

`A023204(eq[A035100(3*n+5), A173201(n+1)])`
-/

namespace A358742.P4073822277534674589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035100 (3 * n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173201 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023204 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A358742.P4073822277534674589

/-!
# A358743: First of three consecutive primes p,q,r such that p+q-r is prime.

The programs for A358743, there is no canonical definition to state claims against.
-/

/-! ## A358743.P11827198578303321702

`p?[lt[Δ[A285803(n+1)], 15]]`
-/

namespace A358743.P11827198578303321702
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285803 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  15

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f4 j : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A358743.P11827198578303321702

/-! ## A358743.P15892009141727771494

`p?[lt[1, Δ[A261350(2*(n+2))]]]`
-/

namespace A358743.P15892009141727771494
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261350 (2 * (n + 2))

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f4 (n + 1) - f4 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A358743.P15892009141727771494

/-! ## A358743.P12652981068830849593

`∩[A023236(n+1), A135777(n+1)]`
-/

namespace A358743.P12652981068830849593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023236 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135777 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358743.P12652981068830849593

/-! ## A358743.P16558753755434619145

`∩[A023236(n+1), A182757(n+1)]`
-/

namespace A358743.P16558753755434619145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023236 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182757 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358743.P16558753755434619145

/-! ## A358743.P11806232105924739819

`lt[A294904(A278583(n+1)-n²), 1]`
-/

namespace A358743.P11806232105924739819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294904 (A278583 (n + 1) - (n ^ 2 : ℤ)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A358743.P11806232105924739819

/-!
# A358744: First of three consecutive primes p, q, r such that p + q - r, p^2 + q^2 - r^2 and p^3 + q^3 - r^3 are all prime.

The programs for A358744, there is no canonical definition to state claims against.
-/

/-! ## A358744.P6713386480558668516

`A255581(A280093(n)%A023204(2*n+3))`
-/

namespace A358744.P6713386480558668516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255581 (Int.tmod (A280093 n) (A023204 (2 * n + 3))).toNat

end

end A358744.P6713386480558668516

/-!
# A358745: a(n) is the least prime p that is the first of three consecutive primes p, q, r such that p^i + q^i - r^i is prime for i from 1 to n but not n+1.

The programs for A358745, there is no canonical definition to state claims against.
-/

/-! ## A358745.P9679556388302283843

`A006530(A003465(n)+A000400(n))`
-/

namespace A358745.P9679556388302283843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A003465 n + A000400 n).toNat

end

end A358745.P9679556388302283843

/-!
# A358746: The number of vertices formed when every pair of n points, placed at the vertices of a regular n-gon, are connected by a circle and where the points lie at the ends of the circle's diameter.

The programs for A358746, there is no canonical definition to state claims against.
-/

/-! ## A358746.P8852664180080988566

`A358783(n+2)-A358782(n+2)+1`
-/

namespace A358746.P8852664180080988566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358783 (n + 2) - A358782 (n + 2) + 1

end

end A358746.P8852664180080988566

/-! ## A358746.P17237020467452310080

`A358783(n+2)-A023443(A358782(n+2))`
-/

namespace A358746.P17237020467452310080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358783 (n + 2) - A023443 (A358782 (n + 2)).toNat

end

end A358746.P17237020467452310080

/-!
# A358747: Lexicographically earliest infinite sequence such that for all i, j, a(i) = a(j) => f(i) = f(j), where f(n) = [A007814(n), A007949(n), A324198(n)] when n > 1, with f(1) = 1.

The programs for A358747, there is no canonical definition to state claims against.
-/

/-! ## A358747.P6123218308467115342

`A358230(n+1)%A003374(A236560(2*n+7))`
-/

namespace A358747.P6123218308467115342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A358230 (n + 1)) (A003374 (A236560 (2 * n + 7)).toNat)

end

end A358747.P6123218308467115342

/-!
# A358748: Numbers k such that A358669(k) == 1 (mod 4).

The programs for A358748, the canonical program `A358748.P10367628953143471274` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358748 has offset 1).

The definition of A358748 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A358748.P10367628953143471274

`filter[2*n, A358758(#)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A358748

/-- `filter[2*n, A358758(#)]` -/
def P10367628953143471274.Spec : Prop :=
  ∀ n, (P10367628953143471274.a n : ℤ) = A358748 (n + 1)

theorem P10367628953143471274.correct : P10367628953143471274.Spec := by
  intro n
  simp only [A358748, Nat.add_sub_cancel]

end A358748

/-! ## A358748.P4279311681586512463

`lt[0, A358758(n)]`
-/

namespace A358748.P4279311681586512463
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A358748.P4279311681586512463

namespace A358748

/-- `lt[0, A358758(n)]` -/
def P4279311681586512463.Spec : Prop :=
  ∀ n, (P4279311681586512463.a n : ℤ) = A358748 (n + 1)

end A358748

/-! ## A358748.P14947179621060255242

`eq[A152822(n), A358759(n)]`
-/

namespace A358748.P14947179621060255242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152822 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358759 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358748.P14947179621060255242

namespace A358748

/-- `eq[A152822(n), A358759(n)]` -/
def P14947179621060255242.Spec : Prop :=
  ∀ n, (P14947179621060255242.a n : ℤ) = A358748 (n + 1)

end A358748

/-! ## A358748.P6733184902984323466

`eq[A010121(n), A358758(n)]`
-/

namespace A358748.P6733184902984323466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010121 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358748.P6733184902984323466

namespace A358748

/-- `eq[A010121(n), A358758(n)]` -/
def P6733184902984323466.Spec : Prop :=
  ∀ n, (P6733184902984323466.a n : ℤ) = A358748 (n + 1)

end A358748

/-! ## A358748.P7680137204838698637

`eq[A010129(n), A358758(n)]`
-/

namespace A358748.P7680137204838698637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010129 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358748.P7680137204838698637

namespace A358748

/-- `eq[A010129(n), A358758(n)]` -/
def P7680137204838698637.Spec : Prop :=
  ∀ n, (P7680137204838698637.a n : ℤ) = A358748 (n + 1)

end A358748

/-! ## A358748.P2913845054726750040

`eq[A010130(n), A358758(n)]`
-/

namespace A358748.P2913845054726750040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010130 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358748.P2913845054726750040

namespace A358748

/-- `eq[A010130(n), A358758(n)]` -/
def P2913845054726750040.Spec : Prop :=
  ∀ n, (P2913845054726750040.a n : ℤ) = A358748 (n + 1)

end A358748

/-! ## A358748.P1438374942398365179

`eq[A010153(n), A358758(n)]`
-/

namespace A358748.P1438374942398365179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010153 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358748.P1438374942398365179

namespace A358748

/-- `eq[A010153(n), A358758(n)]` -/
def P1438374942398365179.Spec : Prop :=
  ∀ n, (P1438374942398365179.a n : ℤ) = A358748 (n + 1)

end A358748

/-! ## A358748.P4371270483173513821

`eq[A010162(n), A358758(n)]`
-/

namespace A358748.P4371270483173513821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010162 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358748.P4371270483173513821

namespace A358748

/-- `eq[A010162(n), A358758(n)]` -/
def P4371270483173513821.Spec : Prop :=
  ∀ n, (P4371270483173513821.a n : ℤ) = A358748 (n + 1)

end A358748

/-! ## A358748.P15284935205271315716

`eq[A010163(n), A358758(n)]`
-/

namespace A358748.P15284935205271315716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010163 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358748.P15284935205271315716

namespace A358748

/-- `eq[A010163(n), A358758(n)]` -/
def P15284935205271315716.Spec : Prop :=
  ∀ n, (P15284935205271315716.a n : ℤ) = A358748 (n + 1)

end A358748

/-! ## A358748.P7672073302172371991

`eq[A000034(n), A358758(n)]`
-/

namespace A358748.P7672073302172371991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358748.P7672073302172371991

namespace A358748

/-- `eq[A000034(n), A358758(n)]` -/
def P7672073302172371991.Spec : Prop :=
  ∀ n, (P7672073302172371991.a n : ℤ) = A358748 (n + 1)

end A358748

/-! ## A358748.P16555836489664106501

`eq[A001492(n), A358758(n)]`
-/

namespace A358748.P16555836489664106501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001492 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358748.P16555836489664106501

namespace A358748

/-- `eq[A001492(n), A358758(n)]` -/
def P16555836489664106501.Spec : Prop :=
  ∀ n, (P16555836489664106501.a n : ℤ) = A358748 (n + 1)

end A358748

/-! ## A358748.P14593143184934464187

`eq[A007879(n), A358758(n)]`
-/

namespace A358748.P14593143184934464187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007879 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358748.P14593143184934464187

namespace A358748

/-- `eq[A007879(n), A358758(n)]` -/
def P14593143184934464187.Spec : Prop :=
  ∀ n, (P14593143184934464187.a n : ℤ) = A358748 (n + 1)

end A358748

/-! ## A358748.P4124892123404463766

`eq[A010174(n), A358758(n)]`
-/

namespace A358748.P4124892123404463766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010174 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358748.P4124892123404463766

namespace A358748

/-- `eq[A010174(n), A358758(n)]` -/
def P4124892123404463766.Spec : Prop :=
  ∀ n, (P4124892123404463766.a n : ℤ) = A358748 (n + 1)

end A358748

/-! ## A358748.P964749848030740920

`eq[A010192(n), A358758(n)]`
-/

namespace A358748.P964749848030740920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010192 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358748.P964749848030740920

namespace A358748

/-- `eq[A010192(n), A358758(n)]` -/
def P964749848030740920.Spec : Prop :=
  ∀ n, (P964749848030740920.a n : ℤ) = A358748 (n + 1)

end A358748

/-! ## A358748.P10393614900470154208

`eq[A010194(n), A358758(n)]`
-/

namespace A358748.P10393614900470154208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010194 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358748.P10393614900470154208

namespace A358748

/-- `eq[A010194(n), A358758(n)]` -/
def P10393614900470154208.Spec : Prop :=
  ∀ n, (P10393614900470154208.a n : ℤ) = A358748 (n + 1)

end A358748

/-! ## A358748.P13346352712870246308

`eq[A010195(n), A358758(n)]`
-/

namespace A358748.P13346352712870246308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010195 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358748.P13346352712870246308

namespace A358748

/-- `eq[A010195(n), A358758(n)]` -/
def P13346352712870246308.Spec : Prop :=
  ∀ n, (P13346352712870246308.a n : ℤ) = A358748 (n + 1)

end A358748

/-! ## A358748.P13731983452901925553

`eq[A010204(n), A358758(n)]`
-/

namespace A358748.P13731983452901925553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010204 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358748.P13731983452901925553

namespace A358748

/-- `eq[A010204(n), A358758(n)]` -/
def P13731983452901925553.Spec : Prop :=
  ∀ n, (P13731983452901925553.a n : ℤ) = A358748 (n + 1)

end A358748

/-! ## A358748.P10240243670557074841

`eq[A010207(n), A358758(n)]`
-/

namespace A358748.P10240243670557074841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010207 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358748.P10240243670557074841

namespace A358748

/-- `eq[A010207(n), A358758(n)]` -/
def P10240243670557074841.Spec : Prop :=
  ∀ n, (P10240243670557074841.a n : ℤ) = A358748 (n + 1)

end A358748

/-! ## A358748.P1498160395608411486

`eq[A010209(n), A358758(n)]`
-/

namespace A358748.P1498160395608411486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010209 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358748.P1498160395608411486

namespace A358748

/-- `eq[A010209(n), A358758(n)]` -/
def P1498160395608411486.Spec : Prop :=
  ∀ n, (P1498160395608411486.a n : ℤ) = A358748 (n + 1)

end A358748

/-! ## A358748.P7564098045875523742

`eq[A010216(n), A358758(n)]`
-/

namespace A358748.P7564098045875523742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010216 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358748.P7564098045875523742

namespace A358748

/-- `eq[A010216(n), A358758(n)]` -/
def P7564098045875523742.Spec : Prop :=
  ∀ n, (P7564098045875523742.a n : ℤ) = A358748 (n + 1)

end A358748

/-!
# A358749: Numbers k such that A358669(k) == 3 (mod 4).

The programs for A358749, the canonical program `A358749.P2402015268471629723` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358749 has offset 1).

The definition of A358749 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6222 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A358749.P5534989714391244993

`filter[2*n, A358759(#)]`
-/

namespace A358749.P5534989714391244993
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358759 (f1 j) = 1) n)

end

end A358749.P5534989714391244993

namespace A358749

/-- `filter[2*n, A358759(#)]` -/
def P5534989714391244993.Spec : Prop :=
  ∀ n, (P5534989714391244993.a n : ℤ) = A358749 (n + 1)

end A358749

/-! ## A358749.P299210929632728178

`eq[1, A358759(n)]`
-/

namespace A358749.P299210929632728178
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358759 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A358749.P299210929632728178

namespace A358749

/-- `eq[1, A358759(n)]` -/
def P299210929632728178.Spec : Prop :=
  ∀ n, (P299210929632728178.a n : ℤ) = A358749 (n + 1)

end A358749

/-! ## A358749.P15764743928202536770

`lt[6, 5^val(A358765(n)+1, 2)]`
-/

namespace A358749.P15764743928202536770
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 ^ SequenceMachineLib.valuation (A358765 n + 1).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A358749.P15764743928202536770

namespace A358749

/-- `lt[6, 5^val(A358765(n)+1, 2)]` -/
def P15764743928202536770.Spec : Prop :=
  ∀ n, (P15764743928202536770.a n : ℤ) = A358749 (n + 1)

end A358749

/-! ## A358749.P2402015268471629723

`lt[1, A214546(A358765(n))]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A358749

/-- `lt[1, A214546(A358765(n))]` -/
def P2402015268471629723.Spec : Prop :=
  ∀ n, (P2402015268471629723.a n : ℤ) = A358749 (n + 1)

theorem P2402015268471629723.correct : P2402015268471629723.Spec := by
  intro n
  simp only [A358749, Nat.add_sub_cancel]

end A358749

/-! ## A358749.P12889682181189396477

`eq[A152822(n), A358758(n)]`
-/

namespace A358749.P12889682181189396477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152822 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358749.P12889682181189396477

namespace A358749

/-- `eq[A152822(n), A358758(n)]` -/
def P12889682181189396477.Spec : Prop :=
  ∀ n, (P12889682181189396477.a n : ℤ) = A358749 (n + 1)

end A358749

/-! ## A358749.P4984734219607766835

`eq[A329686(n), A358758(n)]`
-/

namespace A358749.P4984734219607766835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329686 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358749.P4984734219607766835

namespace A358749

/-- `eq[A329686(n), A358758(n)]` -/
def P4984734219607766835.Spec : Prop :=
  ∀ n, (P4984734219607766835.a n : ℤ) = A358749 (n + 1)

end A358749

/-! ## A358749.P18198326981693511645

`eq[A193382(n), A358758(n)]`
-/

namespace A358749.P18198326981693511645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193382 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358749.P18198326981693511645

namespace A358749

/-- `eq[A193382(n), A358758(n)]` -/
def P18198326981693511645.Spec : Prop :=
  ∀ n, (P18198326981693511645.a n : ℤ) = A358749 (n + 1)

end A358749

/-! ## A358749.P14715694911893590863

`eq[A193383(n+2), A358758(n)]`
-/

namespace A358749.P14715694911893590863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193383 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358749.P14715694911893590863

namespace A358749

/-- `eq[A193383(n+2), A358758(n)]` -/
def P14715694911893590863.Spec : Prop :=
  ∀ n, (P14715694911893590863.a n : ℤ) = A358749 (n + 1)

end A358749

/-! ## A358749.P181950820200884293

`eq[A009116(n), A358758(n)]`
-/

namespace A358749.P181950820200884293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009116 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358749.P181950820200884293

namespace A358749

/-- `eq[A009116(n), A358758(n)]` -/
def P181950820200884293.Spec : Prop :=
  ∀ n, (P181950820200884293.a n : ℤ) = A358749 (n + 1)

end A358749

/-! ## A358749.P3042079400819038669

`eq[A146559(n), A358758(n)]`
-/

namespace A358749.P3042079400819038669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146559 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358749.P3042079400819038669

namespace A358749

/-- `eq[A146559(n), A358758(n)]` -/
def P3042079400819038669.Spec : Prop :=
  ∀ n, (P3042079400819038669.a n : ℤ) = A358749 (n + 1)

end A358749

/-!
# A358750: a(n) = 1 if A349905(n) is a multiple of 4, otherwise 0. Here A349905(n) is the arithmetic derivative applied to the prime shifted n.

The programs for A358750, the canonical program `A358750.P15552411444014869718` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358750 has offset 1).

The definition of A358750 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A353494, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A358750.P18397553929312931965

`A065043(n+1)-A358752(n+1)`
-/

namespace A358750.P18397553929312931965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065043 (n + 1) - A358752 (n + 1)

end

end A358750.P18397553929312931965

namespace A358750

/-- `A065043(n+1)-A358752(n+1)` -/
def P18397553929312931965.Spec : Prop :=
  ∀ n, P18397553929312931965.a n = A358750 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18397553929312931965.correct : P18397553929312931965.Spec := by
  intro n
  simp only [A358750, Nat.add_sub_cancel, A358750.P18397553929312931965.a, A358750.P15552411444014869718.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A065043, A065043.P15027714353296076488.a, A353494, A353494.P1731275669607245434.a, A358752, A358752.P5898709040952930086.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A007421, A007421.P6096517627125049268.a, A369669, A369669.P5620005508573429478.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A068346, A068346.P16736836852944168196.a, A349394, A349394.P210516795435731064.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A358750

/-! ## A358750.P15552411444014869718

`A353494(A003961(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A358750

/-- `A353494(A003961(n+1))` -/
def P15552411444014869718.Spec : Prop :=
  ∀ n, P15552411444014869718.a n = A358750 (n + 1)

theorem P15552411444014869718.correct : P15552411444014869718.Spec := by
  intro n
  simp only [A358750, Nat.add_sub_cancel]

end A358750

/-! ## A358750.P1915347491847119451

`A121262(A349905(n+1))`
-/

namespace A358750.P1915347491847119451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121262 (A349905 (n + 1)).toNat

end

end A358750.P1915347491847119451

namespace A358750

/-- `A121262(A349905(n+1))` -/
def P1915347491847119451.Spec : Prop :=
  ∀ n, P1915347491847119451.a n = A358750 (n + 1)

end A358750

/-! ## A358750.P13330090148407412579

`A358752(4*(n+1))`
-/

namespace A358750.P13330090148407412579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358752 (4 * (n + 1))

end

end A358750.P13330090148407412579

namespace A358750

/-- `A358752(4*(n+1))` -/
def P13330090148407412579.Spec : Prop :=
  ∀ n, P13330090148407412579.a n = A358750 (n + 1)

end A358750

/-! ## A358750.P10636171236078099413

`Δ[fp[A358760(n+1)]]`
-/

namespace A358750.P10636171236078099413
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358760 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A358750.P10636171236078099413

namespace A358750

/-- `Δ[fp[A358760(n+1)]]` -/
def P10636171236078099413.Spec : Prop :=
  ∀ n, P10636171236078099413.a n = A358750 (n + 1)

end A358750

/-! ## A358750.P4566976130681966710

`1-(A358752(n+1)+A066829(n+1))`
-/

namespace A358750.P4566976130681966710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (A358752 (n + 1) + A066829 (n + 1))

end

end A358750.P4566976130681966710

namespace A358750

/-- `1-(A358752(n+1)+A066829(n+1))` -/
def P4566976130681966710.Spec : Prop :=
  ∀ n, P4566976130681966710.a n = A358750 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4566976130681966710.correct : P4566976130681966710.Spec := by
  intro n
  simp only [A358750, Nat.add_sub_cancel, A358750.P4566976130681966710.a, A358750.P15552411444014869718.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A066829, A066829.P3721516859256189271.a, A353494, A353494.P1731275669607245434.a, A358752, A358752.P5898709040952930086.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A065043, A065043.P15027714353296076488.a, A369669, A369669.P5620005508573429478.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A007421, A007421.P6096517627125049268.a, A068346, A068346.P16736836852944168196.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A349394, A349394.P210516795435731064.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A358750

/-! ## A358750.P15082755140803141695

`A010052(n+1)+A353669(n+1)-A358752(n+1)`
-/

namespace A358750.P15082755140803141695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (n + 1) + (A353669 (n + 1) - A358752 (n + 1))

end

end A358750.P15082755140803141695

namespace A358750

/-- `A010052(n+1)+A353669(n+1)-A358752(n+1)` -/
def P15082755140803141695.Spec : Prop :=
  ∀ n, P15082755140803141695.a n = A358750 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15082755140803141695.correct : P15082755140803141695.Spec := by
  intro n
  simp only [A358750, Nat.add_sub_cancel, A358750.P15082755140803141695.a, A358750.P15552411444014869718.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A010052, A010052.P917763524850441347.f1, A010052.P917763524850441347.a, A353494, A353494.P1731275669607245434.a, A353669, A353669.P11051102965587005951.a, A358752, A358752.P5898709040952930086.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A065043, A065043.P15027714353296076488.a, A369669, A369669.P5620005508573429478.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A007421, A007421.P6096517627125049268.a, A068346, A068346.P16736836852944168196.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A349394, A349394.P210516795435731064.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A358750

/-! ## A358750.P17931953700613869775

`A065043(n+1)-A353495(A003961(n+1))`
-/

namespace A358750.P17931953700613869775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065043 (n + 1) - A353495 (A003961 (n + 1)).toNat

end

end A358750.P17931953700613869775

namespace A358750

/-- `A065043(n+1)-A353495(A003961(n+1))` -/
def P17931953700613869775.Spec : Prop :=
  ∀ n, P17931953700613869775.a n = A358750 (n + 1)

end A358750

/-! ## A358750.P6967614230438025025

`A065043(n+1)*A353494(A349905(n+1))`
-/

namespace A358750.P6967614230438025025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065043 (n + 1) * A353494 (A349905 (n + 1)).toNat

end

end A358750.P6967614230438025025

namespace A358750

/-- `A065043(n+1)*A353494(A349905(n+1))` -/
def P6967614230438025025.Spec : Prop :=
  ∀ n, P6967614230438025025.a n = A358750 (n + 1)

end A358750

/-!
# A358751: a(n) = 1 if bigomega(n) == 1 (mod 4), otherwise 0.

The programs for A358751, the canonical program `A358751.P1149310267110724188` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358751 has offset 1).

The definition of A358751 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A358771, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A358751.P17066933016460754126

`A066829(n+1)-A358753(n+1)`
-/

namespace A358751.P17066933016460754126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066829 (n + 1) - A358753 (n + 1)

end

end A358751.P17066933016460754126

namespace A358751

/-- `A066829(n+1)-A358753(n+1)` -/
def P17066933016460754126.Spec : Prop :=
  ∀ n, P17066933016460754126.a n = A358751 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17066933016460754126.correct : P17066933016460754126.Spec := by
  intro n
  simp only [A358751, Nat.add_sub_cancel, A358751.P17066933016460754126.a, A358751.P1149310267110724188.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A066829, A066829.P3721516859256189271.a, A358753, A358753.P12282633013976382741.a, A358771, A358771.P5761548446586358589.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A065043, A065043.P15027714353296076488.a, A129283, A129283.P3962818557550655141.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A007421, A007421.P6096517627125049268.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A349394, A349394.P210516795435731064.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A358751

/-! ## A358751.P1149310267110724188

`A358771(A003961(n+1))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A358751

/-- `A358771(A003961(n+1))` -/
def P1149310267110724188.Spec : Prop :=
  ∀ n, P1149310267110724188.a n = A358751 (n + 1)

theorem P1149310267110724188.correct : P1149310267110724188.Spec := by
  intro n
  simp only [A358751, Nat.add_sub_cancel]

end A358751

/-! ## A358751.P9706390930422107506

`col((1+∑{e}[1+n, #])%4)`
-/

namespace A358751.P9706390930422107506
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol ((1 + ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) % 4)

end

end A358751.P9706390930422107506

namespace A358751

/-- `col((1+∑{e}[1+n, #])%4)` -/
def P9706390930422107506.Spec : Prop :=
  ∀ n, (P9706390930422107506.a n : ℤ) = A358751 (n + 1)

end A358751

/-! ## A358751.P6067497378027506870

`col(and(3, 1+∑{e}[1+n, #]))`
-/

namespace A358751.P6067497378027506870
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (Nat.land 3 (1 + ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p))

end

end A358751.P6067497378027506870

namespace A358751

/-- `col(and(3, 1+∑{e}[1+n, #]))` -/
def P6067497378027506870.Spec : Prop :=
  ∀ n, (P6067497378027506870.a n : ℤ) = A358751 (n + 1)

end A358751

/-! ## A358751.P2517107152265429013

`A358753(4*(n+1))`
-/

namespace A358751.P2517107152265429013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358753 (4 * (n + 1))

end

end A358751.P2517107152265429013

namespace A358751

/-- `A358753(4*(n+1))` -/
def P2517107152265429013.Spec : Prop :=
  ∀ n, P2517107152265429013.a n = A358751 (n + 1)

end A358751

/-! ## A358751.P10497113866205417404

`Δ[fp[A358761(n+1)]]`
-/

namespace A358751.P10497113866205417404
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358761 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A358751.P10497113866205417404

namespace A358751

/-- `Δ[fp[A358761(n+1)]]` -/
def P10497113866205417404.Spec : Prop :=
  ∀ n, P10497113866205417404.a n = A358751 (n + 1)

end A358751

/-! ## A358751.P14720829689673569325

`col(A016008(n+1)%4)`
-/

namespace A358751.P14720829689673569325
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (Int.tmod (A016008 (n + 1)) 4).toNat

end

end A358751.P14720829689673569325

namespace A358751

/-- `col(A016008(n+1)%4)` -/
def P14720829689673569325.Spec : Prop :=
  ∀ n, (P14720829689673569325.a n : ℤ) = A358751 (n + 1)

end A358751

/-! ## A358751.P4917626941517492904

`A000292(∑{e}[n+1, #])%2`
-/

namespace A358751.P4917626941517492904
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000292 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) 2

end

end A358751.P4917626941517492904

namespace A358751

/-- `A000292(∑{e}[n+1, #])%2` -/
def P4917626941517492904.Spec : Prop :=
  ∀ n, P4917626941517492904.a n = A358751 (n + 1)

end A358751

/-! ## A358751.P10295724920718818968

`val(A033887(∑{e}[n+1, #]), 3)`
-/

namespace A358751.P10295724920718818968
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A033887 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)).toNat 3

end

end A358751.P10295724920718818968

namespace A358751

/-- `val(A033887(∑{e}[n+1, #]), 3)` -/
def P10295724920718818968.Spec : Prop :=
  ∀ n, (P10295724920718818968.a n : ℤ) = A358751 (n + 1)

end A358751

/-! ## A358751.P170870373769829304

`and(1, A266677(∑{e}[n+1, #]))`
-/

namespace A358751.P170870373769829304
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A266677 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p))

end

end A358751.P170870373769829304

namespace A358751

/-- `and(1, A266677(∑{e}[n+1, #]))` -/
def P170870373769829304.Spec : Prop :=
  ∀ n, P170870373769829304.a n = A358751 (n + 1)

end A358751

/-! ## A358751.P9297674127882931591

`val((A001222(n+1)+1)%4+1, 3)`
-/

namespace A358751.P9297674127882931591
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (Int.tmod (A001222 (n + 1) + 1) 4 + 1).toNat 3

end

end A358751.P9297674127882931591

namespace A358751

/-- `val((A001222(n+1)+1)%4+1, 3)` -/
def P9297674127882931591.Spec : Prop :=
  ∀ n, (P9297674127882931591.a n : ℤ) = A358751 (n + 1)

end A358751

/-! ## A358751.P4825288573502470077

`A000292(Δ[A022559(n)])%2`
-/

namespace A358751.P4825288573502470077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000292 (f1 (n + 1) - f1 n).toNat) 2

end

end A358751.P4825288573502470077

namespace A358751

/-- `A000292(Δ[A022559(n)])%2` -/
def P4825288573502470077.Spec : Prop :=
  ∀ n, P4825288573502470077.a n = A358751 (n + 1)

end A358751

/-! ## A358751.P15564372804851068920

`A024166(Δ[A022559(n)])%2`
-/

namespace A358751.P15564372804851068920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A024166 (f1 (n + 1) - f1 n).toNat) 2

end

end A358751.P15564372804851068920

namespace A358751

/-- `A024166(Δ[A022559(n)])%2` -/
def P15564372804851068920.Spec : Prop :=
  ∀ n, P15564372804851068920.a n = A358751 (n + 1)

end A358751

/-! ## A358751.P5431922886380687758

`A348264(A001222(n+1)+1)`
-/

namespace A358751.P5431922886380687758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348264 (A001222 (n + 1) + 1).toNat

end

end A358751.P5431922886380687758

namespace A358751

/-- `A348264(A001222(n+1)+1)` -/
def P5431922886380687758.Spec : Prop :=
  ∀ n, P5431922886380687758.a n = A358751 (n + 1)

end A358751

/-! ## A358751.P259335784896119585

`A379966(A001222(n+1)+1)`
-/

namespace A358751.P259335784896119585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379966 (A001222 (n + 1) + 1).toNat

end

end A358751.P259335784896119585

namespace A358751

/-- `A379966(A001222(n+1)+1)` -/
def P259335784896119585.Spec : Prop :=
  ∀ n, P259335784896119585.a n = A358751 (n + 1)

end A358751

/-! ## A358751.P2720467278121588142

`A285495(A001222(n+1)+2)`
-/

namespace A358751.P2720467278121588142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285495 (A001222 (n + 1) + 2).toNat

end

end A358751.P2720467278121588142

namespace A358751

/-- `A285495(A001222(n+1)+2)` -/
def P2720467278121588142.Spec : Prop :=
  ∀ n, P2720467278121588142.a n = A358751 (n + 1)

end A358751

/-! ## A358751.P4754159099777997056

`1-A266344(A061142(n+1))`
-/

namespace A358751.P4754159099777997056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A266344 (A061142 (n + 1)).toNat

end

end A358751.P4754159099777997056

namespace A358751

/-- `1-A266344(A061142(n+1))` -/
def P4754159099777997056.Spec : Prop :=
  ∀ n, P4754159099777997056.a n = A358751 (n + 1)

end A358751

/-! ## A358751.P11826260195268086108

`A011765(A001222(n+1)+3)`
-/

namespace A358751.P11826260195268086108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011765 (A001222 (n + 1) + 3).toNat

end

end A358751.P11826260195268086108

namespace A358751

/-- `A011765(A001222(n+1)+3)` -/
def P11826260195268086108.Spec : Prop :=
  ∀ n, P11826260195268086108.a n = A358751 (n + 1)

end A358751

/-! ## A358751.P8346573001220536544

`A121262(A001222(n+1)+3)`
-/

namespace A358751.P8346573001220536544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121262 (A001222 (n + 1) + 3).toNat

end

end A358751.P8346573001220536544

namespace A358751

/-- `A121262(A001222(n+1)+3)` -/
def P8346573001220536544.Spec : Prop :=
  ∀ n, P8346573001220536544.a n = A358751 (n + 1)

end A358751

/-! ## A358751.P7023863181965982719

`A129251(A001222(n+1)+3)`
-/

namespace A358751.P7023863181965982719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129251 (A001222 (n + 1) + 3).toNat

end

end A358751.P7023863181965982719

namespace A358751

/-- `A129251(A001222(n+1)+3)` -/
def P7023863181965982719.Spec : Prop :=
  ∀ n, P7023863181965982719.a n = A358751 (n + 1)

end A358751

/-!
# A358752: a(n) = 1 if A349905(n) == 2 (mod 4), otherwise 0. Here A349905(n) is the arithmetic derivative applied to the prime shifted n.

The programs for A358752, the canonical program `A358752.P5898709040952930086` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358752 has offset 1).

The definition of A358752 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A358750, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A358752.P5898709040952930086

`A065043(n+1)-A358750(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A358752

/-- `A065043(n+1)-A358750(n+1)` -/
def P5898709040952930086.Spec : Prop :=
  ∀ n, P5898709040952930086.a n = A358752 (n + 1)

theorem P5898709040952930086.correct : P5898709040952930086.Spec := by
  intro n
  simp only [A358752, Nat.add_sub_cancel]

end A358752

/-! ## A358752.P9993035913971055106

`A353495(A003961(n+1))`
-/

namespace A358752.P9993035913971055106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353495 (A003961 (n + 1)).toNat

end

end A358752.P9993035913971055106

namespace A358752

/-- `A353495(A003961(n+1))` -/
def P9993035913971055106.Spec : Prop :=
  ∀ n, P9993035913971055106.a n = A358752 (n + 1)

end A358752

/-! ## A358752.P13424298731569349026

`1-A152822(A349905(n+1))`
-/

namespace A358752.P13424298731569349026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A152822 (A349905 (n + 1)).toNat

end

end A358752.P13424298731569349026

namespace A358752

/-- `1-A152822(A349905(n+1))` -/
def P13424298731569349026.Spec : Prop :=
  ∀ n, P13424298731569349026.a n = A358752 (n + 1)

end A358752

/-! ## A358752.P15841349885456941331

`A358750(4*(n+1))`
-/

namespace A358752.P15841349885456941331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358750 (4 * (n + 1))

end

end A358752.P15841349885456941331

namespace A358752

/-- `A358750(4*(n+1))` -/
def P15841349885456941331.Spec : Prop :=
  ∀ n, P15841349885456941331.a n = A358752 (n + 1)

end A358752

/-! ## A358752.P3790468743082839374

`Δ[fp[A358762(n+1)]]`
-/

namespace A358752.P3790468743082839374
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358762 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A358752.P3790468743082839374

namespace A358752

/-- `Δ[fp[A358762(n+1)]]` -/
def P3790468743082839374.Spec : Prop :=
  ∀ n, P3790468743082839374.a n = A358752 (n + 1)

end A358752

/-! ## A358752.P3684312945282715647

`col(A349905(n+1)%4)`
-/

namespace A358752.P3684312945282715647
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (Int.tmod (A349905 (n + 1)) 4).toNat

end

end A358752.P3684312945282715647

namespace A358752

/-- `col(A349905(n+1)%4)` -/
def P3684312945282715647.Spec : Prop :=
  ∀ n, (P3684312945282715647.a n : ℤ) = A358752 (n + 1)

end A358752

/-! ## A358752.P13961986066000277592

`A121262(A353571(n+1)+2)`
-/

namespace A358752.P13961986066000277592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121262 (A353571 (n + 1) + 2).toNat

end

end A358752.P13961986066000277592

namespace A358752

/-- `A121262(A353571(n+1)+2)` -/
def P13961986066000277592.Spec : Prop :=
  ∀ n, P13961986066000277592.a n = A358752 (n + 1)

end A358752

/-! ## A358752.P10235318577792252315

`A065043(n+1)-A353494(A003961(n+1))`
-/

namespace A358752.P10235318577792252315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065043 (n + 1) - A353494 (A003961 (n + 1)).toNat

end

end A358752.P10235318577792252315

namespace A358752

/-- `A065043(n+1)-A353494(A003961(n+1))` -/
def P10235318577792252315.Spec : Prop :=
  ∀ n, P10235318577792252315.a n = A358752 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P10235318577792252315.correct : P10235318577792252315.Spec := by
  sequence_tactic Tactics.offset_window_closers [A358752] [A358752.P10235318577792252315.a, A358752.P5898709040952930086.a] []

end A358752

/-! ## A358752.P10017210045319286978

`1-A353494(A065043(n+1)*A349905(n+1))`
-/

namespace A358752.P10017210045319286978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A353494 (A065043 (n + 1) * A349905 (n + 1)).toNat

end

end A358752.P10017210045319286978

namespace A358752

/-- `1-A353494(A065043(n+1)*A349905(n+1))` -/
def P10017210045319286978.Spec : Prop :=
  ∀ n, P10017210045319286978.a n = A358752 (n + 1)

end A358752

/-! ## A358752.P13940740582233004060

`A065043(n+1)*A353494(A349905(n+1)+2)`
-/

namespace A358752.P13940740582233004060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065043 (n + 1) * A353494 (A349905 (n + 1) + 2).toNat

end

end A358752.P13940740582233004060

namespace A358752

/-- `A065043(n+1)*A353494(A349905(n+1)+2)` -/
def P13940740582233004060.Spec : Prop :=
  ∀ n, P13940740582233004060.a n = A358752 (n + 1)

end A358752

/-! ## A358752.P8138302487232712233

`A358750((n+1)²)-A358750(n+1)`
-/

namespace A358752.P8138302487232712233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358750 ((n + 1) ^ 2) - A358750 (n + 1)

end

end A358752.P8138302487232712233

namespace A358752

/-- `A358750((n+1)²)-A358750(n+1)` -/
def P8138302487232712233.Spec : Prop :=
  ∀ n, P8138302487232712233.a n = A358752 (n + 1)

end A358752

/-! ## A358752.P8104596930607634571

`A121262(A349905(n+1)+2)`
-/

namespace A358752.P8104596930607634571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121262 (A349905 (n + 1) + 2).toNat

end

end A358752.P8104596930607634571

namespace A358752

/-- `A121262(A349905(n+1)+2)` -/
def P8104596930607634571.Spec : Prop :=
  ∀ n, P8104596930607634571.a n = A358752 (n + 1)

end A358752

/-!
# A358753: a(n) = 1 if bigomega(n) == 3 (mod 4), otherwise 0.

The programs for A358753, the canonical program `A358753.P12282633013976382741` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358753 has offset 1).

The definition of A358753 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A358751, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A358753.P12282633013976382741

`A066829(n+1)-A358751(n+1)`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A358753

/-- `A066829(n+1)-A358751(n+1)` -/
def P12282633013976382741.Spec : Prop :=
  ∀ n, P12282633013976382741.a n = A358753 (n + 1)

theorem P12282633013976382741.correct : P12282633013976382741.Spec := by
  intro n
  simp only [A358753, Nat.add_sub_cancel]

end A358753

/-! ## A358753.P7059666749359229547

`A358773(A003961(n+1))`
-/

namespace A358753.P7059666749359229547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358773 (A003961 (n + 1)).toNat

end

end A358753.P7059666749359229547

namespace A358753

/-- `A358773(A003961(n+1))` -/
def P7059666749359229547.Spec : Prop :=
  ∀ n, P7059666749359229547.a n = A358753 (n + 1)

end A358753

/-! ## A358753.P15558964552910550046

`val(1+∑{e}[1+n, #], 4)`
-/

namespace A358753.P15558964552910550046
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (1 + ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) 4

end

end A358753.P15558964552910550046

namespace A358753

/-- `val(1+∑{e}[1+n, #], 4)` -/
def P15558964552910550046.Spec : Prop :=
  ∀ n, (P15558964552910550046.a n : ℤ) = A358753 (n + 1)

end A358753

/-! ## A358753.P10909662549316913458

`C(∑{e}[n+1, #], 3)%2`
-/

namespace A358753.P10909662549316913458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) 3 % 2

end

end A358753.P10909662549316913458

namespace A358753

/-- `C(∑{e}[n+1, #], 3)%2` -/
def P10909662549316913458.Spec : Prop :=
  ∀ n, (P10909662549316913458.a n : ℤ) = A358753 (n + 1)

end A358753

/-! ## A358753.P10375077192429265773

`and(1, C(∑{e}[1+n, #], 3))`
-/

namespace A358753.P10375077192429265773
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (Nat.choose (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) 3)

end

end A358753.P10375077192429265773

namespace A358753

/-- `and(1, C(∑{e}[1+n, #], 3))` -/
def P10375077192429265773.Spec : Prop :=
  ∀ n, (P10375077192429265773.a n : ℤ) = A358753 (n + 1)

end A358753

/-! ## A358753.P5293897790474784876

`floor(∑{e}[n+1, #]%4/3)`
-/

namespace A358753.P5293897790474784876
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) % 4 : ℕ) : ℚ) / 3⌋

end

end A358753.P5293897790474784876

namespace A358753

/-- `floor(∑{e}[n+1, #]%4/3)` -/
def P5293897790474784876.Spec : Prop :=
  ∀ n, P5293897790474784876.a n = A358753 (n + 1)

end A358753

/-! ## A358753.P11139166360834290179

`A358751(4*(n+1))`
-/

namespace A358753.P11139166360834290179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358751 (4 * (n + 1))

end

end A358753.P11139166360834290179

namespace A358753

/-- `A358751(4*(n+1))` -/
def P11139166360834290179.Spec : Prop :=
  ∀ n, P11139166360834290179.a n = A358753 (n + 1)

end A358753

/-! ## A358753.P15140110330437018521

`val(A073093(n+1), 4)`
-/

namespace A358753.P15140110330437018521
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A073093 (n + 1)).toNat 4

end

end A358753.P15140110330437018521

namespace A358753

/-- `val(A073093(n+1), 4)` -/
def P15140110330437018521.Spec : Prop :=
  ∀ n, (P15140110330437018521.a n : ℤ) = A358753 (n + 1)

end A358753

/-! ## A358753.P14335493979156769114

`Δ[fp[A358763(n+1)]]`
-/

namespace A358753.P14335493979156769114
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358763 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A358753.P14335493979156769114

namespace A358753

/-- `Δ[fp[A358763(n+1)]]` -/
def P14335493979156769114.Spec : Prop :=
  ∀ n, P14335493979156769114.a n = A358753 (n + 1)

end A358753

/-! ## A358753.P510591302468523726

`val(A001222(n+1)+1, 4)`
-/

namespace A358753.P510591302468523726
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A001222 (n + 1) + 1).toNat 4

end

end A358753.P510591302468523726

namespace A358753

/-- `val(A001222(n+1)+1, 4)` -/
def P510591302468523726.Spec : Prop :=
  ∀ n, (P510591302468523726.a n : ℤ) = A358753 (n + 1)

end A358753

/-! ## A358753.P15573385778540189901

`A011692(A061142(n+1))`
-/

namespace A358753.P15573385778540189901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011692 (A061142 (n + 1)).toNat

end

end A358753.P15573385778540189901

namespace A358753

/-- `A011692(A061142(n+1))` -/
def P15573385778540189901.Spec : Prop :=
  ∀ n, P15573385778540189901.a n = A358753 (n + 1)

end A358753

/-! ## A358753.P410290499743968385

`A121262(A001222(n+1)+1)`
-/

namespace A358753.P410290499743968385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121262 (A001222 (n + 1) + 1).toNat

end

end A358753.P410290499743968385

namespace A358753

/-- `A121262(A001222(n+1)+1)` -/
def P410290499743968385.Spec : Prop :=
  ∀ n, P410290499743968385.a n = A358753 (n + 1)

end A358753

/-! ## A358753.P11555511473102673405

`A129251(A001222(n+1)+1)`
-/

namespace A358753.P11555511473102673405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129251 (A001222 (n + 1) + 1).toNat

end

end A358753.P11555511473102673405

namespace A358753

/-- `A129251(A001222(n+1)+1)` -/
def P11555511473102673405.Spec : Prop :=
  ∀ n, P11555511473102673405.a n = A358753 (n + 1)

end A358753

/-! ## A358753.P4427335302321002434

`A331169(A001222(n+1)+1)`
-/

namespace A358753.P4427335302321002434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331169 (A001222 (n + 1) + 1).toNat

end

end A358753.P4427335302321002434

namespace A358753

/-- `A331169(A001222(n+1)+1)` -/
def P4427335302321002434.Spec : Prop :=
  ∀ n, P4427335302321002434.a n = A358753 (n + 1)

end A358753

/-! ## A358753.P3027819942702761183

`A018252(A001222(n+1)+2)%2`
-/

namespace A358753.P3027819942702761183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A018252 (A001222 (n + 1) + 2).toNat) 2

end

end A358753.P3027819942702761183

namespace A358753

/-- `A018252(A001222(n+1)+2)%2` -/
def P3027819942702761183.Spec : Prop :=
  ∀ n, P3027819942702761183.a n = A358753 (n + 1)

end A358753

/-! ## A358753.P6892968537718501126

`A011765(A016003(n+1))`
-/

namespace A358753.P6892968537718501126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011765 (A016003 (n + 1)).toNat

end

end A358753.P6892968537718501126

namespace A358753

/-- `A011765(A016003(n+1))` -/
def P6892968537718501126.Spec : Prop :=
  ∀ n, P6892968537718501126.a n = A358753 (n + 1)

end A358753

/-! ## A358753.P6506509014453296673

`A115516(A001222((n+1)²))`
-/

namespace A358753.P6506509014453296673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115516 (A001222 ((n + 1) ^ 2)).toNat

end

end A358753.P6506509014453296673

namespace A358753

/-- `A115516(A001222((n+1)²))` -/
def P6506509014453296673.Spec : Prop :=
  ∀ n, P6506509014453296673.a n = A358753 (n + 1)

end A358753

/-! ## A358753.P16615391905084681899

`A215020(A130675(n+1))`
-/

namespace A358753.P16615391905084681899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215020 (A130675 (n + 1)).toNat

end

end A358753.P16615391905084681899

namespace A358753

/-- `A215020(A130675(n+1))` -/
def P16615391905084681899.Spec : Prop :=
  ∀ n, P16615391905084681899.a n = A358753 (n + 1)

end A358753

/-!
# A358754: a(n) = 1 if A053669(n) [the smallest prime not dividing n] is of the form 6m+1, otherwise a(n) = 0.

The programs for A358754, the canonical program `A358754.P8734135004152904107` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358754 has offset 1).

The definition of A358754 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A358754.P8734135004152904107

`val(A071222(n), 3)`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A358754

/-- `val(A071222(n), 3)` -/
def P8734135004152904107.Spec : Prop :=
  ∀ n, (P8734135004152904107.a n : ℤ) = A358754 (n + 1)

theorem P8734135004152904107.correct : P8734135004152904107.Spec := by
  intro n
  simp only [A358754, Nat.add_sub_cancel]

end A358754

/-! ## A358754.P14059788036393156717

`char[A358756(n+1)-1]`
-/

namespace A358754.P14059788036393156717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358756 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A358754.P14059788036393156717

namespace A358754

/-- `char[A358756(n+1)-1]` -/
def P14059788036393156717.Spec : Prop :=
  ∀ n, (P14059788036393156717.a n : ℤ) = A358754 (n + 1)

end A358754

/-! ## A358754.P2309362185331612309

`(A053669(n+1)%3)%2`
-/

namespace A358754.P2309362185331612309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (A053669 (n + 1)) 3) 2

end

end A358754.P2309362185331612309

namespace A358754

/-- `(A053669(n+1)%3)%2` -/
def P2309362185331612309.Spec : Prop :=
  ∀ n, P2309362185331612309.a n = A358754 (n + 1)

end A358754

/-! ## A358754.P14088803859362553629

`A393531(7-Δ[A373605(n)])`
-/

namespace A358754.P14088803859362553629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373605 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393531 (7 - (f1 (n + 1) - f1 n)).toNat

end

end A358754.P14088803859362553629

namespace A358754

/-- `A393531(7-Δ[A373605(n)])` -/
def P14088803859362553629.Spec : Prop :=
  ∀ n, P14088803859362553629.a n = A358754 (n + 1)

end A358754

/-! ## A358754.P5027811902816669645

`A007949(A053669(n+1)+A007494(n))`
-/

namespace A358754.P5027811902816669645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007949 (A053669 (n + 1) + A007494 n).toNat

end

end A358754.P5027811902816669645

namespace A358754

/-- `A007949(A053669(n+1)+A007494(n))` -/
def P5027811902816669645.Spec : Prop :=
  ∀ n, P5027811902816669645.a n = A358754 (n + 1)

end A358754

/-! ## A358754.P6348216901827896230

`A366463(row(A053589(n+1)))`
-/

namespace A358754.P6348216901827896230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366463 (SequenceMachineLib.triRow (A053589 (n + 1)).toNat)

end

end A358754.P6348216901827896230

namespace A358754

/-- `A366463(row(A053589(n+1)))` -/
def P6348216901827896230.Spec : Prop :=
  ∀ n, P6348216901827896230.a n = A358754 (n + 1)

end A358754

/-! ## A358754.P13456396552707237887

`A156259(row(Δ[A049345(n)]))`
-/

namespace A358754.P13456396552707237887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049345 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156259 (SequenceMachineLib.triRow (f1 (n + 1) - f1 n).toNat)

end

end A358754.P13456396552707237887

namespace A358754

/-- `A156259(row(Δ[A049345(n)]))` -/
def P13456396552707237887.Spec : Prop :=
  ∀ n, P13456396552707237887.a n = A358754 (n + 1)

end A358754

/-! ## A358754.P9471669857538480389

`A014081(val(A049345(n+1), 10))`
-/

namespace A358754.P9471669857538480389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014081 (SequenceMachineLib.valuation (A049345 (n + 1)).toNat 10)

end

end A358754.P9471669857538480389

namespace A358754

/-- `A014081(val(A049345(n+1), 10))` -/
def P9471669857538480389.Spec : Prop :=
  ∀ n, P9471669857538480389.a n = A358754 (n + 1)

end A358754

/-! ## A358754.P4879449247199593180

`A025456(val(A049345(1+n), 10))`
-/

namespace A358754.P4879449247199593180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025456 (SequenceMachineLib.valuation (A049345 (1 + n)).toNat 10)

end

end A358754.P4879449247199593180

namespace A358754

/-- `A025456(val(A049345(1+n), 10))` -/
def P4879449247199593180.Spec : Prop :=
  ∀ n, P4879449247199593180.a n = A358754 (n + 1)

end A358754

/-! ## A358754.P17754252380967354125

`and(1, A330607(A329900(n+1)))`
-/

namespace A358754.P17754252380967354125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A330607 (A329900 (n + 1)).toNat)

end

end A358754.P17754252380967354125

namespace A358754

/-- `and(1, A330607(A329900(n+1)))` -/
def P17754252380967354125.Spec : Prop :=
  ∀ n, P17754252380967354125.a n = A358754 (n + 1)

end A358754

/-! ## A358754.P17579412506678441748

`val(A017281(A232503(3*(n+1))), A053669(n+1))`
-/

namespace A358754.P17579412506678441748
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A017281 (A232503 (3 * (n + 1))).toNat).toNat (A053669 (n + 1)).toNat

end

end A358754.P17579412506678441748

namespace A358754

/-- `val(A017281(A232503(3*(n+1))), A053669(n+1))` -/
def P17579412506678441748.Spec : Prop :=
  ∀ n, (P17579412506678441748.a n : ℤ) = A358754 (n + 1)

end A358754

/-! ## A358754.P4122659620101889900

`A108964(Δ[A276154(n)]²)`
-/

namespace A358754.P4122659620101889900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276154 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108964 ((f1 (n + 1) - f1 n) ^ 2).toNat

end

end A358754.P4122659620101889900

namespace A358754

/-- `A108964(Δ[A276154(n)]²)` -/
def P4122659620101889900.Spec : Prop :=
  ∀ n, P4122659620101889900.a n = A358754 (n + 1)

end A358754

/-! ## A358754.P10432795211757608581

`val(A041907(n), 9)`
-/

namespace A358754.P10432795211757608581
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A041907 n).toNat 9

end

end A358754.P10432795211757608581

namespace A358754

/-- `val(A041907(n), 9)` -/
def P10432795211757608581.Spec : Prop :=
  ∀ n, (P10432795211757608581.a n : ℤ) = A358754 (n + 1)

end A358754

/-! ## A358754.P17682311715388132503

`val(A042465(n), 9)`
-/

namespace A358754.P17682311715388132503
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A042465 n).toNat 9

end

end A358754.P17682311715388132503

namespace A358754

/-- `val(A042465(n), 9)` -/
def P17682311715388132503.Spec : Prop :=
  ∀ n, (P17682311715388132503.a n : ℤ) = A358754 (n + 1)

end A358754

/-! ## A358754.P449246504736358834

`C(A002262(A286142(n+1)), 4)`
-/

namespace A358754.P449246504736358834
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A002262 (A286142 (n + 1)).toNat).toNat 4

end

end A358754.P449246504736358834

namespace A358754

/-- `C(A002262(A286142(n+1)), 4)` -/
def P449246504736358834.Spec : Prop :=
  ∀ n, (P449246504736358834.a n : ℤ) = A358754 (n + 1)

end A358754

/-!
# A358755: a(n) = 1 if A053669(n) [the smallest prime not dividing n] is of the form 6m-1, otherwise a(n) = 0.

The programs for A358755, the canonical program `A358755.P6116751823785190623` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358755 has offset 1).

The definition of A358755 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A358755.P12611823998039737646

`char[A358757(1+n)-1]`
-/

namespace A358755.P12611823998039737646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358757 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A358755.P12611823998039737646

namespace A358755

/-- `char[A358757(1+n)-1]` -/
def P12611823998039737646.Spec : Prop :=
  ∀ n, (P12611823998039737646.a n : ℤ) = A358755 (n + 1)

end A358755

/-! ## A358755.P7083100884826010700

`and(n², A257993(n+1))`
-/

namespace A358755.P7083100884826010700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n ^ 2 : ℤ) (A257993 (n + 1))

end

end A358755.P7083100884826010700

namespace A358755

/-- `and(n², A257993(n+1))` -/
def P7083100884826010700.Spec : Prop :=
  ∀ n, P7083100884826010700.a n = A358755 (n + 1)

end A358755

/-! ## A358755.P2185430557452253254

`and(1, col(A276084(n+1)))`
-/

namespace A358755.P2185430557452253254
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (SequenceMachineLib.triCol (A276084 (n + 1)).toNat)

end

end A358755.P2185430557452253254

namespace A358755

/-- `and(1, col(A276084(n+1)))` -/
def P2185430557452253254.Spec : Prop :=
  ∀ n, (P2185430557452253254.a n : ℤ) = A358755 (n + 1)

end A358755

/-! ## A358755.P4188903783079091005

`val(A053669(n+1)+1, 6)`
-/

namespace A358755.P4188903783079091005
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A053669 (n + 1) + 1).toNat 6

end

end A358755.P4188903783079091005

namespace A358755

/-- `val(A053669(n+1)+1, 6)` -/
def P4188903783079091005.Spec : Prop :=
  ∀ n, (P4188903783079091005.a n : ℤ) = A358755 (n + 1)

end A358755

/-! ## A358755.P7663477069817650837

`and(n, 1-A353525(n+1))`
-/

namespace A358755.P7663477069817650837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (1 - A353525 (n + 1))

end

end A358755.P7663477069817650837

namespace A358755

/-- `and(n, 1-A353525(n+1))` -/
def P7663477069817650837.Spec : Prop :=
  ∀ n, P7663477069817650837.a n = A358755 (n + 1)

end A358755

/-! ## A358755.P4718544244533047969

`a(A214720(n+1))` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=0, a(5)=1`
-/

namespace A358755.P4718544244533047969
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 0, 0, 0, 1] fun n a =>
  a (A214720 (n + 1)).toNat

end

end A358755.P4718544244533047969

namespace A358755

/-- `a(A214720(n+1))` -/
def P4718544244533047969.Spec : Prop :=
  ∀ n, (P4718544244533047969.a n : ℤ) = A358755 (n + 1)

end A358755

/-! ## A358755.P6116751823785190623

`(row(row(A053589(n+1))+1)+1)%2`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A358755

/-- `(row(row(A053589(n+1))+1)+1)%2` -/
def P6116751823785190623.Spec : Prop :=
  ∀ n, (P6116751823785190623.a n : ℤ) = A358755 (n + 1)

theorem P6116751823785190623.correct : P6116751823785190623.Spec := by
  intro n
  simp only [A358755, Nat.add_sub_cancel]

end A358755

/-! ## A358755.P18214149305283316711

`A393531(Δ[A373605(n)]+9)`
-/

namespace A358755.P18214149305283316711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373605 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393531 (f1 (n + 1) - f1 n + 9).toNat

end

end A358755.P18214149305283316711

namespace A358755

/-- `A393531(Δ[A373605(n)]+9)` -/
def P18214149305283316711.Spec : Prop :=
  ∀ n, P18214149305283316711.a n = A358755 (n + 1)

end A358755

/-! ## A358755.P13715269399696238422

`A120325(A257993(n+1)+n)`
-/

namespace A358755.P13715269399696238422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120325 (A257993 (n + 1) + (n : ℤ)).toNat

end

end A358755.P13715269399696238422

namespace A358755

/-- `A120325(A257993(n+1)+n)` -/
def P13715269399696238422.Spec : Prop :=
  ∀ n, P13715269399696238422.a n = A358755 (n + 1)

end A358755

/-! ## A358755.P13801361853707127701

`A230403(A257993(n+1)+n)`
-/

namespace A358755.P13801361853707127701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230403 (A257993 (n + 1) + (n : ℤ)).toNat

end

end A358755.P13801361853707127701

namespace A358755

/-- `A230403(A257993(n+1)+n)` -/
def P13801361853707127701.Spec : Prop :=
  ∀ n, P13801361853707127701.a n = A358755 (n + 1)

end A358755

/-! ## A358755.P5706201067667411167

`A341514(A257993(n+1)+n)`
-/

namespace A358755.P5706201067667411167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341514 (A257993 (n + 1) + (n : ℤ)).toNat

end

end A358755.P5706201067667411167

namespace A358755

/-- `A341514(A257993(n+1)+n)` -/
def P5706201067667411167.Spec : Prop :=
  ∀ n, P5706201067667411167.a n = A358755 (n + 1)

end A358755

/-! ## A358755.P6447896125255953346

`A353525(A257993(n+1)+n)`
-/

namespace A358755.P6447896125255953346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353525 (A257993 (n + 1) + (n : ℤ)).toNat

end

end A358755.P6447896125255953346

namespace A358755

/-- `A353525(A257993(n+1)+n)` -/
def P6447896125255953346.Spec : Prop :=
  ∀ n, P6447896125255953346.a n = A358755 (n + 1)

end A358755

/-! ## A358755.P1232965318820714518

`A353529(A257993(n+1)+n)`
-/

namespace A358755.P1232965318820714518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353529 (A257993 (n + 1) + (n : ℤ)).toNat

end

end A358755.P1232965318820714518

namespace A358755

/-- `A353529(A257993(n+1)+n)` -/
def P1232965318820714518.Spec : Prop :=
  ∀ n, P1232965318820714518.a n = A358755 (n + 1)

end A358755

/-! ## A358755.P17888719589721639691

`A000035(n-A276084(n+1))`
-/

namespace A358755.P17888719589721639691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 ((n : ℤ) - A276084 (n + 1)).toNat

end

end A358755.P17888719589721639691

namespace A358755

/-- `A000035(n-A276084(n+1))` -/
def P17888719589721639691.Spec : Prop :=
  ∀ n, P17888719589721639691.a n = A358755 (n + 1)

end A358755

/-! ## A358755.P13055607478830988844

`A000035(n)-A353525(n+1)`
-/

namespace A358755.P13055607478830988844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n - A353525 (n + 1)

end

end A358755.P13055607478830988844

namespace A358755

/-- `A000035(n)-A353525(n+1)` -/
def P13055607478830988844.Spec : Prop :=
  ∀ n, P13055607478830988844.a n = A358755 (n + 1)

end A358755

/-! ## A358755.P10335221266391574174

`and(1, A276084(n+1)+A008454(n))`
-/

namespace A358755.P10335221266391574174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A276084 (n + 1) + A008454 n)

end

end A358755.P10335221266391574174

namespace A358755

/-- `and(1, A276084(n+1)+A008454(n))` -/
def P10335221266391574174.Spec : Prop :=
  ∀ n, P10335221266391574174.a n = A358755 (n + 1)

end A358755

/-! ## A358755.P2996308471019688882

`and(1, A276084(n+1)+A016772(n))`
-/

namespace A358755.P2996308471019688882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A276084 (n + 1) + A016772 n)

end

end A358755.P2996308471019688882

namespace A358755

/-- `and(1, A276084(n+1)+A016772(n))` -/
def P2996308471019688882.Spec : Prop :=
  ∀ n, P2996308471019688882.a n = A358755 (n + 1)

end A358755

/-! ## A358755.P16728024352328893065

`and(1, A276084(n+1)+A016796(n))`
-/

namespace A358755.P16728024352328893065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A276084 (n + 1) + A016796 n)

end

end A358755.P16728024352328893065

namespace A358755

/-- `and(1, A276084(n+1)+A016796(n))` -/
def P16728024352328893065.Spec : Prop :=
  ∀ n, P16728024352328893065.a n = A358755 (n + 1)

end A358755

/-! ## A358755.P5350341349112249177

`A000035(A276084(n+1)+n)`
-/

namespace A358755.P5350341349112249177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A276084 (n + 1) + (n : ℤ)).toNat

end

end A358755.P5350341349112249177

namespace A358755

/-- `A000035(A276084(n+1)+n)` -/
def P5350341349112249177.Spec : Prop :=
  ∀ n, P5350341349112249177.a n = A358755 (n + 1)

end A358755

/-! ## A358755.P768713900843059320

`A059841(A257993(n+1)+n)`
-/

namespace A358755.P768713900843059320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A257993 (n + 1) + (n : ℤ)).toNat

end

end A358755.P768713900843059320

namespace A358755

/-- `A059841(A257993(n+1)+n)` -/
def P768713900843059320.Spec : Prop :=
  ∀ n, P768713900843059320.a n = A358755 (n + 1)

end A358755

/-!
# A358756: Numbers k such that the smallest prime that does not divide them is of the form 6m+1.

The programs for A358756, the canonical program `A358756.P844014262554794616` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358756 has offset 1).

The definition of A358756 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2897 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A358756.P844014262554794616

`filter[A008592(1+n), A358754(#)]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A358756

/-- `filter[A008592(1+n), A358754(#)]` -/
def P844014262554794616.Spec : Prop :=
  ∀ n, P844014262554794616.a n = A358756 (n + 1)

theorem P844014262554794616.correct : P844014262554794616.Spec := by
  intro n
  simp only [A358756, Nat.add_sub_cancel]

end A358756

/-! ## A358756.P3210503673436144678

`filter[A008597(n+1), A358754(#)]`
-/

namespace A358756.P3210503673436144678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008597 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358754 (f1 j).toNat = 1) n)

end

end A358756.P3210503673436144678

namespace A358756

/-- `filter[A008597(n+1), A358754(#)]` -/
def P3210503673436144678.Spec : Prop :=
  ∀ n, P3210503673436144678.a n = A358756 (n + 1)

end A358756

/-! ## A358756.P15768834059889097135

`filter[A079877(1+n), A358754(#)]`
-/

namespace A358756.P15768834059889097135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079877 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358754 (f1 j).toNat = 1) n)

end

end A358756.P15768834059889097135

namespace A358756

/-- `filter[A079877(1+n), A358754(#)]` -/
def P15768834059889097135.Spec : Prop :=
  ∀ n, P15768834059889097135.a n = A358756 (n + 1)

end A358756

/-! ## A358756.P15869974824387975702

`filter[A094229(n+1), A358754(#)]`
-/

namespace A358756.P15869974824387975702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094229 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358754 (f1 j).toNat = 1) n)

end

end A358756.P15869974824387975702

namespace A358756

/-- `filter[A094229(n+1), A358754(#)]` -/
def P15869974824387975702.Spec : Prop :=
  ∀ n, P15869974824387975702.a n = A358756 (n + 1)

end A358756

/-! ## A358756.P6500805052994700718

`filter[A131933(n+1), A358754(#)]`
-/

namespace A358756.P6500805052994700718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131933 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358754 (f1 j).toNat = 1) n)

end

end A358756.P6500805052994700718

namespace A358756

/-- `filter[A131933(n+1), A358754(#)]` -/
def P6500805052994700718.Spec : Prop :=
  ∀ n, P6500805052994700718.a n = A358756 (n + 1)

end A358756

/-! ## A358756.P12869450427732913948

`filter[A134651(n+1), A358754(#)]`
-/

namespace A358756.P12869450427732913948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134651 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358754 (f1 j).toNat = 1) n)

end

end A358756.P12869450427732913948

namespace A358756

/-- `filter[A134651(n+1), A358754(#)]` -/
def P12869450427732913948.Spec : Prop :=
  ∀ n, P12869450427732913948.a n = A358756 (n + 1)

end A358756

/-! ## A358756.P16523954061423414337

`filter[A226944(n+1), A358754(#)]`
-/

namespace A358756.P16523954061423414337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226944 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358754 (f1 j).toNat = 1) n)

end

end A358756.P16523954061423414337

namespace A358756

/-- `filter[A226944(n+1), A358754(#)]` -/
def P16523954061423414337.Spec : Prop :=
  ∀ n, P16523954061423414337.a n = A358756 (n + 1)

end A358756

/-! ## A358756.P17314588616344018839

`filter[A249674(n+1), A358754(#)]`
-/

namespace A358756.P17314588616344018839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249674 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358754 (f1 j).toNat = 1) n)

end

end A358756.P17314588616344018839

namespace A358756

/-- `filter[A249674(n+1), A358754(#)]` -/
def P17314588616344018839.Spec : Prop :=
  ∀ n, P17314588616344018839.a n = A358756 (n + 1)

end A358756

/-! ## A358756.P4562484166721418801

`filter[A378885(n+1), A358754(#)]`
-/

namespace A358756.P4562484166721418801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378885 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358754 (f1 j).toNat = 1) n)

end

end A358756.P4562484166721418801

namespace A358756

/-- `filter[A378885(n+1), A358754(#)]` -/
def P4562484166721418801.Spec : Prop :=
  ∀ n, P4562484166721418801.a n = A358756 (n + 1)

end A358756

/-! ## A358756.P4904301577139784746

`filter[A396948(n+1), A358754(#)]`
-/

namespace A358756.P4904301577139784746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396948 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358754 (f1 j).toNat = 1) n)

end

end A358756.P4904301577139784746

namespace A358756

/-- `filter[A396948(n+1), A358754(#)]` -/
def P4904301577139784746.Spec : Prop :=
  ∀ n, P4904301577139784746.a n = A358756 (n + 1)

end A358756

/-! ## A358756.P13727926184666195350

`filter[A256883(n+2), A358754(#)]`
-/

namespace A358756.P13727926184666195350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256883 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358754 (f1 j).toNat = 1) n)

end

end A358756.P13727926184666195350

namespace A358756

/-- `filter[A256883(n+2), A358754(#)]` -/
def P13727926184666195350.Spec : Prop :=
  ∀ n, P13727926184666195350.a n = A358756 (n + 1)

end A358756

/-! ## A358756.P9412659811419661198

`filter[A267747(n+2), A358754(#)]`
-/

namespace A358756.P9412659811419661198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267747 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358754 (f1 j).toNat = 1) n)

end

end A358756.P9412659811419661198

namespace A358756

/-- `filter[A267747(n+2), A358754(#)]` -/
def P9412659811419661198.Spec : Prop :=
  ∀ n, P9412659811419661198.a n = A358756 (n + 1)

end A358756

/-! ## A358756.P3143711615951515332

`filter[A063311(n+3), A358754(#)]`
-/

namespace A358756.P3143711615951515332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063311 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358754 (f1 j).toNat = 1) n)

end

end A358756.P3143711615951515332

namespace A358756

/-- `filter[A063311(n+3), A358754(#)]` -/
def P3143711615951515332.Spec : Prop :=
  ∀ n, P3143711615951515332.a n = A358756 (n + 1)

end A358756

/-! ## A358756.P2398927974267949998

`filter[A370532(n+1), A358754(#)]`
-/

namespace A358756.P2398927974267949998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370532 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358754 (f1 j).toNat = 1) n)

end

end A358756.P2398927974267949998

namespace A358756

/-- `filter[A370532(n+1), A358754(#)]` -/
def P2398927974267949998.Spec : Prop :=
  ∀ n, P2398927974267949998.a n = A358756 (n + 1)

end A358756

/-! ## A358756.P8358930096186796260

`filter[A069087(n+1), A358754(#)]`
-/

namespace A358756.P8358930096186796260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069087 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358754 (f1 j).toNat = 1) n)

end

end A358756.P8358930096186796260

namespace A358756

/-- `filter[A069087(n+1), A358754(#)]` -/
def P8358930096186796260.Spec : Prop :=
  ∀ n, P8358930096186796260.a n = A358756 (n + 1)

end A358756

/-! ## A358756.P10886734791987276956

`filter[A236327(n+1), A358754(#)]`
-/

namespace A358756.P10886734791987276956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236327 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358754 (f1 j).toNat = 1) n)

end

end A358756.P10886734791987276956

namespace A358756

/-- `filter[A236327(n+1), A358754(#)]` -/
def P10886734791987276956.Spec : Prop :=
  ∀ n, P10886734791987276956.a n = A358756 (n + 1)

end A358756

/-! ## A358756.P15859788443694280935

`filter[A195035(2*n+1), A358754(#)]`
-/

namespace A358756.P15859788443694280935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195035 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358754 (f1 j).toNat = 1) n)

end

end A358756.P15859788443694280935

namespace A358756

/-- `filter[A195035(2*n+1), A358754(#)]` -/
def P15859788443694280935.Spec : Prop :=
  ∀ n, P15859788443694280935.a n = A358756 (n + 1)

end A358756

/-! ## A358756.P14316640280168772742

`filter[A317315(n+1), A358754(#)]`
-/

namespace A358756.P14316640280168772742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317315 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358754 (f1 j).toNat = 1) n)

end

end A358756.P14316640280168772742

namespace A358756

/-- `filter[A317315(n+1), A358754(#)]` -/
def P14316640280168772742.Spec : Prop :=
  ∀ n, P14316640280168772742.a n = A358756 (n + 1)

end A358756

/-! ## A358756.P6388620987960752175

`filter[A186438(n+1), A358754(#)]`
-/

namespace A358756.P6388620987960752175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186438 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358754 (f1 j).toNat = 1) n)

end

end A358756.P6388620987960752175

namespace A358756

/-- `filter[A186438(n+1), A358754(#)]` -/
def P6388620987960752175.Spec : Prop :=
  ∀ n, P6388620987960752175.a n = A358756 (n + 1)

end A358756

/-! ## A358756.P16155892128492316713

`filter[A364462(n+1), A358754(#)]`
-/

namespace A358756.P16155892128492316713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364462 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358754 (f1 j).toNat = 1) n)

end

end A358756.P16155892128492316713

namespace A358756

/-- `filter[A364462(n+1), A358754(#)]` -/
def P16155892128492316713.Spec : Prop :=
  ∀ n, P16155892128492316713.a n = A358756 (n + 1)

end A358756

/-!
# A358757: Numbers k such that the smallest prime that does not divide them is of the form 6m-1.

The programs for A358757, the canonical program `A358757.P5737708238114910704` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358757 has offset 1).

The definition of A358757 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A358757.P5737708238114910704

`filter[2*(n+1), A358755(#)]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A358757

/-- `filter[2*(n+1), A358755(#)]` -/
def P5737708238114910704.Spec : Prop :=
  ∀ n, (P5737708238114910704.a n : ℤ) = A358757 (n + 1)

theorem P5737708238114910704.correct : P5737708238114910704.Spec := by
  intro n
  simp only [A358757, Nat.add_sub_cancel]

end A358757

/-! ## A358757.P8352494500240795570

`filter[A008458(n+1), A358847(#)]`
-/

namespace A358757.P8352494500240795570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008458 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358847 (f1 j).toNat = 1) n)

end

end A358757.P8352494500240795570

namespace A358757

/-- `filter[A008458(n+1), A358847(#)]` -/
def P8352494500240795570.Spec : Prop :=
  ∀ n, P8352494500240795570.a n = A358757 (n + 1)

end A358757

/-! ## A358757.P11015225068448491001

`filter[A008588(n+1), A358847(#)]`
-/

namespace A358757.P11015225068448491001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008588 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358847 (f1 j).toNat = 1) n)

end

end A358757.P11015225068448491001

namespace A358757

/-- `filter[A008588(n+1), A358847(#)]` -/
def P11015225068448491001.Spec : Prop :=
  ∀ n, P11015225068448491001.a n = A358757 (n + 1)

end A358757

/-! ## A358757.P9033233919415433223

`eq[1, A358755(n+1)]+1`
-/

namespace A358757.P9033233919415433223
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358755 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A358757.P9033233919415433223

namespace A358757

/-- `eq[1, A358755(n+1)]+1` -/
def P9033233919415433223.Spec : Prop :=
  ∀ n, (P9033233919415433223.a n : ℤ) = A358757 (n + 1)

end A358757

/-! ## A358757.P6028764754355268658

`∩[2*n, A342051(n+1)]`
-/

namespace A358757.P6028764754355268658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342051 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358757.P6028764754355268658

namespace A358757

/-- `∩[2*n, A342051(n+1)]` -/
def P6028764754355268658.Spec : Prop :=
  ∀ n, (P6028764754355268658.a n : ℤ) = A358757 (n + 1)

end A358757

/-! ## A358757.P7509932053852612214

`A020725(eq[1, A358755(n+1)])`
-/

namespace A358757.P7509932053852612214
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358755 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A358757.P7509932053852612214

namespace A358757

/-- `A020725(eq[1, A358755(n+1)])` -/
def P7509932053852612214.Spec : Prop :=
  ∀ n, P7509932053852612214.a n = A358757 (n + 1)

end A358757

/-! ## A358757.P1826288697616897353

`∩[A342051(n+1), A372048(A250120(n))]`
-/

namespace A358757.P1826288697616897353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372048 (A250120 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358757.P1826288697616897353

namespace A358757

/-- `∩[A342051(n+1), A372048(A250120(n))]` -/
def P1826288697616897353.Spec : Prop :=
  ∀ n, (P1826288697616897353.a n : ℤ) = A358757 (n + 1)

end A358757

/-! ## A358757.P4308437615663647334

`6*A358849(n+1)`
-/

namespace A358757.P4308437615663647334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A358849 (n + 1)

end

end A358757.P4308437615663647334

namespace A358757

/-- `6*A358849(n+1)` -/
def P4308437615663647334.Spec : Prop :=
  ∀ n, P4308437615663647334.a n = A358757 (n + 1)

end A358757

/-! ## A358757.P4914087445611005839

`A008458(A358849(n+1))`
-/

namespace A358757.P4914087445611005839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008458 (A358849 (n + 1)).toNat

end

end A358757.P4914087445611005839

namespace A358757

/-- `A008458(A358849(n+1))` -/
def P4914087445611005839.Spec : Prop :=
  ∀ n, P4914087445611005839.a n = A358757 (n + 1)

end A358757

/-!
# A358758: a(n) = 1 if A358669(n) == 1 (mod 4), otherwise 0.

The programs for A358758, the canonical program `A358758.P5296361362316919878` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358758 has offset 0).

The definition of A358758 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A358758.P4947629921832084329

`1-A152822(n)-A358759(n)`
-/

namespace A358758.P4947629921832084329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A152822 n - A358759 n

end

end A358758.P4947629921832084329

namespace A358758

/-- `1-A152822(n)-A358759(n)` -/
def P4947629921832084329.Spec : Prop :=
  ∀ n, P4947629921832084329.a n = A358758 n

/-- Found by the tactic `unfold_references`. -/
theorem P4947629921832084329.correct : P4947629921832084329.Spec := by
  intro n
  simp only [A358758, Nat.add_sub_cancel, A358758.P4947629921832084329.a, A358758.P5296361362316919878.a, A000292, A000292.P18322089543142633594.a, A152822, A152822.P16322060659010648271.a, A358759, A358759.P3980569333545813938.a, A358765, A358765.P482776091523711210.a, A166486, A166486.P13501783531280266850.a, A358669, A358669.P10572792183562855357.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A276086, A276086.P2628529171982043184.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A349394, A349394.P210516795435731064.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A358758

/-! ## A358758.P12592202111115505288

`A353488(n)*A358771(n)+A353489(n)*A358773(n)`
-/

namespace A358758.P12592202111115505288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353488 n * A358771 n + A353489 n * A358773 n

end

end A358758.P12592202111115505288

namespace A358758

/-- `A353488(n)*A358771(n)+A353489(n)*A358773(n)` -/
def P12592202111115505288.Spec : Prop :=
  ∀ n, P12592202111115505288.a n = A358758 n

end A358758

/-! ## A358758.P12526374629810602815

`char[A358748(n+1)]`
-/

namespace A358758.P12526374629810602815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358748 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A358758.P12526374629810602815

namespace A358758

/-- `char[A358748(n+1)]` -/
def P12526374629810602815.Spec : Prop :=
  ∀ n, (P12526374629810602815.a n : ℤ) = A358758 n

end A358758

/-! ## A358758.P5296361362316919878

`A000292(A358765(n))%2`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A358758

/-- `A000292(A358765(n))%2` -/
def P5296361362316919878.Spec : Prop :=
  ∀ n, P5296361362316919878.a n = A358758 n

theorem P5296361362316919878.correct : P5296361362316919878.Spec := by
  intro n
  simp only [A358758]

end A358758

/-! ## A358758.P9357831401401767182

`char[eq[A152822(n), A358759(n)]]`
-/

namespace A358758.P9357831401401767182
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152822 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358759 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A358758.P9357831401401767182

namespace A358758

/-- `char[eq[A152822(n), A358759(n)]]` -/
def P9357831401401767182.Spec : Prop :=
  ∀ n, (P9357831401401767182.a n : ℤ) = A358758 n

end A358758

/-! ## A358758.P11895642744082098787

`A116377(8-val(A358765(n)+1, 2))`
-/

namespace A358758.P11895642744082098787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116377 (8 - SequenceMachineLib.valuation (A358765 n + 1).toNat 2)

end

end A358758.P11895642744082098787

namespace A358758

/-- `A116377(8-val(A358765(n)+1, 2))` -/
def P11895642744082098787.Spec : Prop :=
  ∀ n, P11895642744082098787.a n = A358758 n

end A358758

/-! ## A358758.P7599900343794541927

`A356921((val(A358765(n)+1, 2)+2)²-1)`
-/

namespace A358758.P7599900343794541927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356921 ((SequenceMachineLib.valuation (A358765 n + 1).toNat 2 + 2) ^ 2 - 1)

end

end A358758.P7599900343794541927

namespace A358758

/-- `A356921((val(A358765(n)+1, 2)+2)²-1)` -/
def P7599900343794541927.Spec : Prop :=
  ∀ n, P7599900343794541927.a n = A358758 n

end A358758

/-! ## A358758.P4451893698757018418

`A059841(A358759(n)+A318516(n+2))`
-/

namespace A358758.P4451893698757018418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A358759 n + A318516 (n + 2)).toNat

end

end A358758.P4451893698757018418

namespace A358758

/-- `A059841(A358759(n)+A318516(n+2))` -/
def P4451893698757018418.Spec : Prop :=
  ∀ n, P4451893698757018418.a n = A358758 n

end A358758

/-! ## A358758.P15771982559416223261

`A358771(n*A353488(n))+A358773(n*A353489(n))`
-/

namespace A358758.P15771982559416223261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358771 ((n : ℤ) * A353488 n).toNat + A358773 ((n : ℤ) * A353489 n).toNat

end

end A358758.P15771982559416223261

namespace A358758

/-- `A358771(n*A353488(n))+A358773(n*A353489(n))` -/
def P15771982559416223261.Spec : Prop :=
  ∀ n, P15771982559416223261.a n = A358758 n

end A358758

/-! ## A358758.P7167610185310506296

`A121262(A358759(n)+A106612(3*n+2))`
-/

namespace A358758.P7167610185310506296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121262 (A358759 n + A106612 (3 * n + 2)).toNat

end

end A358758.P7167610185310506296

namespace A358758

/-- `A121262(A358759(n)+A106612(3*n+2))` -/
def P7167610185310506296.Spec : Prop :=
  ∀ n, P7167610185310506296.a n = A358758 n

end A358758

/-! ## A358758.P1909970536253114835

`A353528(A358759(n)+A047219(3*n+2))`
-/

namespace A358758.P1909970536253114835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353528 (A358759 n + A047219 (3 * n + 2)).toNat

end

end A358758.P1909970536253114835

namespace A358758

/-- `A353528(A358759(n)+A047219(3*n+2))` -/
def P1909970536253114835.Spec : Prop :=
  ∀ n, P1909970536253114835.a n = A358758 n

end A358758

/-!
# A358759: a(n) = 1 if A358669(n) == 3 (mod 4), otherwise 0.

The programs for A358759, the canonical program `A358759.P3980569333545813938` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358759 has offset 0).

The definition of A358759 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A358758, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A358759.P3980569333545813938

`1-A152822(n)-A358758(n)`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A358759

/-- `1-A152822(n)-A358758(n)` -/
def P3980569333545813938.Spec : Prop :=
  ∀ n, P3980569333545813938.a n = A358759 n

theorem P3980569333545813938.correct : P3980569333545813938.Spec := by
  intro n
  simp only [A358759]

end A358759

/-! ## A358759.P8689522074696839072

`A353488(n)*A358773(n)+A353489(n)*A358771(n)`
-/

namespace A358759.P8689522074696839072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353488 n * A358773 n + A353489 n * A358771 n

end

end A358759.P8689522074696839072

namespace A358759

/-- `A353488(n)*A358773(n)+A353489(n)*A358771(n)` -/
def P8689522074696839072.Spec : Prop :=
  ∀ n, P8689522074696839072.a n = A358759 n

end A358759

/-! ## A358759.P3055501810419085977

`char[A358749(1+n)]`
-/

namespace A358759.P3055501810419085977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358749 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A358759.P3055501810419085977

namespace A358759

/-- `char[A358749(1+n)]` -/
def P3055501810419085977.Spec : Prop :=
  ∀ n, (P3055501810419085977.a n : ℤ) = A358759 n

end A358759

/-! ## A358759.P15393945084310461468

`A121262(A358765(n)+1)`
-/

namespace A358759.P15393945084310461468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121262 (A358765 n + 1).toNat

end

end A358759.P15393945084310461468

namespace A358759

/-- `A121262(A358765(n)+1)` -/
def P15393945084310461468.Spec : Prop :=
  ∀ n, P15393945084310461468.a n = A358759 n

end A358759

/-! ## A358759.P15703374351525927657

`char[eq[A152822(n), A358758(n)]]`
-/

namespace A358759.P15703374351525927657
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152822 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358758 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A358759.P15703374351525927657

namespace A358759

/-- `char[eq[A152822(n), A358758(n)]]` -/
def P15703374351525927657.Spec : Prop :=
  ∀ n, (P15703374351525927657.a n : ℤ) = A358759 n

end A358759

/-! ## A358759.P8164716235014590540

`A152822(A358765(n)+1)-A152822(n)`
-/

namespace A358759.P8164716235014590540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152822 (A358765 n + 1).toNat - A152822 n

end

end A358759.P8164716235014590540

namespace A358759

/-- `A152822(A358765(n)+1)-A152822(n)` -/
def P8164716235014590540.Spec : Prop :=
  ∀ n, P8164716235014590540.a n = A358759 n

end A358759

/-! ## A358759.P18083473521777133281

`A358773(n*A353488(n))+A358771(n*A353489(n))`
-/

namespace A358759.P18083473521777133281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358773 ((n : ℤ) * A353488 n).toNat + A358771 ((n : ℤ) * A353489 n).toNat

end

end A358759.P18083473521777133281

namespace A358759

/-- `A358773(n*A353488(n))+A358771(n*A353489(n))` -/
def P18083473521777133281.Spec : Prop :=
  ∀ n, P18083473521777133281.a n = A358759 n

end A358759

/-! ## A358759.P9344075764635251568

`A121262(n+2)-A358758(n)`
-/

namespace A358759.P9344075764635251568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121262 (n + 2) - A358758 n

end

end A358759.P9344075764635251568

namespace A358759

/-- `A121262(n+2)-A358758(n)` -/
def P9344075764635251568.Spec : Prop :=
  ∀ n, P9344075764635251568.a n = A358759 n

end A358759

/-! ## A358759.P12994985678047804781

`val(A076921(2*(n+1)+A358765(n)+1)+1, 2)`
-/

namespace A358759.P12994985678047804781
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A076921 ((2 * (n + 1) : ℤ) + (A358765 n + 1)).toNat + 1).toNat 2

end

end A358759.P12994985678047804781

namespace A358759

/-- `val(A076921(2*(n+1)+A358765(n)+1)+1, 2)` -/
def P12994985678047804781.Spec : Prop :=
  ∀ n, (P12994985678047804781.a n : ℤ) = A358759 n

end A358759

/-! ## A358759.P17415349198725083331

`A000035(A002620(A358758(n)+n))`
-/

namespace A358759.P17415349198725083331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A002620 (A358758 n + (n : ℤ)).toNat).toNat

end

end A358759.P17415349198725083331

namespace A358759

/-- `A000035(A002620(A358758(n)+n))` -/
def P17415349198725083331.Spec : Prop :=
  ∀ n, P17415349198725083331.a n = A358759 n

end A358759

/-!
# A358760: Numbers k for which A349905(k) is a multiple of 4, where A349905(k) is the arithmetic derivative applied to the prime shifted k.

The programs for A358760, the canonical program `A358760.P11879687346543983601` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358760 has offset 1).

The definition of A358760 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A358760.P11879687346543983601

`lt[0, A358750(n+1)]+1`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A358760

/-- `lt[0, A358750(n+1)]+1` -/
def P11879687346543983601.Spec : Prop :=
  ∀ n, (P11879687346543983601.a n : ℤ) = A358760 (n + 1)

theorem P11879687346543983601.correct : P11879687346543983601.Spec := by
  intro n
  simp only [A358760, Nat.add_sub_cancel]

end A358760

/-! ## A358760.P611488032795773257

`record[A000027(n+1)*A358750(n+1)]`
-/

namespace A358760.P611488032795773257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) * A358750 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A358760.P611488032795773257

namespace A358760

/-- `record[A000027(n+1)*A358750(n+1)]` -/
def P611488032795773257.Spec : Prop :=
  ∀ n, P611488032795773257.a n = A358760 (n + 1)

end A358760

/-! ## A358760.P8794554290408366557

`eq[A066829(n+1), A358752(n+1)]+1`
-/

namespace A358760.P8794554290408366557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066829 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358752 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A358760.P8794554290408366557

namespace A358760

/-- `eq[A066829(n+1), A358752(n+1)]+1` -/
def P8794554290408366557.Spec : Prop :=
  ∀ n, (P8794554290408366557.a n : ℤ) = A358760 (n + 1)

end A358760

/-! ## A358760.P16319097072233716793

`filter[A305980(n+1), A358750(#)]`
-/

namespace A358760.P16319097072233716793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305980 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358750 (f1 j).toNat = 1) n)

end

end A358760.P16319097072233716793

namespace A358760

/-- `filter[A305980(n+1), A358750(#)]` -/
def P16319097072233716793.Spec : Prop :=
  ∀ n, P16319097072233716793.a n = A358760 (n + 1)

end A358760

/-! ## A358760.P17099707463683618585

`filter[A028260(n+1), A358750(#)]`
-/

namespace A358760.P17099707463683618585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028260 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358750 (f1 j).toNat = 1) n)

end

end A358760.P17099707463683618585

namespace A358760

/-- `filter[A028260(n+1), A358750(#)]` -/
def P17099707463683618585.Spec : Prop :=
  ∀ n, P17099707463683618585.a n = A358760 (n + 1)

end A358760

/-! ## A358760.P9406938933397858707

`filter[A018252(n+1), A358750(#)]`
-/

namespace A358760.P9406938933397858707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358750 (f1 j).toNat = 1) n)

end

end A358760.P9406938933397858707

namespace A358760

/-- `filter[A018252(n+1), A358750(#)]` -/
def P9406938933397858707.Spec : Prop :=
  ∀ n, P9406938933397858707.a n = A358760 (n + 1)

end A358760

/-! ## A358760.P8586076190466177435

`filter[A141468(n+2), A358750(#)]`
-/

namespace A358760.P8586076190466177435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358750 (f1 j).toNat = 1) n)

end

end A358760.P8586076190466177435

namespace A358760

/-- `filter[A141468(n+2), A358750(#)]` -/
def P8586076190466177435.Spec : Prop :=
  ∀ n, P8586076190466177435.a n = A358760 (n + 1)

end A358760

/-! ## A358760.P5951024405252781343

`filter[A347450(n+1), A358750(#)]`
-/

namespace A358760.P5951024405252781343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347450 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358750 (f1 j).toNat = 1) n)

end

end A358760.P5951024405252781343

namespace A358760

/-- `filter[A347450(n+1), A358750(#)]` -/
def P5951024405252781343.Spec : Prop :=
  ∀ n, P5951024405252781343.a n = A358760 (n + 1)

end A358760

/-! ## A358760.P10355739489891366824

`filter[A222307(2*n+1), A358750(#)]`
-/

namespace A358760.P10355739489891366824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222307 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358750 (f1 j).toNat = 1) n)

end

end A358760.P10355739489891366824

namespace A358760

/-- `filter[A222307(2*n+1), A358750(#)]` -/
def P10355739489891366824.Spec : Prop :=
  ∀ n, P10355739489891366824.a n = A358760 (n + 1)

end A358760

/-! ## A358760.P15785805119204827487

`filter[A174891(n+1), A358750(#)]`
-/

namespace A358760.P15785805119204827487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174891 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358750 (f1 j).toNat = 1) n)

end

end A358760.P15785805119204827487

namespace A358760

/-- `filter[A174891(n+1), A358750(#)]` -/
def P15785805119204827487.Spec : Prop :=
  ∀ n, P15785805119204827487.a n = A358760 (n + 1)

end A358760

/-! ## A358760.P14879850098318565673

`filter[A239289(n+1), A358750(#)]`
-/

namespace A358760.P14879850098318565673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239289 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358750 (f1 j).toNat = 1) n)

end

end A358760.P14879850098318565673

namespace A358760

/-- `filter[A239289(n+1), A358750(#)]` -/
def P14879850098318565673.Spec : Prop :=
  ∀ n, P14879850098318565673.a n = A358760 (n + 1)

end A358760

/-! ## A358760.P1887771800991710159

`filter[A233182(n+1), A358750(#)]`
-/

namespace A358760.P1887771800991710159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233182 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358750 (f1 j).toNat = 1) n)

end

end A358760.P1887771800991710159

namespace A358760

/-- `filter[A233182(n+1), A358750(#)]` -/
def P1887771800991710159.Spec : Prop :=
  ∀ n, P1887771800991710159.a n = A358760 (n + 1)

end A358760

/-! ## A358760.P3637839767510291722

`filter[A056653(n+1), A358750(#)]`
-/

namespace A358760.P3637839767510291722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056653 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358750 (f1 j).toNat = 1) n)

end

end A358760.P3637839767510291722

namespace A358760

/-- `filter[A056653(n+1), A358750(#)]` -/
def P3637839767510291722.Spec : Prop :=
  ∀ n, P3637839767510291722.a n = A358760 (n + 1)

end A358760

/-! ## A358760.P5783145980333231251

`filter[A065090(n+1), A358750(#)]`
-/

namespace A358760.P5783145980333231251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358750 (f1 j).toNat = 1) n)

end

end A358760.P5783145980333231251

namespace A358760

/-- `filter[A065090(n+1), A358750(#)]` -/
def P5783145980333231251.Spec : Prop :=
  ∀ n, P5783145980333231251.a n = A358760 (n + 1)

end A358760

/-! ## A358760.P18065999648587228710

`filter[A171581(n+1), A358750(#)]`
-/

namespace A358760.P18065999648587228710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171581 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358750 (f1 j).toNat = 1) n)

end

end A358760.P18065999648587228710

namespace A358760

/-- `filter[A171581(n+1), A358750(#)]` -/
def P18065999648587228710.Spec : Prop :=
  ∀ n, P18065999648587228710.a n = A358760 (n + 1)

end A358760

/-! ## A358760.P9759385564898098922

`filter[A338924(n+1), A358750(#)]`
-/

namespace A358760.P9759385564898098922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338924 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358750 (f1 j).toNat = 1) n)

end

end A358760.P9759385564898098922

namespace A358760

/-- `filter[A338924(n+1), A358750(#)]` -/
def P9759385564898098922.Spec : Prop :=
  ∀ n, P9759385564898098922.a n = A358760 (n + 1)

end A358760

/-! ## A358760.P16909911487865304715

`filter[A173905(n+2), A358750(#)]`
-/

namespace A358760.P16909911487865304715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173905 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358750 (f1 j).toNat = 1) n)

end

end A358760.P16909911487865304715

namespace A358760

/-- `filter[A173905(n+2), A358750(#)]` -/
def P16909911487865304715.Spec : Prop :=
  ∀ n, P16909911487865304715.a n = A358760 (n + 1)

end A358760

/-! ## A358760.P6361912224576652057

`filter[A073900(n+1), A358750(#)]`
-/

namespace A358760.P6361912224576652057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358750 (f1 j).toNat = 1) n)

end

end A358760.P6361912224576652057

namespace A358760

/-- `filter[A073900(n+1), A358750(#)]` -/
def P6361912224576652057.Spec : Prop :=
  ∀ n, P6361912224576652057.a n = A358760 (n + 1)

end A358760

/-! ## A358760.P9794751083554861472

`filter[A073899(n+1), A358750(#)]`
-/

namespace A358760.P9794751083554861472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073899 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358750 (f1 j).toNat = 1) n)

end

end A358760.P9794751083554861472

namespace A358760

/-- `filter[A073899(n+1), A358750(#)]` -/
def P9794751083554861472.Spec : Prop :=
  ∀ n, P9794751083554861472.a n = A358760 (n + 1)

end A358760

/-! ## A358760.P795222549104184115

`filter[A171085(n+1), A358750(#)]`
-/

namespace A358760.P795222549104184115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171085 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358750 (f1 j).toNat = 1) n)

end

end A358760.P795222549104184115

namespace A358760

/-- `filter[A171085(n+1), A358750(#)]` -/
def P795222549104184115.Spec : Prop :=
  ∀ n, P795222549104184115.a n = A358760 (n + 1)

end A358760

/-!
# A358761: Numbers k for which bigomega(k) == 1 (mod 4).

The programs for A358761, the canonical program `A358761.P2610314439349655853` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358761 has offset 1).

The definition of A358761 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A358761.P8452798746548771351

`eq[1, A358751(1+n)]+1`
-/

namespace A358761.P8452798746548771351
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358751 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A358761.P8452798746548771351

namespace A358761

/-- `eq[1, A358751(1+n)]+1` -/
def P8452798746548771351.Spec : Prop :=
  ∀ n, (P8452798746548771351.a n : ℤ) = A358761 (n + 1)

end A358761

/-! ## A358761.P4479578085610030844

`lt[1, 1+A358751(n+1)]+1`
-/

namespace A358761.P4479578085610030844
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A358751 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A358761.P4479578085610030844

namespace A358761

/-- `lt[1, 1+A358751(n+1)]+1` -/
def P4479578085610030844.Spec : Prop :=
  ∀ n, (P4479578085610030844.a n : ℤ) = A358761 (n + 1)

end A358761

/-! ## A358761.P2610314439349655853

`eq[1, A001222(1+n)%4]+1`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A358761

/-- `eq[1, A001222(1+n)%4]+1` -/
def P2610314439349655853.Spec : Prop :=
  ∀ n, (P2610314439349655853.a n : ℤ) = A358761 (n + 1)

theorem P2610314439349655853.correct : P2610314439349655853.Spec := by
  intro n
  simp only [A358761, Nat.add_sub_cancel]

end A358761

/-! ## A358761.P13205966839537836521

`eq[1, val(A001222(2*(n+1)), 2)]+1`
-/

namespace A358761.P13205966839537836521
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A001222 (2 * (n + 1))).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A358761.P13205966839537836521

namespace A358761

/-- `eq[1, val(A001222(2*(n+1)), 2)]+1` -/
def P13205966839537836521.Spec : Prop :=
  ∀ n, (P13205966839537836521.a n : ℤ) = A358761 (n + 1)

end A358761

/-! ## A358761.P12259644646565721014

`filter[A344180(n), A358751(#)]`
-/

namespace A358761.P12259644646565721014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358751 (f1 j).toNat = 1) n)

end

end A358761.P12259644646565721014

namespace A358761

/-- `filter[A344180(n), A358751(#)]` -/
def P12259644646565721014.Spec : Prop :=
  ∀ n, P12259644646565721014.a n = A358761 (n + 1)

end A358761

/-! ## A358761.P12926020649625941786

`eq[1, A010873(A001222(n+1))]+1`
-/

namespace A358761.P12926020649625941786
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010873 (A001222 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A358761.P12926020649625941786

namespace A358761

/-- `eq[1, A010873(A001222(n+1))]+1` -/
def P12926020649625941786.Spec : Prop :=
  ∀ n, (P12926020649625941786.a n : ℤ) = A358761 (n + 1)

end A358761

/-! ## A358761.P13605543154574060564

`filter[A026424(n+1), A358751(#)]`
-/

namespace A358761.P13605543154574060564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026424 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358751 (f1 j).toNat = 1) n)

end

end A358761.P13605543154574060564

namespace A358761

/-- `filter[A026424(n+1), A358751(#)]` -/
def P13605543154574060564.Spec : Prop :=
  ∀ n, P13605543154574060564.a n = A358761 (n + 1)

end A358761

/-! ## A358761.P18181231196575704776

`filter[A026422(n+1), A358751(#)]`
-/

namespace A358761.P18181231196575704776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026422 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358751 (f1 j).toNat = 1) n)

end

end A358761.P18181231196575704776

namespace A358761

/-- `filter[A026422(n+1), A358751(#)]` -/
def P18181231196575704776.Spec : Prop :=
  ∀ n, P18181231196575704776.a n = A358761 (n + 1)

end A358761

/-! ## A358761.P14836952081131657639

`filter[A344609(n+1), A358751(#)]`
-/

namespace A358761.P14836952081131657639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344609 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358751 (f1 j).toNat = 1) n)

end

end A358761.P14836952081131657639

namespace A358761

/-- `filter[A344609(n+1), A358751(#)]` -/
def P14836952081131657639.Spec : Prop :=
  ∀ n, P14836952081131657639.a n = A358761 (n + 1)

end A358761

/-! ## A358761.P18312245841135718389

`filter[A084384(n+1), A358751(#)]`
-/

namespace A358761.P18312245841135718389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084384 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358751 (f1 j).toNat = 1) n)

end

end A358761.P18312245841135718389

namespace A358761

/-- `filter[A084384(n+1), A358751(#)]` -/
def P18312245841135718389.Spec : Prop :=
  ∀ n, P18312245841135718389.a n = A358761 (n + 1)

end A358761

/-! ## A358761.P547330662545980466

`filter[A359766(n+1), A358751(#)]`
-/

namespace A358761.P547330662545980466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359766 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358751 (f1 j).toNat = 1) n)

end

end A358761.P547330662545980466

namespace A358761

/-- `filter[A359766(n+1), A358751(#)]` -/
def P547330662545980466.Spec : Prop :=
  ∀ n, P547330662545980466.a n = A358761 (n + 1)

end A358761

/-! ## A358761.P10942145468759866705

`filter[A374473(n+1), A358751(#)]`
-/

namespace A358761.P10942145468759866705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374473 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358751 (f1 j).toNat = 1) n)

end

end A358761.P10942145468759866705

namespace A358761

/-- `filter[A374473(n+1), A358751(#)]` -/
def P10942145468759866705.Spec : Prop :=
  ∀ n, P10942145468759866705.a n = A358761 (n + 1)

end A358761

/-! ## A358761.P12469311150646530917

`filter[A371782(n+1), A358751(#)]`
-/

namespace A358761.P12469311150646530917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371782 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358751 (f1 j).toNat = 1) n)

end

end A358761.P12469311150646530917

namespace A358761

/-- `filter[A371782(n+1), A358751(#)]` -/
def P12469311150646530917.Spec : Prop :=
  ∀ n, P12469311150646530917.a n = A358761 (n + 1)

end A358761

/-! ## A358761.P5960587196026737373

`filter[A100959(n+1), A358751(#)]`
-/

namespace A358761.P5960587196026737373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100959 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358751 (f1 j).toNat = 1) n)

end

end A358761.P5960587196026737373

namespace A358761

/-- `filter[A100959(n+1), A358751(#)]` -/
def P5960587196026737373.Spec : Prop :=
  ∀ n, P5960587196026737373.a n = A358761 (n + 1)

end A358761

/-! ## A358761.P7890172462509508774

`filter[A210994(n+1), A358751(#)]`
-/

namespace A358761.P7890172462509508774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210994 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358751 (f1 j).toNat = 1) n)

end

end A358761.P7890172462509508774

namespace A358761

/-- `filter[A210994(n+1), A358751(#)]` -/
def P7890172462509508774.Spec : Prop :=
  ∀ n, P7890172462509508774.a n = A358761 (n + 1)

end A358761

/-! ## A358761.P15023973213950590986

`filter[A246716(n+1), A358751(#)]`
-/

namespace A358761.P15023973213950590986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246716 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358751 (f1 j).toNat = 1) n)

end

end A358761.P15023973213950590986

namespace A358761

/-- `filter[A246716(n+1), A358751(#)]` -/
def P15023973213950590986.Spec : Prop :=
  ∀ n, P15023973213950590986.a n = A358761 (n + 1)

end A358761

/-! ## A358761.P12467681553889196591

`filter[A239289(n+1), A358751(#)]`
-/

namespace A358761.P12467681553889196591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239289 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358751 (f1 j).toNat = 1) n)

end

end A358761.P12467681553889196591

namespace A358761

/-- `filter[A239289(n+1), A358751(#)]` -/
def P12467681553889196591.Spec : Prop :=
  ∀ n, P12467681553889196591.a n = A358761 (n + 1)

end A358761

/-! ## A358761.P14817023815151341280

`filter[A253567(n+1), A358751(#)]`
-/

namespace A358761.P14817023815151341280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253567 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358751 (f1 j).toNat = 1) n)

end

end A358761.P14817023815151341280

namespace A358761

/-- `filter[A253567(n+1), A358751(#)]` -/
def P14817023815151341280.Spec : Prop :=
  ∀ n, P14817023815151341280.a n = A358761 (n + 1)

end A358761

/-! ## A358761.P8538265156200302247

`filter[A069149(n+1), A358751(#)]`
-/

namespace A358761.P8538265156200302247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069149 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358751 (f1 j).toNat = 1) n)

end

end A358761.P8538265156200302247

namespace A358761

/-- `filter[A069149(n+1), A358751(#)]` -/
def P8538265156200302247.Spec : Prop :=
  ∀ n, P8538265156200302247.a n = A358761 (n + 1)

end A358761

/-! ## A358761.P9966495449239655282

`filter[A000037(n+1), A358751(#)]`
-/

namespace A358761.P9966495449239655282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000037 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358751 (f1 j).toNat = 1) n)

end

end A358761.P9966495449239655282

namespace A358761

/-- `filter[A000037(n+1), A358751(#)]` -/
def P9966495449239655282.Spec : Prop :=
  ∀ n, P9966495449239655282.a n = A358761 (n + 1)

end A358761

/-!
# A358762: Numbers k for which A349905(k) == 2 (mod 4), where A349905(k) is the arithmetic derivative applied to the prime shifted k.

The programs for A358762, the canonical program `A358762.P12298338065888311009` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358762 has offset 1).

The definition of A358762 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A358762.P12298338065888311009

`lt[0, A358752(1+n)]+1`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A358762

/-- `lt[0, A358752(1+n)]+1` -/
def P12298338065888311009.Spec : Prop :=
  ∀ n, (P12298338065888311009.a n : ℤ) = A358762 (n + 1)

theorem P12298338065888311009.correct : P12298338065888311009.Spec := by
  intro n
  simp only [A358762, Nat.add_sub_cancel]

end A358762

/-! ## A358762.P13473734778440402784

`eq[1, A358752(n+2)]+2`
-/

namespace A358762.P13473734778440402784
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358752 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A358762.P13473734778440402784

namespace A358762

/-- `eq[1, A358752(n+2)]+2` -/
def P13473734778440402784.Spec : Prop :=
  ∀ n, (P13473734778440402784.a n : ℤ) = A358762 (n + 1)

end A358762

/-! ## A358762.P2021192301653134974

`filter[A344180(n), A358752(#)]`
-/

namespace A358762.P2021192301653134974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358752 (f1 j).toNat = 1) n)

end

end A358762.P2021192301653134974

namespace A358762

/-- `filter[A344180(n), A358752(#)]` -/
def P2021192301653134974.Spec : Prop :=
  ∀ n, P2021192301653134974.a n = A358762 (n + 1)

end A358762

/-! ## A358762.P16128489895464166329

`filter[A305980(n+1), A358752(#)]`
-/

namespace A358762.P16128489895464166329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305980 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358752 (f1 j).toNat = 1) n)

end

end A358762.P16128489895464166329

namespace A358762

/-- `filter[A305980(n+1), A358752(#)]` -/
def P16128489895464166329.Spec : Prop :=
  ∀ n, P16128489895464166329.a n = A358762 (n + 1)

end A358762

/-! ## A358762.P5723318686007046217

`eq[1, A358750(4*(n+1))]+1`
-/

namespace A358762.P5723318686007046217
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358750 (4 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A358762.P5723318686007046217

namespace A358762

/-- `eq[1, A358750(4*(n+1))]+1` -/
def P5723318686007046217.Spec : Prop :=
  ∀ n, (P5723318686007046217.a n : ℤ) = A358762 (n + 1)

end A358762

/-! ## A358762.P11902663070958937119

`filter[A028260(n+1), A358752(#)]`
-/

namespace A358762.P11902663070958937119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028260 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358752 (f1 j).toNat = 1) n)

end

end A358762.P11902663070958937119

namespace A358762

/-- `filter[A028260(n+1), A358752(#)]` -/
def P11902663070958937119.Spec : Prop :=
  ∀ n, P11902663070958937119.a n = A358762 (n + 1)

end A358762

/-! ## A358762.P6514323109120834201

`filter[A002808(n+1), A358752(#)]`
-/

namespace A358762.P6514323109120834201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358752 (f1 j).toNat = 1) n)

end

end A358762.P6514323109120834201

namespace A358762

/-- `filter[A002808(n+1), A358752(#)]` -/
def P6514323109120834201.Spec : Prop :=
  ∀ n, P6514323109120834201.a n = A358762 (n + 1)

end A358762

/-! ## A358762.P13558114880671114019

`filter[A018252(n+1), A358752(#)]`
-/

namespace A358762.P13558114880671114019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358752 (f1 j).toNat = 1) n)

end

end A358762.P13558114880671114019

namespace A358762

/-- `filter[A018252(n+1), A358752(#)]` -/
def P13558114880671114019.Spec : Prop :=
  ∀ n, P13558114880671114019.a n = A358762 (n + 1)

end A358762

/-! ## A358762.P18321224149711383863

`filter[A141468(n+2), A358752(#)]`
-/

namespace A358762.P18321224149711383863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358752 (f1 j).toNat = 1) n)

end

end A358762.P18321224149711383863

namespace A358762

/-- `filter[A141468(n+2), A358752(#)]` -/
def P18321224149711383863.Spec : Prop :=
  ∀ n, P18321224149711383863.a n = A358762 (n + 1)

end A358762

/-! ## A358762.P5735084899875508809

`filter[A347450(n+1), A358752(#)]`
-/

namespace A358762.P5735084899875508809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347450 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358752 (f1 j).toNat = 1) n)

end

end A358762.P5735084899875508809

namespace A358762

/-- `filter[A347450(n+1), A358752(#)]` -/
def P5735084899875508809.Spec : Prop :=
  ∀ n, P5735084899875508809.a n = A358762 (n + 1)

end A358762

/-! ## A358762.P15403634476281083452

`filter[A222307(2*n+1), A358752(#)]`
-/

namespace A358762.P15403634476281083452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222307 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358752 (f1 j).toNat = 1) n)

end

end A358762.P15403634476281083452

namespace A358762

/-- `filter[A222307(2*n+1), A358752(#)]` -/
def P15403634476281083452.Spec : Prop :=
  ∀ n, P15403634476281083452.a n = A358762 (n + 1)

end A358762

/-! ## A358762.P5183013069786404460

`lt[A358750(n+1), A353555(4*(n+1))]+1`
-/

namespace A358762.P5183013069786404460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358750 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353555 (4 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A358762.P5183013069786404460

namespace A358762

/-- `lt[A358750(n+1), A353555(4*(n+1))]+1` -/
def P5183013069786404460.Spec : Prop :=
  ∀ n, (P5183013069786404460.a n : ℤ) = A358762 (n + 1)

end A358762

/-! ## A358762.P11164439363813930970

`filter[A174891(n+1), A358752(#)]`
-/

namespace A358762.P11164439363813930970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174891 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358752 (f1 j).toNat = 1) n)

end

end A358762.P11164439363813930970

namespace A358762

/-- `filter[A174891(n+1), A358752(#)]` -/
def P11164439363813930970.Spec : Prop :=
  ∀ n, P11164439363813930970.a n = A358762 (n + 1)

end A358762

/-! ## A358762.P10529183575628058893

`filter[A239289(n+1), A358752(#)]`
-/

namespace A358762.P10529183575628058893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239289 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358752 (f1 j).toNat = 1) n)

end

end A358762.P10529183575628058893

namespace A358762

/-- `filter[A239289(n+1), A358752(#)]` -/
def P10529183575628058893.Spec : Prop :=
  ∀ n, P10529183575628058893.a n = A358762 (n + 1)

end A358762

/-! ## A358762.P3391113851864431773

`∩[A028260(n+1), comp[A358760(n+1)]]`
-/

namespace A358762.P3391113851864431773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028260 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358760 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A358762.P3391113851864431773

namespace A358762

/-- `∩[A028260(n+1), comp[A358760(n+1)]]` -/
def P3391113851864431773.Spec : Prop :=
  ∀ n, (P3391113851864431773.a n : ℤ) = A358762 (n + 1)

end A358762

/-! ## A358762.P5412355519527887868

`filter[A233182(n+1), A358752(#)]`
-/

namespace A358762.P5412355519527887868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233182 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358752 (f1 j).toNat = 1) n)

end

end A358762.P5412355519527887868

namespace A358762

/-- `filter[A233182(n+1), A358752(#)]` -/
def P5412355519527887868.Spec : Prop :=
  ∀ n, P5412355519527887868.a n = A358762 (n + 1)

end A358762

/-! ## A358762.P13792909094275539903

`filter[A065090(n+1), A358752(#)]`
-/

namespace A358762.P13792909094275539903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358752 (f1 j).toNat = 1) n)

end

end A358762.P13792909094275539903

namespace A358762

/-- `filter[A065090(n+1), A358752(#)]` -/
def P13792909094275539903.Spec : Prop :=
  ∀ n, P13792909094275539903.a n = A358762 (n + 1)

end A358762

/-! ## A358762.P7449297017158461420

`filter[A171581(n+1), A358752(#)]`
-/

namespace A358762.P7449297017158461420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171581 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358752 (f1 j).toNat = 1) n)

end

end A358762.P7449297017158461420

namespace A358762

/-- `filter[A171581(n+1), A358752(#)]` -/
def P7449297017158461420.Spec : Prop :=
  ∀ n, P7449297017158461420.a n = A358762 (n + 1)

end A358762

/-! ## A358762.P768128504369775263

`filter[A173905(n+2), A358752(#)]`
-/

namespace A358762.P768128504369775263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173905 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358752 (f1 j).toNat = 1) n)

end

end A358762.P768128504369775263

namespace A358762

/-- `filter[A173905(n+2), A358752(#)]` -/
def P768128504369775263.Spec : Prop :=
  ∀ n, P768128504369775263.a n = A358762 (n + 1)

end A358762

/-! ## A358762.P1934717238179545318

`filter[A338924(n+1), A358752(#)]`
-/

namespace A358762.P1934717238179545318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338924 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358752 (f1 j).toNat = 1) n)

end

end A358762.P1934717238179545318

namespace A358762

/-- `filter[A338924(n+1), A358752(#)]` -/
def P1934717238179545318.Spec : Prop :=
  ∀ n, P1934717238179545318.a n = A358762 (n + 1)

end A358762

/-!
# A358763: Numbers k for which bigomega(k) == 3 (mod 4).

The programs for A358763, the canonical program `A358763.P9425270982903074007` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358763 has offset 1).

The definition of A358763 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A358763.P9425270982903074007

`lt[0, A358753(n+1)]+1`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A358763

/-- `lt[0, A358753(n+1)]+1` -/
def P9425270982903074007.Spec : Prop :=
  ∀ n, (P9425270982903074007.a n : ℤ) = A358763 (n + 1)

theorem P9425270982903074007.correct : P9425270982903074007.Spec := by
  intro n
  simp only [A358763, Nat.add_sub_cancel]

end A358763

/-! ## A358763.P4800410936118991562

`eq[1, A358753(1+n)]+1`
-/

namespace A358763.P4800410936118991562
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358753 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A358763.P4800410936118991562

namespace A358763

/-- `eq[1, A358753(1+n)]+1` -/
def P4800410936118991562.Spec : Prop :=
  ∀ n, (P4800410936118991562.a n : ℤ) = A358763 (n + 1)

end A358763

/-! ## A358763.P3670823308121547650

`lt[2, A001222(n+1)%4]+1`
-/

namespace A358763.P3670823308121547650
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001222 (n + 1)) 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A358763.P3670823308121547650

namespace A358763

/-- `lt[2, A001222(n+1)%4]+1` -/
def P3670823308121547650.Spec : Prop :=
  ∀ n, (P3670823308121547650.a n : ℤ) = A358763 (n + 1)

end A358763

/-! ## A358763.P16591771581407781483

`eq[3, A001222(1+n)%4]+1`
-/

namespace A358763.P16591771581407781483
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001222 (1 + n)) 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A358763.P16591771581407781483

namespace A358763

/-- `eq[3, A001222(1+n)%4]+1` -/
def P16591771581407781483.Spec : Prop :=
  ∀ n, (P16591771581407781483.a n : ℤ) = A358763 (n + 1)

end A358763

/-! ## A358763.P10241772104086530779

`filter[A344180(n), A358753(#)]`
-/

namespace A358763.P10241772104086530779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358753 (f1 j).toNat = 1) n)

end

end A358763.P10241772104086530779

namespace A358763

/-- `filter[A344180(n), A358753(#)]` -/
def P10241772104086530779.Spec : Prop :=
  ∀ n, P10241772104086530779.a n = A358763 (n + 1)

end A358763

/-! ## A358763.P11547422155699034152

`eq[4, gcd(4, A001222(3*(n+1)))]+1`
-/

namespace A358763.P11547422155699034152
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 4 (A001222 (3 * (n + 1)))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A358763.P11547422155699034152

namespace A358763

/-- `eq[4, gcd(4, A001222(3*(n+1)))]+1` -/
def P11547422155699034152.Spec : Prop :=
  ∀ n, (P11547422155699034152.a n : ℤ) = A358763 (n + 1)

end A358763

/-! ## A358763.P17201121498691967777

`filter[A046339(n+1), A358753(#)]`
-/

namespace A358763.P17201121498691967777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046339 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358753 (f1 j).toNat = 1) n)

end

end A358763.P17201121498691967777

namespace A358763

/-- `filter[A046339(n+1), A358753(#)]` -/
def P17201121498691967777.Spec : Prop :=
  ∀ n, P17201121498691967777.a n = A358763 (n + 1)

end A358763

/-! ## A358763.P4528111808412711907

`filter[A002808(n+1), A358753(#)]`
-/

namespace A358763.P4528111808412711907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358753 (f1 j).toNat = 1) n)

end

end A358763.P4528111808412711907

namespace A358763

/-- `filter[A002808(n+1), A358753(#)]` -/
def P4528111808412711907.Spec : Prop :=
  ∀ n, P4528111808412711907.a n = A358763 (n + 1)

end A358763

/-! ## A358763.P11534157082201080882

`filter[A018252(n+1), A358753(#)]`
-/

namespace A358763.P11534157082201080882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358753 (f1 j).toNat = 1) n)

end

end A358763.P11534157082201080882

namespace A358763

/-- `filter[A018252(n+1), A358753(#)]` -/
def P11534157082201080882.Spec : Prop :=
  ∀ n, P11534157082201080882.a n = A358763 (n + 1)

end A358763

/-! ## A358763.P10466718448248940816

`filter[A026422(n+1), A358753(#)]`
-/

namespace A358763.P10466718448248940816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026422 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358753 (f1 j).toNat = 1) n)

end

end A358763.P10466718448248940816

namespace A358763

/-- `filter[A026422(n+1), A358753(#)]` -/
def P10466718448248940816.Spec : Prop :=
  ∀ n, P10466718448248940816.a n = A358763 (n + 1)

end A358763

/-! ## A358763.P12005668234245915988

`filter[A026424(n+1), A358753(#)]`
-/

namespace A358763.P12005668234245915988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026424 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358753 (f1 j).toNat = 1) n)

end

end A358763.P12005668234245915988

namespace A358763

/-- `filter[A026424(n+1), A358753(#)]` -/
def P12005668234245915988.Spec : Prop :=
  ∀ n, P12005668234245915988.a n = A358763 (n + 1)

end A358763

/-! ## A358763.P1286970616150252210

`filter[A359766(n+3), A358753(#)]`
-/

namespace A358763.P1286970616150252210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359766 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358753 (f1 j).toNat = 1) n)

end

end A358763.P1286970616150252210

namespace A358763

/-- `filter[A359766(n+3), A358753(#)]` -/
def P1286970616150252210.Spec : Prop :=
  ∀ n, P1286970616150252210.a n = A358763 (n + 1)

end A358763

/-! ## A358763.P1850277159767292239

`filter[A033942(n+1), A358753(#)]`
-/

namespace A358763.P1850277159767292239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358753 (f1 j).toNat = 1) n)

end

end A358763.P1850277159767292239

namespace A358763

/-- `filter[A033942(n+1), A358753(#)]` -/
def P1850277159767292239.Spec : Prop :=
  ∀ n, P1850277159767292239.a n = A358763 (n + 1)

end A358763

/-! ## A358763.P8060986508405738798

`filter[A111087(n+1), A358753(#)]`
-/

namespace A358763.P8060986508405738798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111087 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358753 (f1 j).toNat = 1) n)

end

end A358763.P8060986508405738798

namespace A358763

/-- `filter[A111087(n+1), A358753(#)]` -/
def P8060986508405738798.Spec : Prop :=
  ∀ n, P8060986508405738798.a n = A358763 (n + 1)

end A358763

/-! ## A358763.P15286162141411953847

`filter[A289553(n+1), A358753(#)]`
-/

namespace A358763.P15286162141411953847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289553 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358753 (f1 j).toNat = 1) n)

end

end A358763.P15286162141411953847

namespace A358763

/-- `filter[A289553(n+1), A358753(#)]` -/
def P15286162141411953847.Spec : Prop :=
  ∀ n, P15286162141411953847.a n = A358763 (n + 1)

end A358763

/-! ## A358763.P13848322348011434260

`filter[A063989(n+1), A358753(#)]`
-/

namespace A358763.P13848322348011434260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063989 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358753 (f1 j).toNat = 1) n)

end

end A358763.P13848322348011434260

namespace A358763

/-- `filter[A063989(n+1), A358753(#)]` -/
def P13848322348011434260.Spec : Prop :=
  ∀ n, P13848322348011434260.a n = A358763 (n + 1)

end A358763

/-! ## A358763.P9031307168717499836

`filter[A100959(n+1), A358753(#)]`
-/

namespace A358763.P9031307168717499836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100959 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358753 (f1 j).toNat = 1) n)

end

end A358763.P9031307168717499836

namespace A358763

/-- `filter[A100959(n+1), A358753(#)]` -/
def P9031307168717499836.Spec : Prop :=
  ∀ n, P9031307168717499836.a n = A358763 (n + 1)

end A358763

/-! ## A358763.P13227740150383583796

`filter[A028261(n+1), A358753(#)]`
-/

namespace A358763.P13227740150383583796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028261 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358753 (f1 j).toNat = 1) n)

end

end A358763.P13227740150383583796

namespace A358763

/-- `filter[A028261(n+1), A358753(#)]` -/
def P13227740150383583796.Spec : Prop :=
  ∀ n, P13227740150383583796.a n = A358763 (n + 1)

end A358763

/-! ## A358763.P14822392431660192312

`filter[A139118(n+1), A358753(#)]`
-/

namespace A358763.P14822392431660192312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139118 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358753 (f1 j).toNat = 1) n)

end

end A358763.P14822392431660192312

namespace A358763

/-- `filter[A139118(n+1), A358753(#)]` -/
def P14822392431660192312.Spec : Prop :=
  ∀ n, P14822392431660192312.a n = A358763 (n + 1)

end A358763

/-! ## A358763.P626672673889026739

`filter[A268388(n+1), A358753(#)]`
-/

namespace A358763.P626672673889026739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268388 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358753 (f1 j).toNat = 1) n)

end

end A358763.P626672673889026739

namespace A358763

/-- `filter[A268388(n+1), A358753(#)]` -/
def P626672673889026739.Spec : Prop :=
  ∀ n, P626672673889026739.a n = A358763 (n + 1)

end A358763

/-!
# A358764: Largest difference between consecutive divisors of A276086(n), where A276086 is the primorial base exp-function.

The programs for A358764, the canonical program `A358764.P15713081182403681202` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358764 has offset 0).

The definition of A358764 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358764.P15713081182403681202

`A276086(n)-A324895(n)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A358764

/-- `A276086(n)-A324895(n)` -/
def P15713081182403681202.Spec : Prop :=
  ∀ n, P15713081182403681202.a n = A358764 n

theorem P15713081182403681202.correct : P15713081182403681202.Spec := by
  intro n
  simp only [A358764]

end A358764

/-! ## A358764.P17307730225200935361

`A060681(A276086(n))`
-/

namespace A358764.P17307730225200935361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060681 (A276086 n).toNat

end

end A358764.P17307730225200935361

namespace A358764

/-- `A060681(A276086(n))` -/
def P17307730225200935361.Spec : Prop :=
  ∀ n, P17307730225200935361.a n = A358764 n

end A358764

/-! ## A358764.P4406990823135845876

`A351225(n)+n-A324895(n)`
-/

namespace A358764.P4406990823135845876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351225 n + (n : ℤ) - A324895 n

end

end A358764.P4406990823135845876

namespace A358764

/-- `A351225(n)+n-A324895(n)` -/
def P4406990823135845876.Spec : Prop :=
  ∀ n, P4406990823135845876.a n = A358764 n

/-- Found by the tactic `unfold_references`. -/
theorem P4406990823135845876.correct : P4406990823135845876.Spec := by
  intro n
  simp only [A358764, Nat.add_sub_cancel, A358764.P4406990823135845876.a, A358764.P15713081182403681202.a, A276086, A276086.P2628529171982043184.a, A324895, A324895.P9303604441609195856.a, A351225, A351225.P10708990294611385540.a, A002110, A002110.P13704446489392701398.a, A032742, A032742.P14489579072839730134.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A358764

/-! ## A358764.P6445716817542109692

`A373849(n)+A003415(n)-A324895(n)`
-/

namespace A358764.P6445716817542109692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373849 n + A003415 n - A324895 n

end

end A358764.P6445716817542109692

namespace A358764

/-- `A373849(n)+A003415(n)-A324895(n)` -/
def P6445716817542109692.Spec : Prop :=
  ∀ n, P6445716817542109692.a n = A358764 n

/-- Found by the tactic `unfold_references`. -/
theorem P6445716817542109692.correct : P6445716817542109692.Spec := by
  intro n
  simp only [A358764, Nat.add_sub_cancel, A358764.P6445716817542109692.a, A358764.P15713081182403681202.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A276086, A276086.P2628529171982043184.a, A324895, A324895.P9303604441609195856.a, A373849, A373849.P17528066615720663613.a, A002110, A002110.P13704446489392701398.a, A032742, A032742.P14489579072839730134.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A349394, A349394.P210516795435731064.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A003557, A003557.P6364735403900941810.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A358764

/-! ## A358764.P5719471916130708020

`A328843(n)+A328844(n)-A324895(n)`
-/

namespace A358764.P5719471916130708020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328843 n + A328844 n - A324895 n

end

end A358764.P5719471916130708020

namespace A358764

/-- `A328843(n)+A328844(n)-A324895(n)` -/
def P5719471916130708020.Spec : Prop :=
  ∀ n, P5719471916130708020.a n = A358764 n

end A358764

/-! ## A358764.P256301424778357901

`A327860(n)-A342016(n)-A324895(n)`
-/

namespace A358764.P256301424778357901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327860 n - A342016 n - A324895 n

end

end A358764.P256301424778357901

namespace A358764

/-- `A327860(n)-A342016(n)-A324895(n)` -/
def P256301424778357901.Spec : Prop :=
  ∀ n, P256301424778357901.a n = A358764 n

/-- Found by the tactic `unfold_references`. -/
theorem P256301424778357901.correct : P256301424778357901.Spec := by
  intro n
  simp only [A358764, Nat.add_sub_cancel, A358764.P256301424778357901.a, A358764.P15713081182403681202.a, A276086, A276086.P2628529171982043184.a, A324895, A324895.P9303604441609195856.a, A327860, A327860.P17353592019895401045.a, A342016, A342016.P8270086867659533894.a, A002110, A002110.P13704446489392701398.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A032742, A032742.P14489579072839730134.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A257993, A257993.P18260690725132556195.a, A349394, A349394.P210516795435731064.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A358764

/-! ## A358764.P12030512583975519152

`A348949(n)-A348950(n)-A324895(n)`
-/

namespace A358764.P12030512583975519152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348949 n - A348950 n - A324895 n

end

end A358764.P12030512583975519152

namespace A358764

/-- `A348949(n)-A348950(n)-A324895(n)` -/
def P12030512583975519152.Spec : Prop :=
  ∀ n, P12030512583975519152.a n = A358764 n

end A358764

/-! ## A358764.P10047338388309250784

`lcm(A324895(n), A351251(n))-A324895(n)`
-/

namespace A358764.P10047338388309250784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A324895 n) (A351251 n) : ℤ) - A324895 n

end

end A358764.P10047338388309250784

namespace A358764

/-- `lcm(A324895(n), A351251(n))-A324895(n)` -/
def P10047338388309250784.Spec : Prop :=
  ∀ n, P10047338388309250784.a n = A358764 n

end A358764

/-! ## A358764.P494004000657301602

`A168036(n)+A373849(n)+n-A324895(n)`
-/

namespace A358764.P494004000657301602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168036 n + (A373849 n + (n : ℤ)) - A324895 n

end

end A358764.P494004000657301602

namespace A358764

/-- `A168036(n)+A373849(n)+n-A324895(n)` -/
def P494004000657301602.Spec : Prop :=
  ∀ n, P494004000657301602.a n = A358764 n

/-- Found by the tactic `unfold_references`. -/
theorem P494004000657301602.correct : P494004000657301602.Spec := by
  intro n
  simp only [A358764, Nat.add_sub_cancel, A358764.P494004000657301602.a, A358764.P15713081182403681202.a, A168036, A168036.P2098310487666722677.a, A276086, A276086.P2628529171982043184.a, A324895, A324895.P9303604441609195856.a, A373849, A373849.P17528066615720663613.a, A002110, A002110.P13704446489392701398.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A032742, A032742.P14489579072839730134.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A257993, A257993.P18260690725132556195.a, A349394, A349394.P210516795435731064.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A358764

/-! ## A358764.P18329168688885416423

`A276086(n)-A276086(A276151(n+1-ceil(n/(n+1))))`
-/

namespace A358764.P18329168688885416423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 n - A276086 (A276151 ((n + 1 : ℤ) - ⌈(n : ℚ) / (n + 1 : ℚ)⌉).toNat).toNat

end

end A358764.P18329168688885416423

namespace A358764

/-- `A276086(n)-A276086(A276151(n+1-ceil(n/(n+1))))` -/
def P18329168688885416423.Spec : Prop :=
  ∀ n, P18329168688885416423.a n = A358764 n

end A358764

/-! ## A358764.P1188445827204370427

`A276086(n)-A276086(n)/A020639(A328571(n))`
-/

namespace A358764.P1188445827204370427
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276086 n : ℚ) - (A276086 n : ℚ) / (A020639 (A328571 n).toNat : ℚ)

end

end A358764.P1188445827204370427

namespace A358764

/-- `A276086(n)-A276086(n)/A020639(A328571(n))` -/
def P1188445827204370427.Spec : Prop :=
  ∀ n, P1188445827204370427.a n = (A358764 n : ℚ)

end A358764

/-! ## A358764.P2948817775348205172

`A346101(A289234(n))-A324895(n)`
-/

namespace A358764.P2948817775348205172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346101 (A289234 n).toNat - A324895 n

end

end A358764.P2948817775348205172

namespace A358764

/-- `A346101(A289234(n))-A324895(n)` -/
def P2948817775348205172.Spec : Prop :=
  ∀ n, P2948817775348205172.a n = A358764 n

end A358764

/-! ## A358764.P5290329445494035082

`A328476(n)+A328580(n)-A324895(n)`
-/

namespace A358764.P5290329445494035082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328476 n + A328580 n - A324895 n

end

end A358764.P5290329445494035082

namespace A358764

/-- `A328476(n)+A328580(n)-A324895(n)` -/
def P5290329445494035082.Spec : Prop :=
  ∀ n, P5290329445494035082.a n = A358764 n

end A358764

/-! ## A358764.P14649732537834805248

`A328475(n)*A328580(n)-A324895(n)`
-/

namespace A358764.P14649732537834805248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328475 n * A328580 n - A324895 n

end

end A358764.P14649732537834805248

namespace A358764

/-- `A328475(n)*A328580(n)-A324895(n)` -/
def P14649732537834805248.Spec : Prop :=
  ∀ n, P14649732537834805248.a n = A358764 n

end A358764

/-! ## A358764.P9426641935589551494

`A276086(n)-A276086(A324351(2*n²))`
-/

namespace A358764.P9426641935589551494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 n - A276086 (A324351 (2 * n ^ 2)).toNat

end

end A358764.P9426641935589551494

namespace A358764

/-- `A276086(n)-A276086(A324351(2*n²))` -/
def P9426641935589551494.Spec : Prop :=
  ∀ n, P9426641935589551494.a n = A358764 n

end A358764

/-!
# A358765: a(n) = A003415(n)*A276086(n) mod 60, where A003415 is the arithmetic derivative and A276086 is the primorial base exp-function.

The programs for A358765, the canonical program `A358765.P482776091523711210` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358765 has offset 0).

The definition of A358765 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358765.P482776091523711210

`A358669(n)%60`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A358765

/-- `A358669(n)%60` -/
def P482776091523711210.Spec : Prop :=
  ∀ n, P482776091523711210.a n = A358765 n

theorem P482776091523711210.correct : P482776091523711210.Spec := by
  intro n
  simp only [A358765]

end A358765

/-! ## A358765.P250912218649108191

`(A003415(n)*A276086(n))%60`
-/

namespace A358765.P250912218649108191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003415 n * A276086 n) 60

end

end A358765.P250912218649108191

namespace A358765

/-- `(A003415(n)*A276086(n))%60` -/
def P250912218649108191.Spec : Prop :=
  ∀ n, P250912218649108191.a n = A358765 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P250912218649108191.correct : P250912218649108191.Spec := by
  sequence_tactic Tactics.offset_window_closers [A358765] [A358765.P250912218649108191.a, A358765.P482776091523711210.a] []

end A358765

/-!
# A358766: a(n) = lambda(sigma(n)), where lambda is Liouville's lambda, and sigma is the sum of divisors function.

The programs for A358766, the canonical program `A358766.P6506097886501819477` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358766 has offset 1).

The definition of A358766 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358766.P6506097886501819477

`(-1)^A058063(n+1)`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A358766

/-- `(-1)^A058063(n+1)` -/
def P6506097886501819477.Spec : Prop :=
  ∀ n, P6506097886501819477.a n = (A358766 (n + 1) : ℚ)

end A358766

/-! ## A358766.P12947152584762226846

`(-1)^A001222(A000203(n+1))`
-/

namespace A358766.P12947152584762226846
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A001222 (A000203 (n + 1)).toNat : ℤ)

end

end A358766.P12947152584762226846

namespace A358766

/-- `(-1)^A001222(A000203(n+1))` -/
def P12947152584762226846.Spec : Prop :=
  ∀ n, P12947152584762226846.a n = (A358766 (n + 1) : ℚ)

end A358766

/-! ## A358766.P8193653330489265684

`A008836(n+1)/A359166(n+1)`
-/

namespace A358766.P8193653330489265684
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008836 (n + 1) : ℚ) / (A359166 (n + 1) : ℚ)

end

end A358766.P8193653330489265684

namespace A358766

/-- `A008836(n+1)/A359166(n+1)` -/
def P8193653330489265684.Spec : Prop :=
  ∀ n, P8193653330489265684.a n = (A358766 (n + 1) : ℚ)

end A358766

/-! ## A358766.P13332731124192778269

`A008836(A000203(n+1))`
-/

namespace A358766.P13332731124192778269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (A000203 (n + 1)).toNat

end

end A358766.P13332731124192778269

namespace A358766

/-- `A008836(A000203(n+1))` -/
def P13332731124192778269.Spec : Prop :=
  ∀ n, P13332731124192778269.a n = A358766 (n + 1)

end A358766

/-! ## A358766.P9308208143192424250

`(-1)^∑{e}[∑{d}[n+1, #], #]`
-/

namespace A358766.P9308208143192424250
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)

end

end A358766.P9308208143192424250

namespace A358766

/-- `(-1)^∑{e}[∑{d}[n+1, #], #]` -/
def P9308208143192424250.Spec : Prop :=
  ∀ n, P9308208143192424250.a n = A358766 (n + 1)

end A358766

/-! ## A358766.P11037901998998418956

`∏{e}[∑{d}[n+1, #], (-1)^#]`
-/

namespace A358766.P11037901998998418956
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (-1) ^ Nat.factorization (f1 n) p

end

end A358766.P11037901998998418956

namespace A358766

/-- `∏{e}[∑{d}[n+1, #], (-1)^#]` -/
def P11037901998998418956.Spec : Prop :=
  ∀ n, P11037901998998418956.a n = A358766 (n + 1)

end A358766

/-! ## A358766.P17537102777260362287

`1-2*A353810(n+1)`
-/

namespace A358766.P17537102777260362287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - 2 * A353810 (n + 1)

end

end A358766.P17537102777260362287

namespace A358766

/-- `1-2*A353810(n+1)` -/
def P17537102777260362287.Spec : Prop :=
  ∀ n, P17537102777260362287.a n = A358766 (n + 1)

end A358766

/-! ## A358766.P15344267841696589252

`(-1)^A001222(∑{d}[n+1, #])`
-/

namespace A358766.P15344267841696589252
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A001222 (∑ d ∈ Nat.divisors (f1 n), d) : ℤ)

end

end A358766.P15344267841696589252

namespace A358766

/-- `(-1)^A001222(∑{d}[n+1, #])` -/
def P15344267841696589252.Spec : Prop :=
  ∀ n, P15344267841696589252.a n = (A358766 (n + 1) : ℚ)

end A358766

/-! ## A358766.P3217860739414229333

`A008683(A355928(n+1))`
-/

namespace A358766.P3217860739414229333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A355928 (n + 1)).toNat

end

end A358766.P3217860739414229333

namespace A358766

/-- `A008683(A355928(n+1))` -/
def P3217860739414229333.Spec : Prop :=
  ∀ n, P3217860739414229333.a n = A358766 (n + 1)

end A358766

/-! ## A358766.P3659244051470537554

`A008836(n+1)*A359166(n+1)`
-/

namespace A358766.P3659244051470537554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (n + 1) * A359166 (n + 1)

end

end A358766.P3659244051470537554

namespace A358766

/-- `A008836(n+1)*A359166(n+1)` -/
def P3659244051470537554.Spec : Prop :=
  ∀ n, P3659244051470537554.a n = A358766 (n + 1)

end A358766

/-! ## A358766.P17737331416108576064

`A008836(∑{d}[n+1, #])`
-/

namespace A358766.P17737331416108576064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (∑ d ∈ Nat.divisors (f1 n), d)

end

end A358766.P17737331416108576064

namespace A358766

/-- `A008836(∑{d}[n+1, #])` -/
def P17737331416108576064.Spec : Prop :=
  ∀ n, P17737331416108576064.a n = A358766 (n + 1)

end A358766

/-! ## A358766.P14000575387336700736

`∑{d}[A000203(n+1), A158522(#)]`
-/

namespace A358766.P14000575387336700736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A158522 d

end

end A358766.P14000575387336700736

namespace A358766

/-- `∑{d}[A000203(n+1), A158522(#)]` -/
def P14000575387336700736.Spec : Prop :=
  ∀ n, P14000575387336700736.a n = A358766 (n + 1)

end A358766

/-! ## A358766.P5945263153759779170

`∑{d}[A000203(n+1), A298473(#)/#]`
-/

namespace A358766.P5945263153759779170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, (A298473 d : ℚ) / (d : ℚ)

end

end A358766.P5945263153759779170

namespace A358766

/-- `∑{d}[A000203(n+1), A298473(#)/#]` -/
def P5945263153759779170.Spec : Prop :=
  ∀ n, P5945263153759779170.a n = (A358766 (n + 1) : ℚ)

end A358766

/-! ## A358766.P11171484975065428279

`A355684(A072861(n+1))`
-/

namespace A358766.P11171484975065428279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355684 (A072861 (n + 1)).toNat

end

end A358766.P11171484975065428279

namespace A358766

/-- `A355684(A072861(n+1))` -/
def P11171484975065428279.Spec : Prop :=
  ∀ n, P11171484975065428279.a n = A358766 (n + 1)

end A358766

/-!
# A358767: Numbers k with an even number of prime factors (when counted with multiplicity) in sigma(k), the sum of divisors of k.

The programs for A358767, the canonical program `A358767.P14208319435389151845` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358767 has offset 1).

The definition of A358767 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A358767.P10475963369687004296

`eq[0, A353810(1+n)]+1`
-/

namespace A358767.P10475963369687004296
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353810 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A358767.P10475963369687004296

namespace A358767

/-- `eq[0, A353810(1+n)]+1` -/
def P10475963369687004296.Spec : Prop :=
  ∀ n, (P10475963369687004296.a n : ℤ) = A358767 (n + 1)

end A358767

/-! ## A358767.P14208319435389151845

`lt[0, A358766(n+1)]+1`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A358767

/-- `lt[0, A358766(n+1)]+1` -/
def P14208319435389151845.Spec : Prop :=
  ∀ n, (P14208319435389151845.a n : ℤ) = A358767 (n + 1)

theorem P14208319435389151845.correct : P14208319435389151845.Spec := by
  intro n
  simp only [A358767, Nat.add_sub_cancel]

end A358767

/-! ## A358767.P17202958276890010278

`lt[A353810(n+1), 1]+1`
-/

namespace A358767.P17202958276890010278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353810 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A358767.P17202958276890010278

namespace A358767

/-- `lt[A353810(n+1), 1]+1` -/
def P17202958276890010278.Spec : Prop :=
  ∀ n, (P17202958276890010278.a n : ℤ) = A358767 (n + 1)

end A358767

/-! ## A358767.P3180970730747912174

`eq[1, A358766(lcm(n, a(n-1)))]` with `a(0)=3`
-/

namespace A358767.P3180970730747912174
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f2 =>
  A358766 (Int.lcm (n : ℤ) (f2 (n - 1)))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A358767.P3180970730747912174

namespace A358767

/-- `eq[1, A358766(lcm(n, a(n-1)))]` -/
def P3180970730747912174.Spec : Prop :=
  ∀ n, (P3180970730747912174.a n : ℤ) = A358767 (n + 1)

end A358767

/-! ## A358767.P8472180250561676122

`comp[A358768(n+1)-1]+1`
-/

namespace A358767.P8472180250561676122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358768 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A358767.P8472180250561676122

namespace A358767

/-- `comp[A358768(n+1)-1]+1` -/
def P8472180250561676122.Spec : Prop :=
  ∀ n, (P8472180250561676122.a n : ℤ) = A358767 (n + 1)

end A358767

/-! ## A358767.P408859909571814445

`lt[A058063(abs(1-n)+1)%2, 1]`
-/

namespace A358767.P408859909571814445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A058063 (|1 - (n : ℤ)| + 1).toNat) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A358767.P408859909571814445

namespace A358767

/-- `lt[A058063(abs(1-n)+1)%2, 1]` -/
def P408859909571814445.Spec : Prop :=
  ∀ n, (P408859909571814445.a n : ℤ) = A358767 (n + 1)

end A358767

/-! ## A358767.P8153025401400453541

`eq[1, A065043(A239050(n+1)/4)]+1`
-/

namespace A358767.P8153025401400453541
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065043 (SequenceMachineLib.roundAway ((A239050 (n + 1) : ℚ) / 4)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A358767.P8153025401400453541

namespace A358767

/-- `eq[1, A065043(A239050(n+1)/4)]+1` -/
def P8153025401400453541.Spec : Prop :=
  ∀ n, (P8153025401400453541.a n : ℤ) = A358767 (n + 1)

end A358767

/-! ## A358767.P8177578837149114629

`eq[1, A065043(A319527(n+1)/7)]+1`
-/

namespace A358767.P8177578837149114629
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065043 (SequenceMachineLib.roundAway ((A319527 (n + 1) : ℚ) / 7)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A358767.P8177578837149114629

namespace A358767

/-- `eq[1, A065043(A319527(n+1)/7)]+1` -/
def P8177578837149114629.Spec : Prop :=
  ∀ n, (P8177578837149114629.a n : ℤ) = A358767 (n + 1)

end A358767

/-! ## A358767.P5263807961616231995

`eq[1, A008836(A276528(n+1))]+1`
-/

namespace A358767.P5263807961616231995
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (A276528 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A358767.P5263807961616231995

namespace A358767

/-- `eq[1, A008836(A276528(n+1))]+1` -/
def P5263807961616231995.Spec : Prop :=
  ∀ n, (P5263807961616231995.a n : ℤ) = A358767 (n + 1)

end A358767

/-! ## A358767.P16960460747105533854

`record[(n+1)*A008836(∑{d}[n+1, #])]`
-/

namespace A358767.P16960460747105533854
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A008836 (∑ d ∈ Nat.divisors (f2 n), d)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A358767.P16960460747105533854

namespace A358767

/-- `record[(n+1)*A008836(∑{d}[n+1, #])]` -/
def P16960460747105533854.Spec : Prop :=
  ∀ n, P16960460747105533854.a n = A358767 (n + 1)

end A358767

/-! ## A358767.P5997584436537193825

`eq[1, A008836(A000203(n+1))]+1`
-/

namespace A358767.P5997584436537193825
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (A000203 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A358767.P5997584436537193825

namespace A358767

/-- `eq[1, A008836(A000203(n+1))]+1` -/
def P5997584436537193825.Spec : Prop :=
  ∀ n, (P5997584436537193825.a n : ℤ) = A358767 (n + 1)

end A358767

/-! ## A358767.P9166029476276947170

`lt[A307428(5*∑{d}[n+1, #]), 1]+1`
-/

namespace A358767.P9166029476276947170
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307428 (5 * (∑ d ∈ Nat.divisors (f2 n), d))

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n + 1

end

end A358767.P9166029476276947170

namespace A358767

/-- `lt[A307428(5*∑{d}[n+1, #]), 1]+1` -/
def P9166029476276947170.Spec : Prop :=
  ∀ n, (P9166029476276947170.a n : ℤ) = A358767 (n + 1)

end A358767

/-!
# A358768: Numbers k with an odd number of prime factors (when counted with multiplicity) in sigma(k), the sum of divisors of k.

The programs for A358768, the canonical program `A358768.P4048036860447460350` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358768 has offset 1).

The definition of A358768 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A358768.P4048036860447460350

`eq[1, A353810(1+n)]+1`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A358768

/-- `eq[1, A353810(1+n)]+1` -/
def P4048036860447460350.Spec : Prop :=
  ∀ n, (P4048036860447460350.a n : ℤ) = A358768 (n + 1)

theorem P4048036860447460350.correct : P4048036860447460350.Spec := by
  intro n
  simp only [A358768, Nat.add_sub_cancel]

end A358768

/-! ## A358768.P861051252547897657

`lt[A358766(1+n), 0]+1`
-/

namespace A358768.P861051252547897657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358766 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A358768.P861051252547897657

namespace A358768

/-- `lt[A358766(1+n), 0]+1` -/
def P861051252547897657.Spec : Prop :=
  ∀ n, (P861051252547897657.a n : ℤ) = A358768 (n + 1)

end A358768

/-! ## A358768.P11624716826146699579

`comp[A358767(1+n)-1]+1`
-/

namespace A358768.P11624716826146699579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358767 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A358768.P11624716826146699579

namespace A358768

/-- `comp[A358767(1+n)-1]+1` -/
def P11624716826146699579.Spec : Prop :=
  ∀ n, (P11624716826146699579.a n : ℤ) = A358768 (n + 1)

end A358768

/-! ## A358768.P17798642634111381401

`eq[1, A358766(n+1)+2]+1`
-/

namespace A358768.P17798642634111381401
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358766 (n + 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A358768.P17798642634111381401

namespace A358768

/-- `eq[1, A358766(n+1)+2]+1` -/
def P17798642634111381401.Spec : Prop :=
  ∀ n, (P17798642634111381401.a n : ℤ) = A358768 (n + 1)

end A358768

/-! ## A358768.P4502178160750994143

`filter[A344180(n), A353810(#)]`
-/

namespace A358768.P4502178160750994143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353810 (f1 j).toNat = 1) n)

end

end A358768.P4502178160750994143

namespace A358768

/-- `filter[A344180(n), A353810(#)]` -/
def P4502178160750994143.Spec : Prop :=
  ∀ n, P4502178160750994143.a n = A358768 (n + 1)

end A358768

/-! ## A358768.P11536469224063995143

`eq[1, A058063(n+1)%2]+1`
-/

namespace A358768.P11536469224063995143
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A058063 (n + 1)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A358768.P11536469224063995143

namespace A358768

/-- `eq[1, A058063(n+1)%2]+1` -/
def P11536469224063995143.Spec : Prop :=
  ∀ n, (P11536469224063995143.a n : ℤ) = A358768 (n + 1)

end A358768

/-! ## A358768.P5942953117029717524

`eq[1, A066829(∑{d}[n+1, #])]+1`
-/

namespace A358768.P5942953117029717524
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066829 (∑ d ∈ Nat.divisors (f3 n), d)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A358768.P5942953117029717524

namespace A358768

/-- `eq[1, A066829(∑{d}[n+1, #])]+1` -/
def P5942953117029717524.Spec : Prop :=
  ∀ n, (P5942953117029717524.a n : ℤ) = A358768 (n + 1)

end A358768

/-! ## A358768.P10114509993358498346

`filter[A092942(n+1), A353810(#)]`
-/

namespace A358768.P10114509993358498346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353810 (f1 j).toNat = 1) n)

end

end A358768.P10114509993358498346

namespace A358768

/-- `filter[A092942(n+1), A353810(#)]` -/
def P10114509993358498346.Spec : Prop :=
  ∀ n, P10114509993358498346.a n = A358768 (n + 1)

end A358768

/-! ## A358768.P13782248571985666416

`filter[A152271(n), A353810(#)]`
-/

namespace A358768.P13782248571985666416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353810 (f1 j).toNat = 1) n)

end

end A358768.P13782248571985666416

namespace A358768

/-- `filter[A152271(n), A353810(#)]` -/
def P13782248571985666416.Spec : Prop :=
  ∀ n, P13782248571985666416.a n = A358768 (n + 1)

end A358768

/-! ## A358768.P860541847556317945

`filter[A158416(n), A353810(#)]`
-/

namespace A358768.P860541847556317945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353810 (f1 j).toNat = 1) n)

end

end A358768.P860541847556317945

namespace A358768

/-- `filter[A158416(n), A353810(#)]` -/
def P860541847556317945.Spec : Prop :=
  ∀ n, P860541847556317945.a n = A358768 (n + 1)

end A358768

/-! ## A358768.P11723917077622757966

`filter[A282738(n), A353810(#)]`
-/

namespace A358768.P11723917077622757966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282738 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353810 (f1 j).toNat = 1) n)

end

end A358768.P11723917077622757966

namespace A358768

/-- `filter[A282738(n), A353810(#)]` -/
def P11723917077622757966.Spec : Prop :=
  ∀ n, P11723917077622757966.a n = A358768 (n + 1)

end A358768

/-! ## A358768.P8236822583795203560

`filter[A038459(n+1), A353810(#)]`
-/

namespace A358768.P8236822583795203560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353810 (f1 j).toNat = 1) n)

end

end A358768.P8236822583795203560

namespace A358768

/-- `filter[A038459(n+1), A353810(#)]` -/
def P8236822583795203560.Spec : Prop :=
  ∀ n, P8236822583795203560.a n = A358768 (n + 1)

end A358768

/-! ## A358768.P6952187289192357431

`filter[A133622(n+1), A353810(#)]`
-/

namespace A358768.P6952187289192357431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353810 (f1 j).toNat = 1) n)

end

end A358768.P6952187289192357431

namespace A358768

/-- `filter[A133622(n+1), A353810(#)]` -/
def P6952187289192357431.Spec : Prop :=
  ∀ n, P6952187289192357431.a n = A358768 (n + 1)

end A358768

/-! ## A358768.P5831536427128756211

`lt[A008836(∑{d}[n+1, #]), 1]+1`
-/

namespace A358768.P5831536427128756211
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (∑ d ∈ Nat.divisors (f2 n), d)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n + 1

end

end A358768.P5831536427128756211

namespace A358768

/-- `lt[A008836(∑{d}[n+1, #]), 1]+1` -/
def P5831536427128756211.Spec : Prop :=
  ∀ n, (P5831536427128756211.a n : ℤ) = A358768 (n + 1)

end A358768

/-! ## A358768.P1811566443709574521

`lt[A165872(A039653(n)+1), 1]`
-/

namespace A358768.P1811566443709574521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165872 (A039653 n + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A358768.P1811566443709574521

namespace A358768

/-- `lt[A165872(A039653(n)+1), 1]` -/
def P1811566443709574521.Spec : Prop :=
  ∀ n, (P1811566443709574521.a n : ℤ) = A358768 (n + 1)

end A358768

/-! ## A358768.P10488110685675872300

`lt[A008836(A000203(n+1)), 1]+1`
-/

namespace A358768.P10488110685675872300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (A000203 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A358768.P10488110685675872300

namespace A358768

/-- `lt[A008836(A000203(n+1)), 1]+1` -/
def P10488110685675872300.Spec : Prop :=
  ∀ n, (P10488110685675872300.a n : ℤ) = A358768 (n + 1)

end A358768

/-! ## A358768.P17152467731159238862

`lt[A307428(6*∑{d}[n+2, #]), 1]+2`
-/

namespace A358768.P17152467731159238862
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307428 (6 * (∑ d ∈ Nat.divisors (f2 n), d))

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n + 2

end

end A358768.P17152467731159238862

namespace A358768

/-- `lt[A307428(6*∑{d}[n+2, #]), 1]+2` -/
def P17152467731159238862.Spec : Prop :=
  ∀ n, (P17152467731159238862.a n : ℤ) = A358768 (n + 1)

end A358768

/-!
# A358769: a(n) = 1 if n is of the form p * m^2, where p is a prime and m is a natural number >= 1, otherwise 0.

The programs for A358769, the canonical program `A358769.P11992028055102234913` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358769 has offset 1).

The definition of A358769 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358769.P7237245545502372505

`A062799(n+1)%2`
-/

namespace A358769.P7237245545502372505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A062799 (n + 1)) 2

end

end A358769.P7237245545502372505

namespace A358769

/-- `A062799(n+1)%2` -/
def P7237245545502372505.Spec : Prop :=
  ∀ n, P7237245545502372505.a n = A358769 (n + 1)

end A358769

/-! ## A358769.P14704447619176818368

`∑{d}[n+1, A392285(#)]`
-/

namespace A358769.P14704447619176818368
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A392285 d

end

end A358769.P14704447619176818368

namespace A358769

/-- `∑{d}[n+1, A392285(#)]` -/
def P14704447619176818368.Spec : Prop :=
  ∀ n, P14704447619176818368.a n = A358769 (n + 1)

end A358769

/-! ## A358769.P11992028055102234913

`A010051(A007913(n+1))`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A358769

/-- `A010051(A007913(n+1))` -/
def P11992028055102234913.Spec : Prop :=
  ∀ n, P11992028055102234913.a n = A358769 (n + 1)

theorem P11992028055102234913.correct : P11992028055102234913.Spec := by
  intro n
  simp only [A358769, Nat.add_sub_cancel]

end A358769

/-! ## A358769.P9981080971410149714

`col(C(2, ∑{e}[1+n, #%2]))`
-/

namespace A358769.P9981080971410149714
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (Nat.choose 2 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p % 2))

end

end A358769.P9981080971410149714

namespace A358769

/-- `col(C(2, ∑{e}[1+n, #%2]))` -/
def P9981080971410149714.Spec : Prop :=
  ∀ n, (P9981080971410149714.a n : ℤ) = A358769 (n + 1)

end A358769

/-! ## A358769.P9096962443527133227

`col(C(2, ∑{e}[n+1, and(1, #)]))`
-/

namespace A358769.P9096962443527133227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (Nat.choose 2 (∑ p ∈ Nat.primeFactors (f1 n), Nat.land 1 (Nat.factorization (f1 n) p)))

end

end A358769.P9096962443527133227

namespace A358769

/-- `col(C(2, ∑{e}[n+1, and(1, #)]))` -/
def P9096962443527133227.Spec : Prop :=
  ∀ n, (P9096962443527133227.a n : ℤ) = A358769 (n + 1)

end A358769

/-! ## A358769.P13519352444224017381

`col(C(2, ∑{p}[n+1, val(n+1, #)%2]))`
-/

namespace A358769.P13519352444224017381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (Nat.choose 2 (∑ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation (n + 1) p % 2))

end

end A358769.P13519352444224017381

namespace A358769

/-- `col(C(2, ∑{p}[n+1, val(n+1, #)%2]))` -/
def P13519352444224017381.Spec : Prop :=
  ∀ n, (P13519352444224017381.a n : ℤ) = A358769 (n + 1)

end A358769

/-! ## A358769.P10703204553601047056

`Δ[fp[A229125(n+1)]]`
-/

namespace A358769.P10703204553601047056
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229125 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A358769.P10703204553601047056

namespace A358769

/-- `Δ[fp[A229125(n+1)]]` -/
def P10703204553601047056.Spec : Prop :=
  ∀ n, P10703204553601047056.a n = A358769 (n + 1)

end A358769

/-! ## A358769.P8928157942766115668

`log2(gcd(2, A100565(n+1)))`
-/

namespace A358769.P8928157942766115668
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Int.gcd 2 (A100565 (n + 1)) : ℝ)

end

end A358769.P8928157942766115668

namespace A358769

/-- `log2(gcd(2, A100565(n+1)))` -/
def P8928157942766115668.Spec : Prop :=
  ∀ n, P8928157942766115668.a n = (A358769 (n + 1) : ℝ)

end A358769

/-! ## A358769.P5997360030300407219

`char[eq[1, A162642(n+1)]]`
-/

namespace A358769.P5997360030300407219
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162642 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A358769.P5997360030300407219

namespace A358769

/-- `char[eq[1, A162642(n+1)]]` -/
def P5997360030300407219.Spec : Prop :=
  ∀ n, (P5997360030300407219.a n : ℤ) = A358769 (n + 1)

end A358769

/-! ## A358769.P5690628264214850726

`∑{d}[n+1, A001221(#)]%2`
-/

namespace A358769.P5690628264214850726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ d ∈ Nat.divisors (f1 n), A001221 d) 2

end

end A358769.P5690628264214850726

namespace A358769

/-- `∑{d}[n+1, A001221(#)]%2` -/
def P5690628264214850726.Spec : Prop :=
  ∀ n, P5690628264214850726.a n = A358769 (n + 1)

end A358769

/-! ## A358769.P10079813660659698188

`A005369(A055076(n+1))`
-/

namespace A358769.P10079813660659698188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005369 (A055076 (n + 1)).toNat

end

end A358769.P10079813660659698188

namespace A358769

/-- `A005369(A055076(n+1))` -/
def P10079813660659698188.Spec : Prop :=
  ∀ n, P10079813660659698188.a n = A358769 (n + 1)

end A358769

/-! ## A358769.P3754733115847387905

`A000035(A062799(n+1))`
-/

namespace A358769.P3754733115847387905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A062799 (n + 1)).toNat

end

end A358769.P3754733115847387905

namespace A358769

/-- `A000035(A062799(n+1))` -/
def P3754733115847387905.Spec : Prop :=
  ∀ n, P3754733115847387905.a n = A358769 (n + 1)

end A358769

/-! ## A358769.P3338296291844896154

`A069513(A071975(n+1))`
-/

namespace A358769.P3338296291844896154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069513 (A071975 (n + 1)).toNat

end

end A358769.P3338296291844896154

namespace A358769

/-- `A069513(A071975(n+1))` -/
def P3338296291844896154.Spec : Prop :=
  ∀ n, P3338296291844896154.a n = A358769 (n + 1)

end A358769

/-! ## A358769.P8983822648819003652

`A059841(A100565(n+1))`
-/

namespace A358769.P8983822648819003652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A100565 (n + 1)).toNat

end

end A358769.P8983822648819003652

namespace A358769

/-- `A059841(A100565(n+1))` -/
def P8983822648819003652.Spec : Prop :=
  ∀ n, P8983822648819003652.a n = A358769 (n + 1)

end A358769

/-! ## A358769.P18043547808528408525

`A372505(A055076(n+1)²)`
-/

namespace A358769.P18043547808528408525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372505 (A055076 (n + 1) ^ 2).toNat

end

end A358769.P18043547808528408525

namespace A358769

/-- `A372505(A055076(n+1)²)` -/
def P18043547808528408525.Spec : Prop :=
  ∀ n, P18043547808528408525.a n = A358769 (n + 1)

end A358769

/-! ## A358769.P3259821231853238022

`A010052(A055076(n+1)+2)`
-/

namespace A358769.P3259821231853238022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (A055076 (n + 1) + 2).toNat

end

end A358769.P3259821231853238022

namespace A358769

/-- `A010052(A055076(n+1)+2)` -/
def P3259821231853238022.Spec : Prop :=
  ∀ n, P3259821231853238022.a n = A358769 (n + 1)

end A358769

/-! ## A358769.P12510660175465272589

`A112526(A055076(n+1)+2)`
-/

namespace A358769.P12510660175465272589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112526 (A055076 (n + 1) + 2).toNat

end

end A358769.P12510660175465272589

namespace A358769

/-- `A112526(A055076(n+1)+2)` -/
def P12510660175465272589.Spec : Prop :=
  ∀ n, P12510660175465272589.a n = A358769 (n + 1)

end A358769

/-! ## A358769.P5476932286867057713

`A129251(A055076(n+1)+2)`
-/

namespace A358769.P5476932286867057713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129251 (A055076 (n + 1) + 2).toNat

end

end A358769.P5476932286867057713

namespace A358769

/-- `A129251(A055076(n+1)+2)` -/
def P5476932286867057713.Spec : Prop :=
  ∀ n, P5476932286867057713.a n = A358769 (n + 1)

end A358769

/-! ## A358769.P3845366712462849626

`A188585(A055076(n+1)+2)`
-/

namespace A358769.P3845366712462849626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188585 (A055076 (n + 1) + 2).toNat

end

end A358769.P3845366712462849626

namespace A358769

/-- `A188585(A055076(n+1)+2)` -/
def P3845366712462849626.Spec : Prop :=
  ∀ n, P3845366712462849626.a n = A358769 (n + 1)

end A358769

/-! ## A358769.P9972682879109246201

`A227291(A055076(n+1)+2)`
-/

namespace A358769.P9972682879109246201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227291 (A055076 (n + 1) + 2).toNat

end

end A358769.P9972682879109246201

namespace A358769

/-- `A227291(A055076(n+1)+2)` -/
def P9972682879109246201.Spec : Prop :=
  ∀ n, P9972682879109246201.a n = A358769 (n + 1)

end A358769

/-!
# A358770: a(n) = 1 if n is of the form p * m^2, where p is an odd prime and m is a natural number >= 1, otherwise 0.

The programs for A358770, the canonical program `A358770.P14969810485770993373` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358770 has offset 1).

The definition of A358770 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358770.P14969810485770993373

`A035263(n+1)*A358769(n+1)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A358770

/-- `A035263(n+1)*A358769(n+1)` -/
def P14969810485770993373.Spec : Prop :=
  ∀ n, P14969810485770993373.a n = A358770 (n + 1)

theorem P14969810485770993373.correct : P14969810485770993373.Spec := by
  intro n
  simp only [A358770, Nat.add_sub_cancel]

end A358770

/-! ## A358770.P15850930034027634698

`A000035(A007913(n+1))*A010051(A007913(n+1))`
-/

namespace A358770.P15850930034027634698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A007913 (n + 1)).toNat * A010051 (A007913 (n + 1)).toNat

end

end A358770.P15850930034027634698

namespace A358770

/-- `A000035(A007913(n+1))*A010051(A007913(n+1))` -/
def P15850930034027634698.Spec : Prop :=
  ∀ n, P15850930034027634698.a n = A358770 (n + 1)

end A358770

/-! ## A358770.P17531723119342137506

`A319131(1+n)%2`
-/

namespace A358770.P17531723119342137506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A319131 (1 + n)) 2

end

end A358770.P17531723119342137506

namespace A358770

/-- `A319131(1+n)%2` -/
def P17531723119342137506.Spec : Prop :=
  ∀ n, P17531723119342137506.a n = A358770 (n + 1)

end A358770

/-! ## A358770.P440958458765982355

`and(1, A319131(n+1))`
-/

namespace A358770.P440958458765982355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A319131 (n + 1))

end

end A358770.P440958458765982355

namespace A358770

/-- `and(1, A319131(n+1))` -/
def P440958458765982355.Spec : Prop :=
  ∀ n, P440958458765982355.a n = A358770 (n + 1)

end A358770

/-! ## A358770.P624351366613562700

`and(1, ∑{d}[1+n, A008472(#)])`
-/

namespace A358770.P624351366613562700
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (∑ d ∈ Nat.divisors (f1 n), A008472 d)

end

end A358770.P624351366613562700

namespace A358770

/-- `and(1, ∑{d}[1+n, A008472(#)])` -/
def P624351366613562700.Spec : Prop :=
  ∀ n, P624351366613562700.a n = A358770 (n + 1)

end A358770

/-! ## A358770.P7509578846790295078

`∑{p}[n+1, #*A000005((n+1)/#)]%2`
-/

namespace A358770.P7509578846790295078
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ p ∈ Nat.primeFactors (f1 n), (p : ℤ) * A000005 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (p : ℚ))).toNat) 2

end

end A358770.P7509578846790295078

namespace A358770

/-- `∑{p}[n+1, #*A000005((n+1)/#)]%2` -/
def P7509578846790295078.Spec : Prop :=
  ∀ n, P7509578846790295078.a n = A358770 (n + 1)

end A358770

/-! ## A358770.P9987102391412651476

`A174275(A007913(n+1))`
-/

namespace A358770.P9987102391412651476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174275 (A007913 (n + 1)).toNat

end

end A358770.P9987102391412651476

namespace A358770

/-- `A174275(A007913(n+1))` -/
def P9987102391412651476.Spec : Prop :=
  ∀ n, P9987102391412651476.a n = A358770 (n + 1)

end A358770

/-! ## A358770.P13380156601528168895

`A369253(A204993(n+1))`
-/

namespace A358770.P13380156601528168895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369253 (A204993 (n + 1)).toNat

end

end A358770.P13380156601528168895

namespace A358770

/-- `A369253(A204993(n+1))` -/
def P13380156601528168895.Spec : Prop :=
  ∀ n, P13380156601528168895.a n = A358770 (n + 1)

end A358770

/-! ## A358770.P4503823741723369539

`A280710(2*A007913(n+1))`
-/

namespace A358770.P4503823741723369539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280710 (2 * A007913 (n + 1)).toNat

end

end A358770.P4503823741723369539

namespace A358770

/-- `A280710(2*A007913(n+1))` -/
def P4503823741723369539.Spec : Prop :=
  ∀ n, P4503823741723369539.a n = A358770 (n + 1)

end A358770

/-! ## A358770.P14876740442135634053

`∑{d}[n+1, A005087(#)*A008836((n+1)/#)]`
-/

namespace A358770.P14876740442135634053
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A005087 d * A008836 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A358770.P14876740442135634053

namespace A358770

/-- `∑{d}[n+1, A005087(#)*A008836((n+1)/#)]` -/
def P14876740442135634053.Spec : Prop :=
  ∀ n, P14876740442135634053.a n = A358770 (n + 1)

end A358770

/-! ## A358770.P12674669680403547778

`∑{d}[n+1, A143259(#)*A353670((n+1)/#)]`
-/

namespace A358770.P12674669680403547778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A143259 d * A353670 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A358770.P12674669680403547778

namespace A358770

/-- `∑{d}[n+1, A143259(#)*A353670((n+1)/#)]` -/
def P12674669680403547778.Spec : Prop :=
  ∀ n, P12674669680403547778.a n = A358770 (n + 1)

end A358770

/-! ## A358770.P1172145600693606616

`A010051(A007913(n+1))*A035263(n+1)`
-/

namespace A358770.P1172145600693606616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A007913 (n + 1)).toNat * A035263 (n + 1)

end

end A358770.P1172145600693606616

namespace A358770

/-- `A010051(A007913(n+1))*A035263(n+1)` -/
def P1172145600693606616.Spec : Prop :=
  ∀ n, P1172145600693606616.a n = A358770 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1172145600693606616.correct : P1172145600693606616.Spec := by
  intro n
  simp only [A358770, Nat.add_sub_cancel, A358770.P1172145600693606616.a, A358770.P14969810485770993373.a, A007913, A007913.P8131970495124731496.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, A035263, A035263.P6825362395192920526.a, A358769, A358769.P11992028055102234913.a, A000035, A000035.P2023072528413494694.a, A001511, A001511.P17146462531039486101.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A006519, A006519.P10435570611646570274.a, A171977, A171977.P14092944863121073856.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A358770

/-! ## A358770.P14378084754659134794

`A000035(A001511(n+1)*A358769(n+1))`
-/

namespace A358770.P14378084754659134794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A001511 (n + 1) * A358769 (n + 1)).toNat

end

end A358770.P14378084754659134794

namespace A358770

/-- `A000035(A001511(n+1)*A358769(n+1))` -/
def P14378084754659134794.Spec : Prop :=
  ∀ n, P14378084754659134794.a n = A358770 (n + 1)

end A358770

/-! ## A358770.P3888278758655995526

`A000035(A319131(n+1))`
-/

namespace A358770.P3888278758655995526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A319131 (n + 1)).toNat

end

end A358770.P3888278758655995526

namespace A358770

/-- `A000035(A319131(n+1))` -/
def P3888278758655995526.Spec : Prop :=
  ∀ n, P3888278758655995526.a n = A358770 (n + 1)

end A358770

/-! ## A358770.P17086755232628779906

`A280710(2*(n+1)/∑{#}[n, floor((#+1)²/(n+1))-floor(((#+1)²-1)/(n+1))]²)`
-/

namespace A358770.P17086755232628779906
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280710 (SequenceMachineLib.roundAway (2 * ((n + 1 : ℚ) / (((∑ k ∈ Finset.range (f1 n + 1), (⌊((k + 1) ^ 2 : ℚ) / (n + 1 : ℚ)⌋ - ⌊(((k + 1) ^ 2 : ℤ) - 1 : ℚ) / (n + 1 : ℚ)⌋)) ^ 2 : ℤ) : ℚ)))).toNat

end

end A358770.P17086755232628779906

namespace A358770

/-- `A280710(2*(n+1)/∑{#}[n, floor((#+1)²/(n+1))-floor(((#+1)²-1)/(n+1))]²)` -/
def P17086755232628779906.Spec : Prop :=
  ∀ n, P17086755232628779906.a n = A358770 (n + 1)

end A358770

/-! ## A358770.P9365402409858804319

`A353472(4*(n+1)/∑{#}[n, floor((#+1)²/(n+1))-floor(((#+1)²-1)/(n+1))]²)`
-/

namespace A358770.P9365402409858804319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353472 (SequenceMachineLib.roundAway (4 * ((n + 1 : ℚ) / (((∑ k ∈ Finset.range (f1 n + 1), (⌊((k + 1) ^ 2 : ℚ) / (n + 1 : ℚ)⌋ - ⌊(((k + 1) ^ 2 : ℤ) - 1 : ℚ) / (n + 1 : ℚ)⌋)) ^ 2 : ℤ) : ℚ)))).toNat

end

end A358770.P9365402409858804319

namespace A358770

/-- `A353472(4*(n+1)/∑{#}[n, floor((#+1)²/(n+1))-floor(((#+1)²-1)/(n+1))]²)` -/
def P9365402409858804319.Spec : Prop :=
  ∀ n, P9365402409858804319.a n = A358770 (n + 1)

end A358770

/-! ## A358770.P4201479483758628402

`A151763((n+1)/∑{#}[n, floor((#+1)²/(n+1))-floor(((#+1)²-1)/(n+1))]²)^2`
-/

namespace A358770.P4201479483758628402
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151763 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (((∑ k ∈ Finset.range (f1 n + 1), (⌊((k + 1) ^ 2 : ℚ) / (n + 1 : ℚ)⌋ - ⌊(((k + 1) ^ 2 : ℤ) - 1 : ℚ) / (n + 1 : ℚ)⌋)) ^ 2 : ℤ) : ℚ))).toNat ^ 2

end

end A358770.P4201479483758628402

namespace A358770

/-- `A151763((n+1)/∑{#}[n, floor((#+1)²/(n+1))-floor(((#+1)²-1)/(n+1))]²)^2` -/
def P4201479483758628402.Spec : Prop :=
  ∀ n, P4201479483758628402.a n = A358770 (n + 1)

end A358770

/-! ## A358770.P15978618850707503927

`A002372((n+1)/∑{#}[n, floor((#+1)²/(n+1))-floor(((#+1)²-1)/(n+1))]²)%2`
-/

namespace A358770.P15978618850707503927
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002372 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (((∑ k ∈ Finset.range (f1 n + 1), (⌊((k + 1) ^ 2 : ℚ) / (n + 1 : ℚ)⌋ - ⌊(((k + 1) ^ 2 : ℤ) - 1 : ℚ) / (n + 1 : ℚ)⌋)) ^ 2 : ℤ) : ℚ))).toNat) 2

end

end A358770.P15978618850707503927

namespace A358770

/-- `A002372((n+1)/∑{#}[n, floor((#+1)²/(n+1))-floor(((#+1)²-1)/(n+1))]²)%2` -/
def P15978618850707503927.Spec : Prop :=
  ∀ n, P15978618850707503927.a n = A358770 (n + 1)

end A358770

/-! ## A358770.P15847978753746223337

`and(A005213(n), A358769(n+1))`
-/

namespace A358770.P15847978753746223337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A005213 n) (A358769 (n + 1))

end

end A358770.P15847978753746223337

namespace A358770

/-- `and(A005213(n), A358769(n+1))` -/
def P15847978753746223337.Spec : Prop :=
  ∀ n, P15847978753746223337.a n = A358770 (n + 1)

end A358770

/-! ## A358770.P3115324951957027271

`and(A249908(n+1), A358769(n+1))`
-/

namespace A358770.P3115324951957027271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A249908 (n + 1)) (A358769 (n + 1))

end

end A358770.P3115324951957027271

namespace A358770

/-- `and(A249908(n+1), A358769(n+1))` -/
def P3115324951957027271.Spec : Prop :=
  ∀ n, P3115324951957027271.a n = A358770 (n + 1)

end A358770

/-!
# A358771: a(n) = 1 if the arithmetic derivative of n is of the form 4k+1, otherwise 0.

The programs for A358771, the canonical program `A358771.P5761548446586358589` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358771 has offset 0).

The definition of A358771 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A358771.P10115160705003468195

`A165560(n)-A358773(n)`
-/

namespace A358771.P10115160705003468195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165560 n - A358773 n

end

end A358771.P10115160705003468195

namespace A358771

/-- `A165560(n)-A358773(n)` -/
def P10115160705003468195.Spec : Prop :=
  ∀ n, P10115160705003468195.a n = A358771 n

/-- Found by the tactic `unfold_references`. -/
theorem P10115160705003468195.correct : P10115160705003468195.Spec := by
  intro n
  simp only [A358771, Nat.add_sub_cancel, A358771.P10115160705003468195.a, A358771.P5761548446586358589.a, A129283, A129283.P3962818557550655141.a, A165560, A165560.P13564864469092298929.a, A358773, A358773.P1638866335392690510.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A358680, A358680.P17815025508061281044.a, A349394, A349394.P210516795435731064.a, A353494, A353494.P1731275669607245434.a, A353495, A353495.P18134118446726127472.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A369669, A369669.P5620005508573429478.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A358771

/-! ## A358771.P1973927534741813150

`char[A358772(1+n)]`
-/

namespace A358771.P1973927534741813150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358772 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A358771.P1973927534741813150

namespace A358771

/-- `char[A358772(1+n)]` -/
def P1973927534741813150.Spec : Prop :=
  ∀ n, (P1973927534741813150.a n : ℤ) = A358771 n

end A358771

/-! ## A358771.P10349014331846509136

`char[eq[1, A353493(n)]]`
-/

namespace A358771.P10349014331846509136
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353493 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A358771.P10349014331846509136

namespace A358771

/-- `char[eq[1, A353493(n)]]` -/
def P10349014331846509136.Spec : Prop :=
  ∀ n, (P10349014331846509136.a n : ℤ) = A358771 n

end A358771

/-! ## A358771.P12047805438381614107

`C(A003415(n)+2, 3)%2`
-/

namespace A358771.P12047805438381614107
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A003415 n + 2).toNat 3 % 2

end

end A358771.P12047805438381614107

namespace A358771

/-- `C(A003415(n)+2, 3)%2` -/
def P12047805438381614107.Spec : Prop :=
  ∀ n, (P12047805438381614107.a n : ℤ) = A358771 n

/-- Found by the tactic `unfold_references`. -/
theorem P12047805438381614107.correct : P12047805438381614107.Spec := by
  intro n
  simp only [A358771, Nat.add_sub_cancel, A358771.P12047805438381614107.a, A358771.P5761548446586358589.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A129283, A129283.P3962818557550655141.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A358771

/-! ## A358771.P5761548446586358589

`C(A129283(n)+2-n, 3)%2`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A358771

/-- `C(A129283(n)+2-n, 3)%2` -/
def P5761548446586358589.Spec : Prop :=
  ∀ n, (P5761548446586358589.a n : ℤ) = A358771 n

theorem P5761548446586358589.correct : P5761548446586358589.Spec := by
  intro n
  simp only [A358771]

end A358771

/-! ## A358771.P6906673686255951327

`and(A165560(n), A400259(n))`
-/

namespace A358771.P6906673686255951327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A165560 n) (A400259 n)

end

end A358771.P6906673686255951327

namespace A358771

/-- `and(A165560(n), A400259(n))` -/
def P6906673686255951327.Spec : Prop :=
  ∀ n, P6906673686255951327.a n = A358771 n

end A358771

/-! ## A358771.P6279332932184608653

`1-A152822(A003415(n)+1)`
-/

namespace A358771.P6279332932184608653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A152822 (A003415 n + 1).toNat

end

end A358771.P6279332932184608653

namespace A358771

/-- `1-A152822(A003415(n)+1)` -/
def P6279332932184608653.Spec : Prop :=
  ∀ n, P6279332932184608653.a n = A358771 n

end A358771

/-! ## A358771.P16830654055194866269

`and(1, A302043(A003415(n)+1))`
-/

namespace A358771.P16830654055194866269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A302043 (A003415 n + 1).toNat)

end

end A358771.P16830654055194866269

namespace A358771

/-- `and(1, A302043(A003415(n)+1))` -/
def P16830654055194866269.Spec : Prop :=
  ∀ n, P16830654055194866269.a n = A358771 n

end A358771

/-! ## A358771.P5570564017082827257

`A358773(15*n)`
-/

namespace A358771.P5570564017082827257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358773 (15 * n)

end

end A358771.P5570564017082827257

namespace A358771

/-- `A358773(15*n)` -/
def P5570564017082827257.Spec : Prop :=
  ∀ n, P5570564017082827257.a n = A358771 n

end A358771

/-! ## A358771.P15952554964292530737

`A135481(A000788(A135481(A003415(n))))`
-/

namespace A358771.P15952554964292530737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135481 (A000788 (A135481 (A003415 n).toNat).toNat).toNat

end

end A358771.P15952554964292530737

namespace A358771

/-- `A135481(A000788(A135481(A003415(n))))` -/
def P15952554964292530737.Spec : Prop :=
  ∀ n, P15952554964292530737.a n = A358771 n

end A358771

/-! ## A358771.P4912490713212512129

`A353495(A327862(n+1)*A353493(n))`
-/

namespace A358771.P4912490713212512129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353495 (A327862 (n + 1) * A353493 n).toNat

end

end A358771.P4912490713212512129

namespace A358771

/-- `A353495(A327862(n+1)*A353493(n))` -/
def P4912490713212512129.Spec : Prop :=
  ∀ n, P4912490713212512129.a n = A358771 n

end A358771

/-! ## A358771.P7051242126669500074

`A121262(A003415(n)+3)`
-/

namespace A358771.P7051242126669500074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121262 (A003415 n + 3).toNat

end

end A358771.P7051242126669500074

namespace A358771

/-- `A121262(A003415(n)+3)` -/
def P7051242126669500074.Spec : Prop :=
  ∀ n, P7051242126669500074.a n = A358771 n

end A358771

/-!
# A358772: Numbers whose arithmetic derivative is of the form 4k+1, cf. A003415.

The programs for A358772, the canonical program `A358772.P7530290515183113547` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358772 has offset 1).

The definition of A358772 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A358772.P7530290515183113547

`eq[1, A353493(n)]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A358772

/-- `eq[1, A353493(n)]` -/
def P7530290515183113547.Spec : Prop :=
  ∀ n, (P7530290515183113547.a n : ℤ) = A358772 (n + 1)

theorem P7530290515183113547.correct : P7530290515183113547.Spec := by
  intro n
  simp only [A358772, Nat.add_sub_cancel]

end A358772

/-! ## A358772.P8712853842328470477

`lt[0, A358771(n)]`
-/

namespace A358772.P8712853842328470477
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358771 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A358772.P8712853842328470477

namespace A358772

/-- `lt[0, A358771(n)]` -/
def P8712853842328470477.Spec : Prop :=
  ∀ n, (P8712853842328470477.a n : ℤ) = A358772 (n + 1)

end A358772

/-! ## A358772.P13542013061797449938

`eq[1, A358771(1+n)]+1`
-/

namespace A358772.P13542013061797449938
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358771 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A358772.P13542013061797449938

namespace A358772

/-- `eq[1, A358771(1+n)]+1` -/
def P13542013061797449938.Spec : Prop :=
  ∀ n, (P13542013061797449938.a n : ℤ) = A358772 (n + 1)

end A358772

/-! ## A358772.P5775265150017176963

`filter[n+1+floor(1/2+sqrt(n+1)), A358771(#)]`
-/

namespace A358772.P5775265150017176963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + ⌊((1 : ℚ) / 2 : ℝ) + Real.sqrt (n + 1 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358771 (f1 j).toNat = 1) n)

end

end A358772.P5775265150017176963

namespace A358772

/-- `filter[n+1+floor(1/2+sqrt(n+1)), A358771(#)]` -/
def P5775265150017176963.Spec : Prop :=
  ∀ n, P5775265150017176963.a n = A358772 (n + 1)

end A358772

/-! ## A358772.P8882603803592017514

`eq[A010121(n), A358771(n)]`
-/

namespace A358772.P8882603803592017514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010121 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358771 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358772.P8882603803592017514

namespace A358772

/-- `eq[A010121(n), A358771(n)]` -/
def P8882603803592017514.Spec : Prop :=
  ∀ n, (P8882603803592017514.a n : ℤ) = A358772 (n + 1)

end A358772

/-! ## A358772.P7284798145328568218

`eq[A010130(n), A358771(n)]`
-/

namespace A358772.P7284798145328568218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010130 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358771 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358772.P7284798145328568218

namespace A358772

/-- `eq[A010130(n), A358771(n)]` -/
def P7284798145328568218.Spec : Prop :=
  ∀ n, (P7284798145328568218.a n : ℤ) = A358772 (n + 1)

end A358772

/-! ## A358772.P8569435865320196847

`eq[A010153(n), A358771(n)]`
-/

namespace A358772.P8569435865320196847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010153 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358771 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358772.P8569435865320196847

namespace A358772

/-- `eq[A010153(n), A358771(n)]` -/
def P8569435865320196847.Spec : Prop :=
  ∀ n, (P8569435865320196847.a n : ℤ) = A358772 (n + 1)

end A358772

/-! ## A358772.P8699741837189518123

`eq[1, A003415(n)%4]`
-/

namespace A358772.P8699741837189518123
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003415 n) 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A358772.P8699741837189518123

namespace A358772

/-- `eq[1, A003415(n)%4]` -/
def P8699741837189518123.Spec : Prop :=
  ∀ n, (P8699741837189518123.a n : ℤ) = A358772 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P8699741837189518123.correct : P8699741837189518123.Spec := by
  sequence_tactic Tactics.offset_window_closers [A358772] [A358772.P8699741837189518123.f1, A358772.P8699741837189518123.f2, A358772.P8699741837189518123.a, A358772.P7530290515183113547.f1, A358772.P7530290515183113547.f2, A358772.P7530290515183113547.a] []

end A358772

/-! ## A358772.P13533200454307139425

`eq[1, A010873(A003415(n))]`
-/

namespace A358772.P13533200454307139425
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010873 (A003415 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A358772.P13533200454307139425

namespace A358772

/-- `eq[1, A010873(A003415(n))]` -/
def P13533200454307139425.Spec : Prop :=
  ∀ n, (P13533200454307139425.a n : ℤ) = A358772 (n + 1)

end A358772

/-! ## A358772.P4659720498765357672

`eq[A010194(n), A358771(n)]`
-/

namespace A358772.P4659720498765357672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010194 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358771 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358772.P4659720498765357672

namespace A358772

/-- `eq[A010194(n), A358771(n)]` -/
def P4659720498765357672.Spec : Prop :=
  ∀ n, (P4659720498765357672.a n : ℤ) = A358772 (n + 1)

end A358772

/-! ## A358772.P11428666317470151312

`eq[A010195(n), A358771(n)]`
-/

namespace A358772.P11428666317470151312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010195 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358771 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358772.P11428666317470151312

namespace A358772

/-- `eq[A010195(n), A358771(n)]` -/
def P11428666317470151312.Spec : Prop :=
  ∀ n, (P11428666317470151312.a n : ℤ) = A358772 (n + 1)

end A358772

/-! ## A358772.P3483674962573096476

`eq[A010209(n), A358771(n)]`
-/

namespace A358772.P3483674962573096476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010209 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358771 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358772.P3483674962573096476

namespace A358772

/-- `eq[A010209(n), A358771(n)]` -/
def P3483674962573096476.Spec : Prop :=
  ∀ n, (P3483674962573096476.a n : ℤ) = A358772 (n + 1)

end A358772

/-! ## A358772.P1624906457076229024

`eq[A066827(n+1), A358771(n)]`
-/

namespace A358772.P1624906457076229024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066827 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358771 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358772.P1624906457076229024

namespace A358772

/-- `eq[A066827(n+1), A358771(n)]` -/
def P1624906457076229024.Spec : Prop :=
  ∀ n, (P1624906457076229024.a n : ℤ) = A358772 (n + 1)

end A358772

/-!
# A358773: a(n) = 1 if the arithmetic derivative of n is of the form 4k+3, otherwise 0.

The programs for A358773, the canonical program `A358773.P1638866335392690510` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358773 has offset 0).

The definition of A358773 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A165560, A358771, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A358773.P1638866335392690510

`A165560(n)-A358771(n)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A358773

/-- `A165560(n)-A358771(n)` -/
def P1638866335392690510.Spec : Prop :=
  ∀ n, P1638866335392690510.a n = A358773 n

theorem P1638866335392690510.correct : P1638866335392690510.Spec := by
  intro n
  simp only [A358773]

end A358773

/-! ## A358773.P1613972906161045827

`C(A353493(n), 3)`
-/

namespace A358773.P1613972906161045827
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A353493 n).toNat 3

end

end A358773.P1613972906161045827

namespace A358773

/-- `C(A353493(n), 3)` -/
def P1613972906161045827.Spec : Prop :=
  ∀ n, (P1613972906161045827.a n : ℤ) = A358773 n

end A358773

/-! ## A358773.P18169074998317869768

`char[A358774(1+n)]`
-/

namespace A358773.P18169074998317869768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358774 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A358773.P18169074998317869768

namespace A358773

/-- `char[A358774(1+n)]` -/
def P18169074998317869768.Spec : Prop :=
  ∀ n, (P18169074998317869768.a n : ℤ) = A358773 n

end A358773

/-! ## A358773.P15238322430421937404

`C(A003415(n), 3)%2`
-/

namespace A358773.P15238322430421937404
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A003415 n).toNat 3 % 2

end

end A358773.P15238322430421937404

namespace A358773

/-- `C(A003415(n), 3)%2` -/
def P15238322430421937404.Spec : Prop :=
  ∀ n, (P15238322430421937404.a n : ℤ) = A358773 n

end A358773

/-! ## A358773.P17152477190685376825

`A358771(A109049(n)+n)`
-/

namespace A358773.P17152477190685376825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358771 (A109049 n + (n : ℤ)).toNat

end

end A358773.P17152477190685376825

namespace A358773

/-- `A358771(A109049(n)+n)` -/
def P17152477190685376825.Spec : Prop :=
  ∀ n, P17152477190685376825.a n = A358773 n

end A358773

/-! ## A358773.P306777911451906152

`1-A166486(A003415(n)+1)`
-/

namespace A358773.P306777911451906152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A166486 (A003415 n + 1).toNat

end

end A358773.P306777911451906152

namespace A358773

/-- `1-A166486(A003415(n)+1)` -/
def P306777911451906152.Spec : Prop :=
  ∀ n, P306777911451906152.a n = A358773 n

end A358773

/-! ## A358773.P2245155962135496173

`A358771(15*n)`
-/

namespace A358773.P2245155962135496173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358771 (15 * n)

end

end A358773.P2245155962135496173

namespace A358773

/-- `A358771(15*n)` -/
def P2245155962135496173.Spec : Prop :=
  ∀ n, P2245155962135496173.a n = A358773 n

end A358773

/-! ## A358773.P3192920043400707758

`A121262(A003415(n)+1)`
-/

namespace A358773.P3192920043400707758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121262 (A003415 n + 1).toNat

end

end A358773.P3192920043400707758

namespace A358773

/-- `A121262(A003415(n)+1)` -/
def P3192920043400707758.Spec : Prop :=
  ∀ n, P3192920043400707758.a n = A358773 n

end A358773

/-! ## A358773.P1625490222767598810

`A177704(A168036(n)+n)-1`
-/

namespace A358773.P1625490222767598810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177704 (A168036 n + (n : ℤ)).toNat - 1

end

end A358773.P1625490222767598810

namespace A358773

/-- `A177704(A168036(n)+n)-1` -/
def P1625490222767598810.Spec : Prop :=
  ∀ n, P1625490222767598810.a n = A358773 n

end A358773

/-!
# A358774: Numbers whose arithmetic derivative is of the form 4k+3, cf. A003415.

The programs for A358774, the canonical program `A358774.P256100203770413296` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358774 has offset 1).

The definition of A358774 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A358774.P256100203770413296

`lt[0, A358773(n)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A358774

/-- `lt[0, A358773(n)]` -/
def P256100203770413296.Spec : Prop :=
  ∀ n, (P256100203770413296.a n : ℤ) = A358774 (n + 1)

theorem P256100203770413296.correct : P256100203770413296.Spec := by
  intro n
  simp only [A358774, Nat.add_sub_cancel]

end A358774

/-! ## A358774.P814346570012542883

`lt[2, A353493(n)]`
-/

namespace A358774.P814346570012542883
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353493 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A358774.P814346570012542883

namespace A358774

/-- `lt[2, A353493(n)]` -/
def P814346570012542883.Spec : Prop :=
  ∀ n, (P814346570012542883.a n : ℤ) = A358774 (n + 1)

end A358774

/-! ## A358774.P7980596662144845293

`filter[A305980(n+1), A358773(#)]`
-/

namespace A358774.P7980596662144845293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305980 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358773 (f1 j).toNat = 1) n)

end

end A358774.P7980596662144845293

namespace A358774

/-- `filter[A305980(n+1), A358773(#)]` -/
def P7980596662144845293.Spec : Prop :=
  ∀ n, P7980596662144845293.a n = A358774 (n + 1)

end A358774

/-! ## A358774.P8922722049895105360

`filter[A326201(n+1), A358773(#)]`
-/

namespace A358774.P8922722049895105360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326201 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358773 (f1 j).toNat = 1) n)

end

end A358774.P8922722049895105360

namespace A358774

/-- `filter[A326201(n+1), A358773(#)]` -/
def P8922722049895105360.Spec : Prop :=
  ∀ n, P8922722049895105360.a n = A358774 (n + 1)

end A358774

/-! ## A358774.P13925442578838241182

`eq[A010121(n), A358773(n)]`
-/

namespace A358774.P13925442578838241182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010121 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358773 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358774.P13925442578838241182

namespace A358774

/-- `eq[A010121(n), A358773(n)]` -/
def P13925442578838241182.Spec : Prop :=
  ∀ n, (P13925442578838241182.a n : ℤ) = A358774 (n + 1)

end A358774

/-! ## A358774.P16562587498581895339

`eq[A010130(n), A358773(n)]`
-/

namespace A358774.P16562587498581895339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010130 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358773 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358774.P16562587498581895339

namespace A358774

/-- `eq[A010130(n), A358773(n)]` -/
def P16562587498581895339.Spec : Prop :=
  ∀ n, (P16562587498581895339.a n : ℤ) = A358774 (n + 1)

end A358774

/-! ## A358774.P9427102659420134151

`eq[A010153(n), A358773(n)]`
-/

namespace A358774.P9427102659420134151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010153 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358773 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358774.P9427102659420134151

namespace A358774

/-- `eq[A010153(n), A358773(n)]` -/
def P9427102659420134151.Spec : Prop :=
  ∀ n, (P9427102659420134151.a n : ℤ) = A358774 (n + 1)

end A358774

/-! ## A358774.P9147712052187407099

`eq[A040037(n), A358773(n)]`
-/

namespace A358774.P9147712052187407099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040037 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358773 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358774.P9147712052187407099

namespace A358774

/-- `eq[A040037(n), A358773(n)]` -/
def P9147712052187407099.Spec : Prop :=
  ∀ n, (P9147712052187407099.a n : ℤ) = A358774 (n + 1)

end A358774

/-! ## A358774.P7941699667984588865

`filter[A002808(n+1), A358773(#)]`
-/

namespace A358774.P7941699667984588865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358773 (f1 j).toNat = 1) n)

end

end A358774.P7941699667984588865

namespace A358774

/-- `filter[A002808(n+1), A358773(#)]` -/
def P7941699667984588865.Spec : Prop :=
  ∀ n, P7941699667984588865.a n = A358774 (n + 1)

end A358774

/-! ## A358774.P15925121852203765733

`filter[A235991(n+1), A358773(#)]`
-/

namespace A358774.P15925121852203765733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235991 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358773 (f1 j).toNat = 1) n)

end

end A358774.P15925121852203765733

namespace A358774

/-- `filter[A235991(n+1), A358773(#)]` -/
def P15925121852203765733.Spec : Prop :=
  ∀ n, P15925121852203765733.a n = A358774 (n + 1)

end A358774

/-! ## A358774.P13948086854561840182

`filter[A359782(n+1), A358773(#)]`
-/

namespace A358774.P13948086854561840182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359782 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358773 (f1 j).toNat = 1) n)

end

end A358774.P13948086854561840182

namespace A358774

/-- `filter[A359782(n+1), A358773(#)]` -/
def P13948086854561840182.Spec : Prop :=
  ∀ n, P13948086854561840182.a n = A358774 (n + 1)

end A358774

/-! ## A358774.P3001324666967789556

`filter[A368999(n+1), A358773(#)]`
-/

namespace A358774.P3001324666967789556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368999 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358773 (f1 j).toNat = 1) n)

end

end A358774.P3001324666967789556

namespace A358774

/-- `filter[A368999(n+1), A358773(#)]` -/
def P3001324666967789556.Spec : Prop :=
  ∀ n, P3001324666967789556.a n = A358774 (n + 1)

end A358774

/-! ## A358774.P4126671837844147043

`filter[A257586(n+1), A358773(#)]`
-/

namespace A358774.P4126671837844147043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257586 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358773 (f1 j).toNat = 1) n)

end

end A358774.P4126671837844147043

namespace A358774

/-- `filter[A257586(n+1), A358773(#)]` -/
def P4126671837844147043.Spec : Prop :=
  ∀ n, P4126671837844147043.a n = A358774 (n + 1)

end A358774

/-! ## A358774.P2365460685042985785

`filter[A089229(n+1), A358773(#)]`
-/

namespace A358774.P2365460685042985785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089229 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358773 (f1 j).toNat = 1) n)

end

end A358774.P2365460685042985785

namespace A358774

/-- `filter[A089229(n+1), A358773(#)]` -/
def P2365460685042985785.Spec : Prop :=
  ∀ n, P2365460685042985785.a n = A358774 (n + 1)

end A358774

/-! ## A358774.P9765037409396442443

`filter[A139118(n+1), A358773(#)]`
-/

namespace A358774.P9765037409396442443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139118 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358773 (f1 j).toNat = 1) n)

end

end A358774.P9765037409396442443

namespace A358774

/-- `filter[A139118(n+1), A358773(#)]` -/
def P9765037409396442443.Spec : Prop :=
  ∀ n, P9765037409396442443.a n = A358774 (n + 1)

end A358774

/-! ## A358774.P8163656367026329610

`filter[A268388(n+1), A358773(#)]`
-/

namespace A358774.P8163656367026329610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268388 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358773 (f1 j).toNat = 1) n)

end

end A358774.P8163656367026329610

namespace A358774

/-- `filter[A268388(n+1), A358773(#)]` -/
def P8163656367026329610.Spec : Prop :=
  ∀ n, P8163656367026329610.a n = A358774 (n + 1)

end A358774

/-! ## A358774.P14822317807964120122

`filter[A080257(n+1), A358773(#)]`
-/

namespace A358774.P14822317807964120122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080257 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358773 (f1 j).toNat = 1) n)

end

end A358774.P14822317807964120122

namespace A358774

/-- `filter[A080257(n+1), A358773(#)]` -/
def P14822317807964120122.Spec : Prop :=
  ∀ n, P14822317807964120122.a n = A358774 (n + 1)

end A358774

/-! ## A358774.P11707859179153326168

`filter[A220571(n+1), A358773(#)]`
-/

namespace A358774.P11707859179153326168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220571 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358773 (f1 j).toNat = 1) n)

end

end A358774.P11707859179153326168

namespace A358774

/-- `filter[A220571(n+1), A358773(#)]` -/
def P11707859179153326168.Spec : Prop :=
  ∀ n, P11707859179153326168.a n = A358774 (n + 1)

end A358774

/-! ## A358774.P15123450046071760747

`filter[A138592(n+1), A358773(#)]`
-/

namespace A358774.P15123450046071760747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138592 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358773 (f1 j).toNat = 1) n)

end

end A358774.P15123450046071760747

namespace A358774

/-- `filter[A138592(n+1), A358773(#)]` -/
def P15123450046071760747.Spec : Prop :=
  ∀ n, P15123450046071760747.a n = A358774 (n + 1)

end A358774

/-! ## A358774.P14683989712648491322

`filter[A343311(n+1), A358773(#)]`
-/

namespace A358774.P14683989712648491322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343311 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358773 (f1 j).toNat = 1) n)

end

end A358774.P14683989712648491322

namespace A358774

/-- `filter[A343311(n+1), A358773(#)]` -/
def P14683989712648491322.Spec : Prop :=
  ∀ n, P14683989712648491322.a n = A358774 (n + 1)

end A358774

/-!
# A358775: a(n) = 1 if the prime factorization of n has an even number of prime factors that sum to an odd number, otherwise 0.

The programs for A358775, the canonical program `A358775.P186316073311137484` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358775 has offset 1).

The definition of A358775 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358775.P186316073311137484

`A065043(n+1)-A353374(n+1)`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A358775

/-- `A065043(n+1)-A353374(n+1)` -/
def P186316073311137484.Spec : Prop :=
  ∀ n, P186316073311137484.a n = A358775 (n + 1)

theorem P186316073311137484.correct : P186316073311137484.Spec := by
  intro n
  simp only [A358775, Nat.add_sub_cancel]

end A358775

/-! ## A358775.P9071874509669029452

`A065043(n+1)*(1-A356163(n+1))`
-/

namespace A358775.P9071874509669029452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065043 (n + 1) * (1 - A356163 (n + 1))

end

end A358775.P9071874509669029452

namespace A358775

/-- `A065043(n+1)*(1-A356163(n+1))` -/
def P9071874509669029452.Spec : Prop :=
  ∀ n, P9071874509669029452.a n = A358775 (n + 1)

end A358775

/-! ## A358775.P2815960391279978696

`A065043(n+1)*A000035(A007814(n+1))`
-/

namespace A358775.P2815960391279978696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065043 (n + 1) * A000035 (A007814 (n + 1)).toNat

end

end A358775.P2815960391279978696

namespace A358775

/-- `A065043(n+1)*A000035(A007814(n+1))` -/
def P2815960391279978696.Spec : Prop :=
  ∀ n, P2815960391279978696.a n = A358775 (n + 1)

end A358775

/-! ## A358775.P2348874587666742614

`log2(gcd(val(n+1, 2)%2+1, ∑{e}[n+1, #]))`
-/

namespace A358775.P2348874587666742614
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.gcd (SequenceMachineLib.valuation (n + 1) 2 % 2 + 1) (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℝ)

end

end A358775.P2348874587666742614

namespace A358775

/-- `log2(gcd(val(n+1, 2)%2+1, ∑{e}[n+1, #]))` -/
def P2348874587666742614.Spec : Prop :=
  ∀ n, P2348874587666742614.a n = (A358775 (n + 1) : ℝ)

end A358775

/-! ## A358775.P3667094526374693293

`((∑{e}[n+1, #]-1)*∑{p}[n+1, #*val(n+1, #)])%2`
-/

namespace A358775.P3667094526374693293
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) - 1) * ((∑ p ∈ Nat.primeFactors (f2 n), p * SequenceMachineLib.valuation (n + 1) p : ℕ) : ℤ)) 2

end

end A358775.P3667094526374693293

namespace A358775

/-- `((∑{e}[n+1, #]-1)*∑{p}[n+1, #*val(n+1, #)])%2` -/
def P3667094526374693293.Spec : Prop :=
  ∀ n, P3667094526374693293.a n = A358775 (n + 1)

end A358775

/-! ## A358775.P18358566646549967154

`and(1, (∑{e}[n+1, #]-1)*∑{p}[n+1, #*val(n+1, #)])`
-/

namespace A358775.P18358566646549967154
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 ((((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) - 1) * ((∑ p ∈ Nat.primeFactors (f2 n), p * SequenceMachineLib.valuation (n + 1) p : ℕ) : ℤ))

end

end A358775.P18358566646549967154

namespace A358775

/-- `and(1, (∑{e}[n+1, #]-1)*∑{p}[n+1, #*val(n+1, #)])` -/
def P18358566646549967154.Spec : Prop :=
  ∀ n, P18358566646549967154.a n = A358775 (n + 1)

end A358775

/-! ## A358775.P8202068714466816221

`A353374(6*(n+1))`
-/

namespace A358775.P8202068714466816221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353374 (6 * (n + 1))

end

end A358775.P8202068714466816221

namespace A358775

/-- `A353374(6*(n+1))` -/
def P8202068714466816221.Spec : Prop :=
  ∀ n, P8202068714466816221.a n = A358775 (n + 1)

end A358775

/-! ## A358775.P6207282423448833903

`A356174(n+1)%2`
-/

namespace A358775.P6207282423448833903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A356174 (n + 1)) 2

end

end A358775.P6207282423448833903

namespace A358775

/-- `A356174(n+1)%2` -/
def P6207282423448833903.Spec : Prop :=
  ∀ n, P6207282423448833903.a n = A358775 (n + 1)

end A358775

/-! ## A358775.P9668320392025114676

`Δ[fp[A358776(n+1)]]`
-/

namespace A358775.P9668320392025114676
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358776 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A358775.P9668320392025114676

namespace A358775

/-- `Δ[fp[A358776(n+1)]]` -/
def P9668320392025114676.Spec : Prop :=
  ∀ n, P9668320392025114676.a n = A358775 (n + 1)

end A358775

/-! ## A358775.P5480256784629372809

`log2(gcd(val(n+1, 2)%2+1, A001222(n+1)))`
-/

namespace A358775.P5480256784629372809
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Int.gcd ((SequenceMachineLib.valuation (n + 1) 2 % 2 + 1 : ℕ) : ℤ) (A001222 (n + 1)) : ℝ)

end

end A358775.P5480256784629372809

namespace A358775

/-- `log2(gcd(val(n+1, 2)%2+1, A001222(n+1)))` -/
def P5480256784629372809.Spec : Prop :=
  ∀ n, P5480256784629372809.a n = (A358775 (n + 1) : ℝ)

end A358775

/-! ## A358775.P12400110004841089417

`A177063(A079065(n+1))`
-/

namespace A358775.P12400110004841089417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177063 (A079065 (n + 1)).toNat

end

end A358775.P12400110004841089417

namespace A358775

/-- `A177063(A079065(n+1))` -/
def P12400110004841089417.Spec : Prop :=
  ∀ n, P12400110004841089417.a n = A358775 (n + 1)

end A358775

/-! ## A358775.P12428617443347334192

`A000035(A356174(n+1))`
-/

namespace A358775.P12428617443347334192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A356174 (n + 1)).toNat

end

end A358775.P12428617443347334192

namespace A358775

/-- `A000035(A356174(n+1))` -/
def P12428617443347334192.Spec : Prop :=
  ∀ n, P12428617443347334192.a n = A358775 (n + 1)

end A358775

/-! ## A358775.P11857959468858087341

`A369965(A066990(n+1))`
-/

namespace A358775.P11857959468858087341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369965 (A066990 (n + 1)).toNat

end

end A358775.P11857959468858087341

namespace A358775

/-- `A369965(A066990(n+1))` -/
def P11857959468858087341.Spec : Prop :=
  ∀ n, P11857959468858087341.a n = A358775 (n + 1)

end A358775

/-! ## A358775.P15431665035373644900

`A065043(n+1)*A096268(n)`
-/

namespace A358775.P15431665035373644900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065043 (n + 1) * A096268 n

end

end A358775.P15431665035373644900

namespace A358775

/-- `A065043(n+1)*A096268(n)` -/
def P15431665035373644900.Spec : Prop :=
  ∀ n, P15431665035373644900.a n = A358775 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15431665035373644900.correct : P15431665035373644900.Spec := by
  intro n
  simp only [A358775, Nat.add_sub_cancel, A358775.P15431665035373644900.a, A358775.P186316073311137484.a, A065043, A065043.P15027714353296076488.a, A096268, A096268.P10327595005272142114.a, A353374, A353374.P4573974283751582701.a, A007421, A007421.P6096517627125049268.a, A035263, A035263.P6825362395192920526.a, A000035, A000035.P2023072528413494694.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A001511, A001511.P17146462531039486101.a, A006519, A006519.P10435570611646570274.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A358775

/-! ## A358775.P9899621451859436516

`A065043(n+1)*A231600(n)`
-/

namespace A358775.P9899621451859436516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065043 (n + 1) * A231600 n

end

end A358775.P9899621451859436516

namespace A358775

/-- `A065043(n+1)*A231600(n)` -/
def P9899621451859436516.Spec : Prop :=
  ∀ n, P9899621451859436516.a n = A358775 (n + 1)

end A358775

/-! ## A358775.P13515512621876162662

`A039963(n)*A353555(n+1)`
-/

namespace A358775.P13515512621876162662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039963 n * A353555 (n + 1)

end

end A358775.P13515512621876162662

namespace A358775

/-- `A039963(n)*A353555(n+1)` -/
def P13515512621876162662.Spec : Prop :=
  ∀ n, P13515512621876162662.a n = A358775 (n + 1)

end A358775

/-! ## A358775.P17384508233533038005

`A096268(n*A353555(n+1))`
-/

namespace A358775.P17384508233533038005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096268 ((n : ℤ) * A353555 (n + 1)).toNat

end

end A358775.P17384508233533038005

namespace A358775

/-- `A096268(n*A353555(n+1))` -/
def P17384508233533038005.Spec : Prop :=
  ∀ n, P17384508233533038005.a n = A358775 (n + 1)

end A358775

/-! ## A358775.P8536092322145381524

`A096268(n)*A353669(n+1)`
-/

namespace A358775.P8536092322145381524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096268 n * A353669 (n + 1)

end

end A358775.P8536092322145381524

namespace A358775

/-- `A096268(n)*A353669(n+1)` -/
def P8536092322145381524.Spec : Prop :=
  ∀ n, P8536092322145381524.a n = A358775 (n + 1)

end A358775

/-! ## A358775.P715392431596976317

`A101669(n*A353555(n+1))`
-/

namespace A358775.P715392431596976317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101669 ((n : ℤ) * A353555 (n + 1)).toNat

end

end A358775.P715392431596976317

namespace A358775

/-- `A101669(n*A353555(n+1))` -/
def P715392431596976317.Spec : Prop :=
  ∀ n, P715392431596976317.a n = A358775 (n + 1)

end A358775

/-! ## A358775.P17616842383311873076

`A101674(n*A353555(n+1))`
-/

namespace A358775.P17616842383311873076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101674 ((n : ℤ) * A353555 (n + 1)).toNat

end

end A358775.P17616842383311873076

namespace A358775

/-- `A101674(n*A353555(n+1))` -/
def P17616842383311873076.Spec : Prop :=
  ∀ n, P17616842383311873076.a n = A358775 (n + 1)

end A358775

/-!
# A358776: Positive integers with an even number of prime factors (counting repetitions) that sum to an odd number.

The programs for A358776, the canonical program `A358776.P5160008666837522864` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358776 has offset 1).

The definition of A358776 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5132 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A358776.P6096435564438552281

`filter[2*(1+n), A358775(#)]`
-/

namespace A358776.P6096435564438552281
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358775 (f1 j) = 1) n)

end

end A358776.P6096435564438552281

namespace A358776

/-- `filter[2*(1+n), A358775(#)]` -/
def P6096435564438552281.Spec : Prop :=
  ∀ n, (P6096435564438552281.a n : ℤ) = A358776 (n + 1)

end A358776

/-! ## A358776.P6355825939878459958

`lt[0, A358775(n+1)]+1`
-/

namespace A358776.P6355825939878459958
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358775 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A358776.P6355825939878459958

namespace A358776

/-- `lt[0, A358775(n+1)]+1` -/
def P6355825939878459958.Spec : Prop :=
  ∀ n, (P6355825939878459958.a n : ℤ) = A358776 (n + 1)

end A358776

/-! ## A358776.P917725019265007296

`filter[A063745(n+1), A359832(#)]`
-/

namespace A358776.P917725019265007296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063745 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359832 (f1 j).toNat = 1) n)

end

end A358776.P917725019265007296

namespace A358776

/-- `filter[A063745(n+1), A359832(#)]` -/
def P917725019265007296.Spec : Prop :=
  ∀ n, P917725019265007296.a n = A358776 (n + 1)

end A358776

/-! ## A358776.P1078441571354463072

`filter[A036348(n+1), A065043(#)]`
-/

namespace A358776.P1078441571354463072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036348 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A065043 (f1 j).toNat = 1) n)

end

end A358776.P1078441571354463072

namespace A358776

/-- `filter[A036348(n+1), A065043(#)]` -/
def P1078441571354463072.Spec : Prop :=
  ∀ n, P1078441571354463072.a n = A358776 (n + 1)

end A358776

/-! ## A358776.P9879851815671322837

`filter[A036348(n+1), A217586(#)]`
-/

namespace A358776.P9879851815671322837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036348 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A217586 (f1 j).toNat = 1) n)

end

end A358776.P9879851815671322837

namespace A358776

/-- `filter[A036348(n+1), A217586(#)]` -/
def P9879851815671322837.Spec : Prop :=
  ∀ n, P9879851815671322837.a n = A358776 (n + 1)

end A358776

/-! ## A358776.P16319492854877801535

`filter[A036348(n+1), A353555(#)]`
-/

namespace A358776.P16319492854877801535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036348 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353555 (f1 j).toNat = 1) n)

end

end A358776.P16319492854877801535

namespace A358776

/-- `filter[A036348(n+1), A353555(#)]` -/
def P16319492854877801535.Spec : Prop :=
  ∀ n, P16319492854877801535.a n = A358776 (n + 1)

end A358776

/-! ## A358776.P9010509074719233681

`filter[A036348(n+1), A353669(#)]`
-/

namespace A358776.P9010509074719233681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036348 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353669 (f1 j).toNat = 1) n)

end

end A358776.P9010509074719233681

namespace A358776

/-- `filter[A036348(n+1), A353669(#)]` -/
def P9010509074719233681.Spec : Prop :=
  ∀ n, P9010509074719233681.a n = A358776 (n + 1)

end A358776

/-! ## A358776.P13384900801492214296

`filter[A036348(n+1), A359832(#)]`
-/

namespace A358776.P13384900801492214296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036348 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359832 (f1 j).toNat = 1) n)

end

end A358776.P13384900801492214296

namespace A358776

/-- `filter[A036348(n+1), A359832(#)]` -/
def P13384900801492214296.Spec : Prop :=
  ∀ n, P13384900801492214296.a n = A358776 (n + 1)

end A358776

/-! ## A358776.P1285689359561550156

`∩[A036348(n+1), A063745(n+1)]`
-/

namespace A358776.P1285689359561550156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036348 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063745 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358776.P1285689359561550156

namespace A358776

/-- `∩[A036348(n+1), A063745(n+1)]` -/
def P1285689359561550156.Spec : Prop :=
  ∀ n, (P1285689359561550156.a n : ℤ) = A358776 (n + 1)

end A358776

/-! ## A358776.P9950832356910538647

`filter[A036554(n+1), A065043(#)]`
-/

namespace A358776.P9950832356910538647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036554 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A065043 (f1 j).toNat = 1) n)

end

end A358776.P9950832356910538647

namespace A358776

/-- `filter[A036554(n+1), A065043(#)]` -/
def P9950832356910538647.Spec : Prop :=
  ∀ n, P9950832356910538647.a n = A358776 (n + 1)

end A358776

/-! ## A358776.P15618973274480082615

`filter[A036554(n+1), A353555(#)]`
-/

namespace A358776.P15618973274480082615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036554 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353555 (f1 j).toNat = 1) n)

end

end A358776.P15618973274480082615

namespace A358776

/-- `filter[A036554(n+1), A353555(#)]` -/
def P15618973274480082615.Spec : Prop :=
  ∀ n, P15618973274480082615.a n = A358776 (n + 1)

end A358776

/-! ## A358776.P5160008666837522864

`filter[A036554(n+1), A353669(#)]`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A358776

/-- `filter[A036554(n+1), A353669(#)]` -/
def P5160008666837522864.Spec : Prop :=
  ∀ n, P5160008666837522864.a n = A358776 (n + 1)

theorem P5160008666837522864.correct : P5160008666837522864.Spec := by
  intro n
  simp only [A358776, Nat.add_sub_cancel]

end A358776

/-! ## A358776.P12616331289095437758

`∩[A036348(n+1), A036554(n+1)]`
-/

namespace A358776.P12616331289095437758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036348 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036554 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358776.P12616331289095437758

namespace A358776

/-- `∩[A036348(n+1), A036554(n+1)]` -/
def P12616331289095437758.Spec : Prop :=
  ∀ n, (P12616331289095437758.a n : ℤ) = A358776 (n + 1)

end A358776

/-! ## A358776.P7685281379917971262

`∩[A036554(n+1), A063745(n+1)]`
-/

namespace A358776.P7685281379917971262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036554 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063745 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358776.P7685281379917971262

namespace A358776

/-- `∩[A036554(n+1), A063745(n+1)]` -/
def P7685281379917971262.Spec : Prop :=
  ∀ n, (P7685281379917971262.a n : ℤ) = A358776 (n + 1)

end A358776

/-! ## A358776.P2217398167183730123

`filter[A036350(n+1), A065043(#)]`
-/

namespace A358776.P2217398167183730123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036350 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A065043 (f1 j).toNat = 1) n)

end

end A358776.P2217398167183730123

namespace A358776

/-- `filter[A036350(n+1), A065043(#)]` -/
def P2217398167183730123.Spec : Prop :=
  ∀ n, P2217398167183730123.a n = A358776 (n + 1)

end A358776

/-! ## A358776.P9092569275960151665

`filter[A036350(n+1), A217586(#)]`
-/

namespace A358776.P9092569275960151665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036350 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A217586 (f1 j).toNat = 1) n)

end

end A358776.P9092569275960151665

namespace A358776

/-- `filter[A036350(n+1), A217586(#)]` -/
def P9092569275960151665.Spec : Prop :=
  ∀ n, P9092569275960151665.a n = A358776 (n + 1)

end A358776

/-! ## A358776.P15652749106328292734

`∩[A036350(n+1), A036554(n+1)]`
-/

namespace A358776.P15652749106328292734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036350 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036554 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358776.P15652749106328292734

namespace A358776

/-- `∩[A036350(n+1), A036554(n+1)]` -/
def P15652749106328292734.Spec : Prop :=
  ∀ n, (P15652749106328292734.a n : ℤ) = A358776 (n + 1)

end A358776

/-! ## A358776.P8700170637136129198

`∩[A036350(n+1), A063745(n+1)]`
-/

namespace A358776.P8700170637136129198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036350 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063745 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358776.P8700170637136129198

namespace A358776

/-- `∩[A036350(n+1), A063745(n+1)]` -/
def P8700170637136129198.Spec : Prop :=
  ∀ n, (P8700170637136129198.a n : ℤ) = A358776 (n + 1)

end A358776

/-! ## A358776.P3457961965618551954

`∩[A036348(n+1), A119899(n+1)]`
-/

namespace A358776.P3457961965618551954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036348 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119899 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358776.P3457961965618551954

namespace A358776

/-- `∩[A036348(n+1), A119899(n+1)]` -/
def P3457961965618551954.Spec : Prop :=
  ∀ n, (P3457961965618551954.a n : ℤ) = A358776 (n + 1)

end A358776

/-! ## A358776.P4694186482998973367

`∩[A036350(n+1), A119899(n+1)]`
-/

namespace A358776.P4694186482998973367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036350 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119899 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A358776.P4694186482998973367

namespace A358776

/-- `∩[A036350(n+1), A119899(n+1)]` -/
def P4694186482998973367.Spec : Prop :=
  ∀ n, (P4694186482998973367.a n : ℤ) = A358776 (n + 1)

end A358776

/-!
# A358777: Dirichlet inverse of A353557, the characteristic function of odd numbers with an even number of prime factors (counted with multiplicity).

The programs for A358777, there is no canonical definition to state claims against.
-/

/-! ## A358777.P2481914713655612342

`A065043(n+1)*A359773(n+1)`
-/

namespace A358777.P2481914713655612342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065043 (n + 1) * A359773 (n + 1)

end

end A358777.P2481914713655612342

/-! ## A358777.P8670452241431443079

`A353557(n+1)*A359763(n+1)`
-/

namespace A358777.P8670452241431443079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353557 (n + 1) * A359763 (n + 1)

end

end A358777.P8670452241431443079

/-! ## A358777.P5067322863755221897

`A353557(n+1)*A359814(n+1)`
-/

namespace A358777.P5067322863755221897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353557 (n + 1) * A359814 (n + 1)

end

end A358777.P5067322863755221897

/-! ## A358777.P7257768287129149484

`∑{d}[n+1, A369454(#)]`
-/

namespace A358777.P7257768287129149484
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A369454 d

end

end A358777.P7257768287129149484

/-! ## A358777.P5325630267260419623

`-A359773(2*(n+1))`
-/

namespace A358777.P5325630267260419623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A359773 (2 * (n + 1))

end

end A358777.P5325630267260419623

/-! ## A358777.P9709920471713738895

`A359780(n^(n%2)+n)`
-/

namespace A358777.P9709920471713738895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359780 (n ^ (n % 2) + n)

end

end A358777.P9709920471713738895

/-! ## A358777.P1165473726597881510

`∑[(-1)^n]*A359823(n+1)`
-/

namespace A358777.P1165473726597881510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A359823 (n + 1)

end

end A358777.P1165473726597881510

/-! ## A358777.P15115597368543194057

`∑{d}[n+1, #*A378526((n+1)/#)]`
-/

namespace A358777.P15115597368543194057
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A378526 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A358777.P15115597368543194057

/-! ## A358777.P9445164307123954161

`A359763(A141310(n))`
-/

namespace A358777.P9445164307123954161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359763 (A141310 n).toNat

end

end A358777.P9445164307123954161

/-! ## A358777.P10082237413697358285

`A359773(A022998(n+1))`
-/

namespace A358777.P10082237413697358285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359773 (A022998 (n + 1)).toNat

end

end A358777.P10082237413697358285

/-! ## A358777.P11895123215501558892

`A369974(A066070(n+1))`
-/

namespace A358777.P11895123215501558892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369974 (A066070 (n + 1)).toNat

end

end A358777.P11895123215501558892

/-! ## A358777.P15240556509846528483

`A059841(n)*A359763(n+1)`
-/

namespace A358777.P15240556509846528483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n * A359763 (n + 1)

end

end A358777.P15240556509846528483

/-! ## A358777.P3495175070206146258

`A059841(n)*A359773(n+1)`
-/

namespace A358777.P3495175070206146258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n * A359773 (n + 1)

end

end A358777.P3495175070206146258

/-! ## A358777.P8697371260858309688

`A059841(n)*A359780(n+1)`
-/

namespace A358777.P8697371260858309688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n * A359780 (n + 1)

end

end A358777.P8697371260858309688

/-! ## A358777.P13351498261083926934

`A059841(n)*A359814(n+1)`
-/

namespace A358777.P13351498261083926934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n * A359814 (n + 1)

end

end A358777.P13351498261083926934

/-! ## A358777.P9421871542617091460

`A059841(n)*A359815(n+1)`
-/

namespace A358777.P9421871542617091460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n * A359815 (n + 1)

end

end A358777.P9421871542617091460

/-! ## A358777.P1104318774914620391

`A166698(n+1)*A359780(n+1)`
-/

namespace A358777.P1104318774914620391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166698 (n + 1) * A359780 (n + 1)

end

end A358777.P1104318774914620391

/-! ## A358777.P6944872088739276087

`A166698(n+1)*A359814(n+1)`
-/

namespace A358777.P6944872088739276087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166698 (n + 1) * A359814 (n + 1)

end

end A358777.P6944872088739276087

/-! ## A358777.P459721639689896713

`A353557(n+1)*A359773(n+1)`
-/

namespace A358777.P459721639689896713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353557 (n + 1) * A359773 (n + 1)

end

end A358777.P459721639689896713

/-! ## A358777.P15404177841653458937

`A353557(n+1)*A359815(n+1)`
-/

namespace A358777.P15404177841653458937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353557 (n + 1) * A359815 (n + 1)

end

end A358777.P15404177841653458937

/-!
# A358778: Positions of positive terms in A358777, which is the Dirichlet inverse of A353557.

The programs for A358778, there is no canonical definition to state claims against.
-/

/-! ## A358778.P7296067507001975851

`(3*A046316(n+1))%A053600(n+1)`
-/

namespace A358778.P7296067507001975851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (3 * A046316 (n + 1)) (A053600 (n + 1))

end

end A358778.P7296067507001975851

/-! ## A358778.P18347671045890420032

`A046317(n+1)^A056975(18^∑{e}[n+1, #])`
-/

namespace A358778.P18347671045890420032
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046317 (n + 1) : ℚ) ^ (A056975 (18 ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) : ℤ)

end

end A358778.P18347671045890420032

/-! ## A358778.P16841477457799834313

`A046317(n+1)^A323410(A000079(n))`
-/

namespace A358778.P16841477457799834313
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046317 (n + 1) : ℚ) ^ (A323410 (A000079 n).toNat : ℤ)

end

end A358778.P16841477457799834313

/-! ## A358778.P802075534728226651

`A046317(n+1)%A001248(A005915(n))`
-/

namespace A358778.P802075534728226651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A046317 (n + 1)) (A001248 (A005915 n).toNat)

end

end A358778.P802075534728226651

/-! ## A358778.P16638390577548021938

`A046317(n+1)^A055396(A000079(n))`
-/

namespace A358778.P16638390577548021938
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046317 (n + 1) : ℚ) ^ (A055396 (A000079 n).toNat : ℤ)

end

end A358778.P16638390577548021938

/-!
# A358779: a(n) is the maximal absolute value of the determinant of an n X n symmetric matrix using all the integers from 0 to n*(n + 1)/2 - 1.

The programs for A358779, there is no canonical definition to state claims against.
-/

/-! ## A358779.P10634698257372418345

`max(abs(A358806(n)), A358807(n))`
-/

namespace A358779.P10634698257372418345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max |A358806 n| (A358807 n)

end

end A358779.P10634698257372418345

/-!
# A358780: Dirichlet g.f.: zeta(s) * zeta(2*s) * zeta(3*s) * zeta(4*s).

The programs for A358780, the canonical program `A358780.P16925951259113054868` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358780 has offset 1).

The definition of A358780 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A358780.P16925951259113054868

`∏{e}[n+1, A001400(#)]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A358780

/-- `∏{e}[n+1, A001400(#)]` -/
def P16925951259113054868.Spec : Prop :=
  ∀ n, P16925951259113054868.a n = A358780 (n + 1)

theorem P16925951259113054868.correct : P16925951259113054868.Spec := by
  intro n
  simp only [A358780, Nat.add_sub_cancel]

end A358780

/-! ## A358780.P6982780169502622823

`∑{d}[n+1, A063775(#)*A370256((n+1)/#)]`
-/

namespace A358780.P6982780169502622823
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A063775 d * A370256 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A358780.P6982780169502622823

namespace A358780

/-- `∑{d}[n+1, A063775(#)*A370256((n+1)/#)]` -/
def P6982780169502622823.Spec : Prop :=
  ∀ n, P6982780169502622823.a n = A358780 (n + 1)

end A358780

/-! ## A358780.P6401301428852258934

`∏{e}[n+1, A077610(A008288(2^#))]`
-/

namespace A358780.P6401301428852258934
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A077610 (A008288 (2 ^ Nat.factorization (f1 n) p)).toNat

end

end A358780.P6401301428852258934

namespace A358780

/-- `∏{e}[n+1, A077610(A008288(2^#))]` -/
def P6401301428852258934.Spec : Prop :=
  ∀ n, P6401301428852258934.a n = A358780 (n + 1)

end A358780

/-! ## A358780.P9691350861592699007

`∏{e}[n+1, A003277(#)]-A056975(A294875(n+1))`
-/

namespace A358780.P9691350861592699007
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A003277 (Nat.factorization (f1 n) p) - A056975 (A294875 (n + 1)).toNat

end

end A358780.P9691350861592699007

namespace A358780

/-- `∏{e}[n+1, A003277(#)]-A056975(A294875(n+1))` -/
def P9691350861592699007.Spec : Prop :=
  ∀ n, P9691350861592699007.a n = A358780 (n + 1)

end A358780

/-! ## A358780.P1738859876394441450

`∏{e}[n+1, A005180(#)]-A056975(A294875(n+1))`
-/

namespace A358780.P1738859876394441450
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A005180 (Nat.factorization (f1 n) p) - A056975 (A294875 (n + 1)).toNat

end

end A358780.P1738859876394441450

namespace A358780

/-- `∏{e}[n+1, A005180(#)]-A056975(A294875(n+1))` -/
def P1738859876394441450.Spec : Prop :=
  ∀ n, P1738859876394441450.a n = A358780 (n + 1)

end A358780

/-! ## A358780.P4100584698670481461

`A181819(A003557(n+1))-A056975(A294875(n+1))`
-/

namespace A358780.P4100584698670481461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181819 (A003557 (n + 1)).toNat - A056975 (A294875 (n + 1)).toNat

end

end A358780.P4100584698670481461

namespace A358780

/-- `A181819(A003557(n+1))-A056975(A294875(n+1))` -/
def P4100584698670481461.Spec : Prop :=
  ∀ n, P4100584698670481461.a n = A358780 (n + 1)

end A358780

/-! ## A358780.P18149423712392546821

`A181819(A295658((n+1)²))-A056975(A294875(n+1))`
-/

namespace A358780.P18149423712392546821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181819 (A295658 ((n + 1) ^ 2)).toNat - A056975 (A294875 (n + 1)).toNat

end

end A358780.P18149423712392546821

namespace A358780

/-- `A181819(A295658((n+1)²))-A056975(A294875(n+1))` -/
def P18149423712392546821.Spec : Prop :=
  ∀ n, P18149423712392546821.a n = A358780 (n + 1)

end A358780

/-! ## A358780.P13369905044389835014

`A071520(A000688(n+1)%A361108(n+2))`
-/

namespace A358780.P13369905044389835014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071520 (Int.tmod (A000688 (n + 1)) (A361108 (n + 2))).toNat

end

end A358780.P13369905044389835014

namespace A358780

/-- `A071520(A000688(n+1)%A361108(n+2))` -/
def P13369905044389835014.Spec : Prop :=
  ∀ n, P13369905044389835014.a n = A358780 (n + 1)

end A358780

/-! ## A358780.P8420347767568096971

`∏{e}[A057918((n+2)²), A054639(#)]`
-/

namespace A358780.P8420347767568096971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057918 ((n + 2) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A054639 (Nat.factorization (f1 n).natAbs p)

end

end A358780.P8420347767568096971

namespace A358780

/-- `∏{e}[A057918((n+2)²), A054639(#)]` -/
def P8420347767568096971.Spec : Prop :=
  ∀ n, P8420347767568096971.a n = A358780 (n + 1)

end A358780

/-! ## A358780.P4930455044647330078

`A255231(lcm(5, n+1))`
-/

namespace A358780.P4930455044647330078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255231 (Nat.lcm 5 (n + 1))

end

end A358780.P4930455044647330078

namespace A358780

/-- `A255231(lcm(5, n+1))` -/
def P4930455044647330078.Spec : Prop :=
  ∀ n, P4930455044647330078.a n = A358780 (n + 1)

end A358780

/-!
# A358781: Number of multiset partitions of [1,1,1,1,2,2,2,2,...,n,n,n,n] into nonempty multisets.

The programs for A358781, there is no canonical definition to state claims against.
-/

/-! ## A358781.P9722862216295235745

`A219727(eq[4, A002262(n)])`
-/

namespace A358781.P9722862216295235745
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219727 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A358781.P9722862216295235745

/-!
# A358782: The number of regions formed when every pair of n points, placed at the vertices of a regular n-gon, are connected by a circle and where the points lie at the ends of the circle's diameter.

The programs for A358782, there is no canonical definition to state claims against.
-/

/-! ## A358782.P901053320388309943

`A358783(n+2)-A358746(n+2)+1`
-/

namespace A358782.P901053320388309943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358783 (n + 2) - A358746 (n + 2) + 1

end

end A358782.P901053320388309943

/-! ## A358782.P11003971435037655725

`A358783(n+2)+A370976(n+2)-A370977(n+2)`
-/

namespace A358782.P11003971435037655725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358783 (n + 2) + (A370976 (n + 2) - A370977 (n + 2))

end

end A358782.P11003971435037655725

/-! ## A358782.P16933919263876893515

`A358783(n+2)+A370978(n+2)-A370979(n+2)`
-/

namespace A358782.P16933919263876893515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358783 (n + 2) + (A370978 (n + 2) - A370979 (n + 2))

end

end A358782.P16933919263876893515

/-! ## A358782.P5400418350684232154

`A358783(n+2)-A023443(A358746(n+2))`
-/

namespace A358782.P5400418350684232154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358783 (n + 2) - A023443 (A358746 (n + 2)).toNat

end

end A358782.P5400418350684232154

/-!
# A358783: The number of edges formed when every pair of n points, placed at the vertices of a regular n-gon, are connected by a circle and where the points lie at the ends of the circle's diameter.

The programs for A358783, there is no canonical definition to state claims against.
-/

/-! ## A358783.P8068950648413221676

`A358746(n+2)+A358782(n+2)-1`
-/

namespace A358783.P8068950648413221676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358746 (n + 2) + A358782 (n + 2) - 1

end

end A358783.P8068950648413221676

/-! ## A358783.P13815014603337198245

`A358782(n+2)+A370977(n+2)-A370976(n+2)`
-/

namespace A358783.P13815014603337198245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358782 (n + 2) + (A370977 (n + 2) - A370976 (n + 2))

end

end A358783.P13815014603337198245

/-! ## A358783.P17640768691979138471

`A358782(n+2)+A370979(n+2)-A370978(n+2)`
-/

namespace A358783.P17640768691979138471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358782 (n + 2) + (A370979 (n + 2) - A370978 (n + 2))

end

end A358783.P17640768691979138471

/-! ## A358783.P6120637405005304381

`A358746(n+2)+A023443(A358782(n+2))`
-/

namespace A358783.P6120637405005304381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358746 (n + 2) + A023443 (A358782 (n + 2)).toNat

end

end A358783.P6120637405005304381

/-! ## A358783.P12135355088891624475

`A052928(A358782(n+2)+A358746(n+2))`
-/

namespace A358783.P12135355088891624475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052928 (A358782 (n + 2) + A358746 (n + 2)).toNat

end

end A358783.P12135355088891624475

/-!
# A358785: Number of cycles in the grid graph P_11 X P_n.

The programs for A358785, there is no canonical definition to state claims against.
-/

/-! ## A358785.P14426317210181843310

`A231829(A374011(1+n))`
-/

namespace A358785.P14426317210181843310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231829 (A374011 (1 + n)).toNat

end

end A358785.P14426317210181843310

/-!
# A358786: a(1) = 1. For n > 1, a(n) is least novel k != n such that rad(k) = rad(n) and either k | n or n | k, where rad is A007947.

The programs for A358786, there is no canonical definition to state claims against.
-/

/-! ## A358786.P6428898395884133829

`A336643(A285109(n+1))*A350390(n+1)`
-/

namespace A358786.P6428898395884133829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336643 (A285109 (n + 1)).toNat * A350390 (n + 1)

end

end A358786.P6428898395884133829

/-! ## A358786.P3957689026536341606

`A053143(n+1)/A007913(A032742(n+1))`
-/

namespace A358786.P3957689026536341606
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053143 (n + 1) : ℚ) / (A007913 (A032742 (n + 1)).toNat : ℚ)

end

end A358786.P3957689026536341606

/-!
# A358788: Numbers k such that tau(k^2) + 2*sigma(k^2) and 2*tau(k^2) + sigma(k^2) are both prime.

The programs for A358788, there is no canonical definition to state claims against.
-/

/-! ## A358788.P15777632774289168239

`∑[gcd(A022553(n), A098322(2*n+1))]`
-/

namespace A358788.P15777632774289168239
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A022553 n) (A098322 (2 * n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A358788.P15777632774289168239

/-! ## A358788.P9165936829851199538

`eq[A001462(A327482(n+1)), A135664(n+1)]`
-/

namespace A358788.P9165936829851199538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001462 (A327482 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135664 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358788.P9165936829851199538

/-! ## A358788.P6421657915061421633

`eq[A025480(A298461(n+4)), A353353(n+1)]`
-/

namespace A358788.P6421657915061421633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A298461 (n + 4)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353353 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A358788.P6421657915061421633

/-!
# A358790: a(n) is the least prime p such that (2*n+1)^2 + p^2 is twice a prime.

The programs for A358790, there is no canonical definition to state claims against.
-/

/-! ## A358790.P651130808719017863

`A053669(lcm(8*∑{d}[n+1, #], ∑{d}[n+1, n+1+#]))`
-/

namespace A358790.P651130808719017863
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053669 (Nat.lcm (8 * (∑ d ∈ Nat.divisors (f1 n), d)) (∑ d ∈ Nat.divisors (f2 n), (n + 1 + d)))

end

end A358790.P651130808719017863

/-! ## A358790.P9459406972230530803

`A007978(4*∑{d}[n+1, #]*A244363(2*(n+2)))`
-/

namespace A358790.P9459406972230530803
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007978 (((4 * (∑ d ∈ Nat.divisors (f1 n), d) : ℕ) : ℤ) * A244363 (2 * (n + 2))).toNat

end

end A358790.P9459406972230530803

/-! ## A358790.P581506878319261684

`A020483(A308688(n+1))`
-/

namespace A358790.P581506878319261684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020483 (A308688 (n + 1)).toNat

end

end A358790.P581506878319261684

/-!
# A358791: a(n) = n!*Sum_{m=0..floor(n/2)} binomial(n,2*m)^(-1).

The programs for A358791, the canonical program `A358791.P11777005298523102462` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358791 has offset 0).

The definition of A358791 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358791.P11777005298523102462

`n!*∑{#}[floor(n/2), C(n, 2*#)^-1]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A358791

/-- `n!*∑{#}[floor(n/2), C(n, 2*#)^-1]` -/
def P11777005298523102462.Spec : Prop :=
  ∀ n, P11777005298523102462.a n = (A358791 n : ℚ)

end A358791

/-! ## A358791.P3422356880758660005

`∑{#}[floor(n/2), (n-2*#)!*(2*#)!]`
-/

namespace A358791.P3422356880758660005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.factorial ((n : ℤ) - (2 * k : ℤ)).toNat * Nat.factorial (2 * k)

end

end A358791.P3422356880758660005

namespace A358791

/-- `∑{#}[floor(n/2), (n-2*#)!*(2*#)!]` -/
def P3422356880758660005.Spec : Prop :=
  ∀ n, (P3422356880758660005.a n : ℤ) = A358791 n

end A358791

/-!
# A358793: Lexicographically earliest sequence of positive and unique integers such that 2*Sum_{k = 1..n} a(k) = Sum_{k = 1..n} a(a(k)) for n > 1 and a(1) = 1.

The programs for A358793, the canonical program `A358793.P8805738342434944397` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A358793 has offset 1).

The definition of A358793 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A358793.P8805738342434944397

`ogf((1+3x+7x^2+4x^3+7x^4+x^5+8x^6+3x^7-4x^8+2x^9-x^10+x^11-3x^12+x^14)/(1-x^3-x^6+x^9))`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A358793

/-- `ogf((1+3x+7x^2+4x^3+7x^4+x^5+8x^6+3x^7-4x^8+2x^9-x^10+x^11-3x^12+x^14)/(1-x^3-x^6+x^9))` -/
def P8805738342434944397.Spec : Prop :=
  ∀ n, P8805738342434944397.a n = A358793 (n + 1)

theorem P8805738342434944397.correct : P8805738342434944397.Spec := by
  intro n
  simp only [A358793, Nat.add_sub_cancel]

end A358793

/-!
# A358794: Number of Hamiltonian paths in P_7 X P_n.

The programs for A358794, there is no canonical definition to state claims against.
-/

/-! ## A358794.P7901901240794533901

`A332307(A374008(n+1))`
-/

namespace A358794.P7901901240794533901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332307 (A374008 (n + 1)).toNat

end

end A358794.P7901901240794533901

/-!
# A358795: Number of Hamiltonian paths in P_8 X P_n.

The programs for A358795, there is no canonical definition to state claims against.
-/

/-! ## A358795.P8945174934033888056

`A332307(A374009(n+1))`
-/

namespace A358795.P8945174934033888056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332307 (A374009 (n + 1)).toNat

end

end A358795.P8945174934033888056

/-!
# A358796: Number of Hamiltonian paths in P_9 X P_n.

The programs for A358796, there is no canonical definition to state claims against.
-/

/-! ## A358796.P11483465218435061045

`A332307(C(n+10, 2)-n)`
-/

namespace A358796.P11483465218435061045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332307 (Nat.choose (n + 10) 2 - n)

end

end A358796.P11483465218435061045

