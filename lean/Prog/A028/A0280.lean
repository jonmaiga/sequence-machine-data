import SequenceMachineLib.Basic
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C022
import Seq.B000.C028
import Seq.B000.C038
import Seq.B000.C039
import Seq.B001.C001
import Seq.B001.C010
import Seq.Opaque.C001
import Tactics.keepers_merged_references
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A028000: Expansion of 1/((1-2*x)*(1-6*x)*(1-9*x)*(1-11*x)).

The programs for A028000, there is no canonical definition to state claims against.
-/

/-! ## A028000.P14700504364724254914

`A020606(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A028000.P14700504364724254914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A020606 n + 2 * a (n - 1)

end

end A028000.P14700504364724254914

/-! ## A028000.P2444703341539524316

`2*A021294(n)-A021194(n)`
-/

namespace A028000.P2444703341539524316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021294 n - A021194 n

end

end A028000.P2444703341539524316

/-! ## A028000.P2763638983337845625

`2*A025953(n)-A025941(n)`
-/

namespace A028000.P2763638983337845625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025953 n - A025941 n

end

end A028000.P2763638983337845625

/-! ## A028000.P3274908025301960740

`(A028140(n)+A025981(n))/2`
-/

namespace A028000.P3274908025301960740
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028140 n + A025981 n : ℚ) / 2

end

end A028000.P3274908025301960740

/-! ## A028000.P13446729634943119943

`A021284(n)+A021314(n)-A021194(n)`
-/

namespace A028000.P13446729634943119943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021284 n + (A021314 n - A021194 n)

end

end A028000.P13446729634943119943

/-! ## A028000.P1396382944923808573

`A025952(n)+A025955(n)-A025941(n)`
-/

namespace A028000.P1396382944923808573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025952 n + (A025955 n - A025941 n)

end

end A028000.P1396382944923808573

/-! ## A028000.P5861721272678841782

`2*A028004(n)-A028023(n)`
-/

namespace A028000.P5861721272678841782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028004 n - A028023 n

end

end A028000.P5861721272678841782

/-!
# A028001: Expansion of 1/((1-2x)(1-6x)(1-9x)(1-12x)).

The programs for A028001, there is no canonical definition to state claims against.
-/

/-! ## A028001.P10863362743344423315

`6*a(n-1)+A016324(n)` with `a(0)=1`
-/

namespace A028001.P10863362743344423315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  6 * a (n - 1) + A016324 n

end

end A028001.P10863362743344423315

/-! ## A028001.P14991780648089192123

`a(n-1)+A020724(n)+a(n-1)` with `a(0)=1`
-/

namespace A028001.P14991780648089192123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A020724 n + a (n - 1))

end

end A028001.P14991780648089192123

/-! ## A028001.P7432175738091502256

`2*A016324(n)-A016306(n)`
-/

namespace A028001.P7432175738091502256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016324 n - A016306 n

end

end A028001.P7432175738091502256

/-! ## A028001.P11031072871057740382

`2*A025954(n)-A025942(n)`
-/

namespace A028001.P11031072871057740382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025954 n - A025942 n

end

end A028001.P11031072871057740382

/-! ## A028001.P5218799097430445117

`2*a(n-1)+A000244(n)*A016269(n)` with `a(0)=1`
-/

namespace A028001.P5218799097430445117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + A000244 n * A016269 n

end

end A028001.P5218799097430445117

/-! ## A028001.P13177969510819319548

`A025942(n)+A025954(n)-A025939(n)`
-/

namespace A028001.P13177969510819319548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025942 n + (A025954 n - A025939 n)

end

end A028001.P13177969510819319548

/-!
# A028002: Expansion of 1/((1-2*x)*(1-6*x)*(1-10*x)*(1-11*x)).

The programs for A028002, there is no canonical definition to state claims against.
-/

/-! ## A028002.P4568089514958192403

`A016325(n)+6*a(n-1)` with `a(0)=1`
-/

namespace A028002.P4568089514958192403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016325 n + 6 * a (n - 1)

end

end A028002.P4568089514958192403

/-! ## A028002.P12528201587603381675

`A016307(n)+11*a(n-1)` with `a(0)=1`
-/

namespace A028002.P12528201587603381675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016307 n + 11 * a (n - 1)

end

end A028002.P12528201587603381675

/-! ## A028002.P18121305672218441414

`a(n-1)+A020726(n)+a(n-1)` with `a(0)=1`
-/

namespace A028002.P18121305672218441414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A020726 n + a (n - 1))

end

end A028002.P18121305672218441414

/-! ## A028002.P13068249420213109396

`Δ[A021204(n)-A021202(n)]`
-/

namespace A028002.P13068249420213109396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021204 n - A021202 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028002.P13068249420213109396

/-! ## A028002.P849646392154666144

`2*A021314(n)-A021202(n)`
-/

namespace A028002.P849646392154666144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021314 n - A021202 n

end

end A028002.P849646392154666144

/-! ## A028002.P16872524757362123488

`2*A028000(n)-A026795(n)`
-/

namespace A028002.P16872524757362123488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028000 n - A026795 n

end

end A028002.P16872524757362123488

/-! ## A028002.P12891167376201588469

`2*A028003(n)-A028004(n)`
-/

namespace A028002.P12891167376201588469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028003 n - A028004 n

end

end A028002.P12891167376201588469

/-!
# A028003: Expansion of 1/((1-2x)(1-6x)(1-10x)(1-12x)).

The programs for A028003, the canonical program `A028003.P10016604565496659820` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028003 has offset 0).

The definition of A028003 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028003.P8682461671152515831

`(576*12^n-625*10^n+90*6^n-2^n)/40`
-/

namespace A028003.P8682461671152515831
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((576 * 12 ^ n : ℤ) - (625 * 10 ^ n : ℤ) + (90 * 6 ^ n : ℤ) - (2 ^ n : ℤ) : ℚ) / 40

end

end A028003.P8682461671152515831

namespace A028003

/-- `(576*12^n-625*10^n+90*6^n-2^n)/40` -/
def P8682461671152515831.Spec : Prop :=
  ∀ n, P8682461671152515831.a n = (A028003 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8682461671152515831.correct : P8682461671152515831.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028003] [A028003.P8682461671152515831.a, A028003.P10016604565496659820.f1, A028003.P10016604565496659820.a] [A017269, A017269.P6427660025962019252.a]

end A028003

/-! ## A028003.P1566488669084172541

`2^n*A021414(n)`
-/

namespace A028003.P1566488669084172541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A021414 n

end

end A028003.P1566488669084172541

namespace A028003

/-- `2^n*A021414(n)` -/
def P1566488669084172541.Spec : Prop :=
  ∀ n, P1566488669084172541.a n = A028003 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1566488669084172541.correct : P1566488669084172541.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028003] [A028003.P1566488669084172541.a, A028003.P10016604565496659820.f1, A028003.P10016604565496659820.a] [A017269, A017269.P6427660025962019252.a, A021414, A021414.P12530873902836268994.a]

end A028003

/-! ## A028003.P10016604565496659820

`2^n*∑[A017269(n)]`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028003

/-- `2^n*∑[A017269(n)]` -/
def P10016604565496659820.Spec : Prop :=
  ∀ n, P10016604565496659820.a n = A028003 n

theorem P10016604565496659820.correct : P10016604565496659820.Spec := by
  intro n
  simp only [A028003]

end A028003

/-! ## A028003.P13324022355765141748

`a(n-1)+A020758(n)+a(n-1)` with `a(0)=1`
-/

namespace A028003.P13324022355765141748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A020758 n + a (n - 1))

end

end A028003.P13324022355765141748

namespace A028003

/-- `a(n-1)+A020758(n)+a(n-1)` -/
def P13324022355765141748.Spec : Prop :=
  ∀ n, P13324022355765141748.a n = A028003 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13324022355765141748.correct : P13324022355765141748.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028003] [A028003.P13324022355765141748.a, A028003.P10016604565496659820.f1, A028003.P10016604565496659820.a] [A017269, A017269.P6427660025962019252.a, A020758, A020758.P13870474752713134577.a]

end A028003

/-! ## A028003.P17253011260996201024

`∑[A017269(n)]*A011782(n+1)`
-/

namespace A028003.P17253011260996201024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017269 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A011782 (n + 1)

end

end A028003.P17253011260996201024

namespace A028003

/-- `∑[A017269(n)]*A011782(n+1)` -/
def P17253011260996201024.Spec : Prop :=
  ∀ n, P17253011260996201024.a n = A028003 n

end A028003

/-! ## A028003.P8839736923958227141

`A021414(n)*A130321(A000217(n))`
-/

namespace A028003.P8839736923958227141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021414 n * A130321 (A000217 n).toNat

end

end A028003.P8839736923958227141

namespace A028003

/-- `A021414(n)*A130321(A000217(n))` -/
def P8839736923958227141.Spec : Prop :=
  ∀ n, P8839736923958227141.a n = A028003 n

end A028003

/-! ## A028003.P11486976887478729310

`∑[A017269(n)]*A247936(A034856(n+1))`
-/

namespace A028003.P11486976887478729310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017269 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A247936 (A034856 (n + 1)).toNat

end

end A028003.P11486976887478729310

namespace A028003

/-- `∑[A017269(n)]*A247936(A034856(n+1))` -/
def P11486976887478729310.Spec : Prop :=
  ∀ n, P11486976887478729310.a n = A028003 n

end A028003

/-!
# A028004: Expansion of 1/((1-2x)(1-6x)(1-11x)(1-12x)).

The programs for A028004, the canonical program `A028004.P117482617463425280` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028004 has offset 0).

The definition of A028004 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028004.P8885431873324431264

`(6*12^(n+3)-8*11^(n+3)+3*6^(n+3)-2^(n+3))/360`
-/

namespace A028004.P8885431873324431264
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((6 * 12 ^ (n + 3) : ℤ) - (8 * 11 ^ (n + 3) : ℤ) + (3 * 6 ^ (n + 3) : ℤ) - (2 ^ (n + 3) : ℤ) : ℚ) / 360

end

end A028004.P8885431873324431264

namespace A028004

/-- `(6*12^(n+3)-8*11^(n+3)+3*6^(n+3)-2^(n+3))/360` -/
def P8885431873324431264.Spec : Prop :=
  ∀ n, P8885431873324431264.a n = (A028004 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8885431873324431264.correct : P8885431873324431264.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028004] [A028004.P8885431873324431264.a, A028004.P117482617463425280.a] [A020766, A020766.P14180608162264106334.a]

end A028004

/-! ## A028004.P117482617463425280

`a(n-1)+A020766(n)+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028004

/-- `a(n-1)+A020766(n)+a(n-1)` -/
def P117482617463425280.Spec : Prop :=
  ∀ n, P117482617463425280.a n = A028004 n

theorem P117482617463425280.correct : P117482617463425280.Spec := by
  intro n
  simp only [A028004]

end A028004

/-! ## A028004.P10990916292469424039

`Δ[A021214(n)-A021204(n)]`
-/

namespace A028004.P10990916292469424039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021214 n - A021204 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028004.P10990916292469424039

namespace A028004

/-- `Δ[A021214(n)-A021204(n)]` -/
def P10990916292469424039.Spec : Prop :=
  ∀ n, P10990916292469424039.a n = A028004 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10990916292469424039.correct : P10990916292469424039.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028004] [A028004.P10990916292469424039.f1, A028004.P10990916292469424039.a, A028004.P117482617463425280.a] [A020766, A020766.P14180608162264106334.a, A021204, A021204.P9941965411782220331.a, A021214, A021214.P6466897203467107416.a]

end A028004

/-! ## A028004.P4037393570544030191

`2*A021334(n)-A021214(n)`
-/

namespace A028004.P4037393570544030191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021334 n - A021214 n

end

end A028004.P4037393570544030191

namespace A028004

/-- `2*A021334(n)-A021214(n)` -/
def P4037393570544030191.Spec : Prop :=
  ∀ n, P4037393570544030191.a n = A028004 n

end A028004

/-! ## A028004.P2091336475409040776

`2*A028003(n)-A028002(n)`
-/

namespace A028004.P2091336475409040776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028003 n - A028002 n

end

end A028004.P2091336475409040776

namespace A028004

/-- `2*A028003(n)-A028002(n)` -/
def P2091336475409040776.Spec : Prop :=
  ∀ n, P2091336475409040776.a n = A028004 n

end A028004

/-! ## A028004.P14259143061216842670

`A016309(n+1)-A016308(n+1)`
-/

namespace A028004.P14259143061216842670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016309 (n + 1) - A016308 (n + 1)

end

end A028004.P14259143061216842670

namespace A028004

/-- `A016309(n+1)-A016308(n+1)` -/
def P14259143061216842670.Spec : Prop :=
  ∀ n, P14259143061216842670.a n = A028004 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14259143061216842670.correct : P14259143061216842670.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028004] [A028004.P14259143061216842670.a, A028004.P117482617463425280.a] [A016308, A016308.P3432297855425964955.a, A016309, A016309.P2741069688019761080.a, A020766, A020766.P14180608162264106334.a]

end A028004

/-!
# A028005: Expansion of 1/((1-2x)(1-7x)(1-8x)(1-9x)).

The programs for A028005, the canonical program `A028005.P12329640799335572479` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028005 has offset 0).

The definition of A028005 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028005.P13155927876554615617

`(15*9^(n+3)-35*8^(n+3)+3*7^(n+4)-2^(n+3))/210`
-/

namespace A028005.P13155927876554615617
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((15 * 9 ^ (n + 3) : ℤ) - (35 * 8 ^ (n + 3) : ℤ) + (3 * 7 ^ (n + 4) : ℤ) - (2 ^ (n + 3) : ℤ) : ℚ) / 210

end

end A028005.P13155927876554615617

namespace A028005

/-- `(15*9^(n+3)-35*8^(n+3)+3*7^(n+4)-2^(n+3))/210` -/
def P13155927876554615617.Spec : Prop :=
  ∀ n, P13155927876554615617.a n = (A028005 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13155927876554615617.correct : P13155927876554615617.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028005] [A028005.P13155927876554615617.a, A028005.P12329640799335572479.a] [A020782, A020782.P5854495140395031670.a]

end A028005

/-! ## A028005.P12329640799335572479

`a(n-1)+A020782(n)+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028005

/-- `a(n-1)+A020782(n)+a(n-1)` -/
def P12329640799335572479.Spec : Prop :=
  ∀ n, P12329640799335572479.a n = A028005 n

theorem P12329640799335572479.correct : P12329640799335572479.Spec := by
  intro n
  simp only [A028005]

end A028005

/-! ## A028005.P6563537747018081132

`Δ[A021229(n)-A021224(n)]`
-/

namespace A028005.P6563537747018081132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021229 n - A021224 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028005.P6563537747018081132

namespace A028005

/-- `Δ[A021229(n)-A021224(n)]` -/
def P6563537747018081132.Spec : Prop :=
  ∀ n, P6563537747018081132.a n = A028005 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6563537747018081132.correct : P6563537747018081132.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028005] [A028005.P6563537747018081132.f1, A028005.P6563537747018081132.a, A028005.P12329640799335572479.a] [A020782, A020782.P5854495140395031670.a, A021224, A021224.P759418163543006549.a, A021229, A021229.P11328576648863332156.a]

end A028005

/-! ## A028005.P15970833076065931037

`Δ[A021264(n)-A021229(n)]`
-/

namespace A028005.P15970833076065931037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021264 n - A021229 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028005.P15970833076065931037

namespace A028005

/-- `Δ[A021264(n)-A021229(n)]` -/
def P15970833076065931037.Spec : Prop :=
  ∀ n, P15970833076065931037.a n = A028005 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15970833076065931037.correct : P15970833076065931037.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028005] [A028005.P15970833076065931037.f1, A028005.P15970833076065931037.a, A028005.P12329640799335572479.a] [A020782, A020782.P5854495140395031670.a, A021229, A021229.P11328576648863332156.a, A021264, A021264.P9366244983471317747.a]

end A028005

/-! ## A028005.P4471135911868245109

`2*A025997(n)-A025992(n)`
-/

namespace A028005.P4471135911868245109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025997 n - A025992 n

end

end A028005.P4471135911868245109

namespace A028005

/-- `2*A025997(n)-A025992(n)` -/
def P4471135911868245109.Spec : Prop :=
  ∀ n, P4471135911868245109.a n = A028005 n

end A028005

/-! ## A028005.P17965010329134987284

`A016312(n+1)-A016311(n+1)`
-/

namespace A028005.P17965010329134987284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016312 (n + 1) - A016311 (n + 1)

end

end A028005.P17965010329134987284

namespace A028005

/-- `A016312(n+1)-A016311(n+1)` -/
def P17965010329134987284.Spec : Prop :=
  ∀ n, P17965010329134987284.a n = A028005 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17965010329134987284.correct : P17965010329134987284.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028005] [A028005.P17965010329134987284.a, A028005.P12329640799335572479.a] [A016311, A016311.P7022180125595213816.a, A016312, A016312.P11406788407636616888.a, A020782, A020782.P5854495140395031670.a]

end A028005

/-! ## A028005.P16803616997458839811

`2*A028006(n)-A028009(n)`
-/

namespace A028005.P16803616997458839811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028006 n - A028009 n

end

end A028005.P16803616997458839811

namespace A028005

/-- `2*A028006(n)-A028009(n)` -/
def P16803616997458839811.Spec : Prop :=
  ∀ n, P16803616997458839811.a n = A028005 n

end A028005

/-! ## A028005.P13789054018183729141

`2*A028007(n)-A028016(n)`
-/

namespace A028005.P13789054018183729141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028007 n - A028016 n

end

end A028005.P13789054018183729141

namespace A028005

/-- `2*A028007(n)-A028016(n)` -/
def P13789054018183729141.Spec : Prop :=
  ∀ n, P13789054018183729141.a n = A028005 n

end A028005

/-!
# A028006: Expansion of 1/((1-2x)(1-7x)(1-8x)(1-10x)).

The programs for A028006, the canonical program `A028006.P18087138667223606959` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028006 has offset 0).

The definition of A028006 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028006.P4345146394146014032

`(5*10^(n+3)-20*8^(n+3)+16*7^(n+3)-2^(n+3))/240`
-/

namespace A028006.P4345146394146014032
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 10 ^ (n + 3) : ℤ) - (20 * 8 ^ (n + 3) : ℤ) + (16 * 7 ^ (n + 3) : ℤ) - (2 ^ (n + 3) : ℤ) : ℚ) / 240

end

end A028006.P4345146394146014032

namespace A028006

/-- `(5*10^(n+3)-20*8^(n+3)+16*7^(n+3)-2^(n+3))/240` -/
def P4345146394146014032.Spec : Prop :=
  ∀ n, P4345146394146014032.a n = (A028006 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4345146394146014032.correct : P4345146394146014032.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028006] [A028006.P4345146394146014032.a, A028006.P18087138667223606959.a] [A016311, A016311.P7022180125595213816.a]

end A028006

/-! ## A028006.P18087138667223606959

`A016311(n)+10*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028006

/-- `A016311(n)+10*a(n-1)` -/
def P18087138667223606959.Spec : Prop :=
  ∀ n, P18087138667223606959.a n = A028006 n

theorem P18087138667223606959.correct : P18087138667223606959.Spec := by
  intro n
  simp only [A028006]

end A028006

/-! ## A028006.P4268617873785805209

`a(n-1)+A020838(n)+a(n-1)` with `a(0)=1`
-/

namespace A028006.P4268617873785805209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A020838 n + a (n - 1))

end

end A028006.P4268617873785805209

namespace A028006

/-- `a(n-1)+A020838(n)+a(n-1)` -/
def P4268617873785805209.Spec : Prop :=
  ∀ n, P4268617873785805209.a n = A028006 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4268617873785805209.correct : P4268617873785805209.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028006] [A028006.P4268617873785805209.a, A028006.P18087138667223606959.a] [A016311, A016311.P7022180125595213816.a, A020838, A020838.P11018076487133169233.a]

end A028006

/-! ## A028006.P6708485053560937517

`Δ[A021268(n)-A021234(n)]`
-/

namespace A028006.P6708485053560937517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021268 n - A021234 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028006.P6708485053560937517

namespace A028006

/-- `Δ[A021268(n)-A021234(n)]` -/
def P6708485053560937517.Spec : Prop :=
  ∀ n, P6708485053560937517.a n = A028006 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6708485053560937517.correct : P6708485053560937517.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028006] [A028006.P6708485053560937517.f1, A028006.P6708485053560937517.a, A028006.P18087138667223606959.a] [A016311, A016311.P7022180125595213816.a, A021234, A021234.P15410938248954583349.a, A021268, A021268.P2729354166550572141.a]

end A028006

/-! ## A028006.P7335641514137073293

`2*A025977(n)-A025971(n)`
-/

namespace A028006.P7335641514137073293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025977 n - A025971 n

end

end A028006.P7335641514137073293

namespace A028006

/-- `2*A025977(n)-A025971(n)` -/
def P7335641514137073293.Spec : Prop :=
  ∀ n, P7335641514137073293.a n = A028006 n

end A028006

/-! ## A028006.P3022482918583043911

`2*A028009(n)-A028015(n)`
-/

namespace A028006.P3022482918583043911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028009 n - A028015 n

end

end A028006.P3022482918583043911

namespace A028006

/-- `2*A028009(n)-A028015(n)` -/
def P3022482918583043911.Spec : Prop :=
  ∀ n, P3022482918583043911.a n = A028006 n

end A028006

/-! ## A028006.P17979164151827104611

`A025994(n)+A025998(n)-A025992(n)`
-/

namespace A028006.P17979164151827104611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025994 n + (A025998 n - A025992 n)

end

end A028006.P17979164151827104611

namespace A028006

/-- `A025994(n)+A025998(n)-A025992(n)` -/
def P17979164151827104611.Spec : Prop :=
  ∀ n, P17979164151827104611.a n = A028006 n

end A028006

/-!
# A028007: Expansion of 1/((1-2x)(1-7x)(1-8x)(1-11x)).

The programs for A028007, the canonical program `A028007.P17324628417957382896` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028007 has offset 0).

The definition of A028007 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028007.P9691698827847657066

`(5*11^(n+3)-30*8^(n+3)+27*7^(n+3)-2^(n+4))/540`
-/

namespace A028007.P9691698827847657066
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 11 ^ (n + 3) : ℤ) - (30 * 8 ^ (n + 3) : ℤ) + (27 * 7 ^ (n + 3) : ℤ) - (2 ^ (n + 4) : ℤ) : ℚ) / 540

end

end A028007.P9691698827847657066

namespace A028007

/-- `(5*11^(n+3)-30*8^(n+3)+27*7^(n+3)-2^(n+4))/540` -/
def P9691698827847657066.Spec : Prop :=
  ∀ n, P9691698827847657066.a n = (A028007 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9691698827847657066.correct : P9691698827847657066.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028007] [A028007.P9691698827847657066.a, A028007.P17324628417957382896.a] [A020968, A020968.P1486898332880330173.a]

end A028007

/-! ## A028007.P17324628417957382896

`A020968(n)+2*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028007

/-- `A020968(n)+2*a(n-1)` -/
def P17324628417957382896.Spec : Prop :=
  ∀ n, P17324628417957382896.a n = A028007 n

theorem P17324628417957382896.correct : P17324628417957382896.Spec := by
  intro n
  simp only [A028007]

end A028007

/-! ## A028007.P10126008835023074287

`Δ[A021274(n)-A021244(n)]`
-/

namespace A028007.P10126008835023074287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021274 n - A021244 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028007.P10126008835023074287

namespace A028007

/-- `Δ[A021274(n)-A021244(n)]` -/
def P10126008835023074287.Spec : Prop :=
  ∀ n, P10126008835023074287.a n = A028007 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10126008835023074287.correct : P10126008835023074287.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028007] [A028007.P10126008835023074287.f1, A028007.P10126008835023074287.a, A028007.P17324628417957382896.a] [A020968, A020968.P1486898332880330173.a, A021244, A021244.P14968163150115551335.a, A021274, A021274.P5183250278270804037.a]

end A028007

/-! ## A028007.P17685636494427690397

`2*A025950(n)-A025943(n)`
-/

namespace A028007.P17685636494427690397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025950 n - A025943 n

end

end A028007.P17685636494427690397

namespace A028007

/-- `2*A025950(n)-A025943(n)` -/
def P17685636494427690397.Spec : Prop :=
  ∀ n, P17685636494427690397.a n = A028007 n

end A028007

/-! ## A028007.P842881788865923806

`2*A025995(n)-A025992(n)`
-/

namespace A028007.P842881788865923806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025995 n - A025992 n

end

end A028007.P842881788865923806

namespace A028007

/-- `2*A025995(n)-A025992(n)` -/
def P842881788865923806.Spec : Prop :=
  ∀ n, P842881788865923806.a n = A028007 n

end A028007

/-! ## A028007.P2063680594651587825

`2*A028010(n)-A028016(n)`
-/

namespace A028007.P2063680594651587825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028010 n - A028016 n

end

end A028007.P2063680594651587825

namespace A028007

/-- `2*A028010(n)-A028016(n)` -/
def P2063680594651587825.Spec : Prop :=
  ∀ n, P2063680594651587825.a n = A028007 n

end A028007

/-! ## A028007.P5489375528582887861

`A025974(n)+A025978(n)-A025971(n)`
-/

namespace A028007.P5489375528582887861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025974 n + (A025978 n - A025971 n)

end

end A028007.P5489375528582887861

namespace A028007

/-- `A025974(n)+A025978(n)-A025971(n)` -/
def P5489375528582887861.Spec : Prop :=
  ∀ n, P5489375528582887861.a n = A028007 n

end A028007

/-!
# A028008: Expansion of 1/((1-2x)(1-7x)(1-8x)(1-12x)).

The programs for A028008, the canonical program `A028008.P2296361718383408111` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028008 has offset 0).

The definition of A028008 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028008.P7439928837201268552

`(3*12^(n+3)-25*8^(n+3)+24*7^(n+3)-2^(n+4))/600`
-/

namespace A028008.P7439928837201268552
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * 12 ^ (n + 3) : ℤ) - (25 * 8 ^ (n + 3) : ℤ) + (24 * 7 ^ (n + 3) : ℤ) - (2 ^ (n + 4) : ℤ) : ℚ) / 600

end

end A028008.P7439928837201268552

namespace A028008

/-- `(3*12^(n+3)-25*8^(n+3)+24*7^(n+3)-2^(n+4))/600` -/
def P7439928837201268552.Spec : Prop :=
  ∀ n, P7439928837201268552.a n = (A028008 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7439928837201268552.correct : P7439928837201268552.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028008] [A028008.P7439928837201268552.a, A028008.P2296361718383408111.a] [A020969, A020969.P3928846175210674921.a]

end A028008

/-! ## A028008.P2296361718383408111

`a(n-1)+A020969(n)+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028008

/-- `a(n-1)+A020969(n)+a(n-1)` -/
def P2296361718383408111.Spec : Prop :=
  ∀ n, P2296361718383408111.a n = A028008 n

theorem P2296361718383408111.correct : P2296361718383408111.Spec := by
  intro n
  simp only [A028008]

end A028008

/-! ## A028008.P17702918085891578044

`Δ[A021279(n)-A021254(n)]`
-/

namespace A028008.P17702918085891578044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021279 n - A021254 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028008.P17702918085891578044

namespace A028008

/-- `Δ[A021279(n)-A021254(n)]` -/
def P17702918085891578044.Spec : Prop :=
  ∀ n, P17702918085891578044.a n = A028008 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17702918085891578044.correct : P17702918085891578044.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028008] [A028008.P17702918085891578044.f1, A028008.P17702918085891578044.a, A028008.P2296361718383408111.a] [A020969, A020969.P3928846175210674921.a, A021254, A021254.P10160061760933465685.a, A021279, A021279.P147926018533270593.a]

end A028008

/-! ## A028008.P356747372796972982

`2*A028011(n)-A028017(n)`
-/

namespace A028008.P356747372796972982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028011 n - A028017 n

end

end A028008.P356747372796972982

namespace A028008

/-- `2*A028011(n)-A028017(n)` -/
def P356747372796972982.Spec : Prop :=
  ∀ n, P356747372796972982.a n = A028008 n

end A028008

/-! ## A028008.P11562010490200424750

`A025947(n)+A025951(n)-A025943(n)`
-/

namespace A028008.P11562010490200424750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025947 n + (A025951 n - A025943 n)

end

end A028008.P11562010490200424750

namespace A028008

/-- `A025947(n)+A025951(n)-A025943(n)` -/
def P11562010490200424750.Spec : Prop :=
  ∀ n, P11562010490200424750.a n = A028008 n

end A028008

/-! ## A028008.P8879844530620833793

`A028007(n)+A028020(n)-A028014(n)`
-/

namespace A028008.P8879844530620833793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028007 n + (A028020 n - A028014 n)

end

end A028008.P8879844530620833793

namespace A028008

/-- `A028007(n)+A028020(n)-A028014(n)` -/
def P8879844530620833793.Spec : Prop :=
  ∀ n, P8879844530620833793.a n = A028008 n

end A028008

/-!
# A028009: Expansion of 1/((1-2x)(1-7x)(1-9x)(1-10x)).

The programs for A028009, there is no canonical definition to state claims against.
-/

/-! ## A028009.P9189505716099376074

`A020970(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A028009.P9189505716099376074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A020970 n + 2 * a (n - 1)

end

end A028009.P9189505716099376074

/-! ## A028009.P9510803348951314697

`Δ[A021234(n)-A021229(n)]`
-/

namespace A028009.P9510803348951314697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021234 n - A021229 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028009.P9510803348951314697

/-! ## A028009.P2052154424519395765

`2*A025980(n)-A025972(n)`
-/

namespace A028009.P2052154424519395765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025980 n - A025972 n

end

end A028009.P2052154424519395765

/-! ## A028009.P11423898631879356384

`2*A028006(n)-A028005(n)`
-/

namespace A028009.P11423898631879356384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028006 n - A028005 n

end

end A028009.P11423898631879356384

/-! ## A028009.P8160622535535457918

`A016313(n+1)-A016312(n+1)`
-/

namespace A028009.P8160622535535457918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016313 (n + 1) - A016312 (n + 1)

end

end A028009.P8160622535535457918

/-! ## A028009.P2903063548567923078

`2*A028012(n)-A028021(n)`
-/

namespace A028009.P2903063548567923078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028012 n - A028021 n

end

end A028009.P2903063548567923078

/-!
# A028010: Expansion of 1/((1-2x)(1-7x)(1-9x)(1-11x)).

The programs for A028010, there is no canonical definition to state claims against.
-/

/-! ## A028010.P11224722017043374052

`A016312(n)+11*a(n-1)` with `a(0)=1`
-/

namespace A028010.P11224722017043374052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016312 n + 11 * a (n - 1)

end

end A028010.P11224722017043374052

/-! ## A028010.P12147149784914063745

`a(n-1)+A020971(n)+a(n-1)` with `a(0)=1`
-/

namespace A028010.P12147149784914063745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A020971 n + a (n - 1))

end

end A028010.P12147149784914063745

/-! ## A028010.P7883989179736280031

`2*A025953(n)-A025944(n)`
-/

namespace A028010.P7883989179736280031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025953 n - A025944 n

end

end A028010.P7883989179736280031

/-! ## A028010.P4630984263221682148

`2*A026028(n)-A025995(n)`
-/

namespace A028010.P4630984263221682148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A026028 n - A025995 n

end

end A028010.P4630984263221682148

/-! ## A028010.P14979218543032370650

`(A028012(n)+A028009(n))/2`
-/

namespace A028010.P14979218543032370650
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028012 n + A028009 n : ℚ) / 2

end

end A028010.P14979218543032370650

/-! ## A028010.P17380400251835635624

`(A028016(n)+A028007(n))/2`
-/

namespace A028010.P17380400251835635624
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028016 n + A028007 n : ℚ) / 2

end

end A028010.P17380400251835635624

/-! ## A028010.P12382624104423720779

`(A016314(n+1)-A016312(n+1))/2`
-/

namespace A028010.P12382624104423720779
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016314 (n + 1) - A016312 (n + 1) : ℚ) / 2

end

end A028010.P12382624104423720779

/-! ## A028010.P1873976998145672132

`(A016322(n+1)-A016314(n+1))/2`
-/

namespace A028010.P1873976998145672132
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016322 (n + 1) - A016314 (n + 1) : ℚ) / 2

end

end A028010.P1873976998145672132

/-! ## A028010.P18067303076478264624

`A025952(n)+A025955(n)-A025944(n)`
-/

namespace A028010.P18067303076478264624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025952 n + (A025955 n - A025944 n)

end

end A028010.P18067303076478264624

/-!
# A028011: Expansion of 1/((1-2x)(1-7x)(1-9x)(1-12x)).

The programs for A028011, there is no canonical definition to state claims against.
-/

/-! ## A028011.P5883060785247276720

`A020972(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A028011.P5883060785247276720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A020972 n + 2 * a (n - 1)

end

end A028011.P5883060785247276720

/-! ## A028011.P15530862313321107740

`7*a(n-1)+A016324(n)` with `a(0)=1`
-/

namespace A028011.P15530862313321107740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  7 * a (n - 1) + A016324 n

end

end A028011.P15530862313321107740

/-! ## A028011.P722411771791366212

`(A028017(n)+A028008(n))/2`
-/

namespace A028011.P722411771791366212
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028017 n + A028008 n : ℚ) / 2

end

end A028011.P722411771791366212

/-! ## A028011.P294053853795567665

`A028009(n)+A028022(n)-A028013(n)`
-/

namespace A028011.P294053853795567665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028009 n + (A028022 n - A028013 n)

end

end A028011.P294053853795567665

/-! ## A028011.P2384694961771971427

`A028014(n)+A028014(n)-A028023(n)`
-/

namespace A028011.P2384694961771971427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028014 n + (A028014 n - A028023 n)

end

end A028011.P2384694961771971427

/-! ## A028011.P9944540387628854441

`2*A028014(n)-A028023(n)`
-/

namespace A028011.P9944540387628854441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028014 n - A028023 n

end

end A028011.P9944540387628854441

/-!
# A028012: Expansion of 1/((1-2x)(1-7x)(1-10x)(1-11x)).

The programs for A028012, the canonical program `A028012.P8144183488217041419` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028012 has offset 0).

The definition of A028012 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028012.P10957122250842599850

`(10*11^(n+3)-15*10^(n+3)+6*7^(n+3)-2^(n+3))/360`
-/

namespace A028012.P10957122250842599850
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 * 11 ^ (n + 3) : ℤ) - (15 * 10 ^ (n + 3) : ℤ) + (6 * 7 ^ (n + 3) : ℤ) - (2 ^ (n + 3) : ℤ) : ℚ) / 360

end

end A028012.P10957122250842599850

namespace A028012

/-- `(10*11^(n+3)-15*10^(n+3)+6*7^(n+3)-2^(n+3))/360` -/
def P10957122250842599850.Spec : Prop :=
  ∀ n, P10957122250842599850.a n = (A028012 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10957122250842599850.correct : P10957122250842599850.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028012] [A028012.P10957122250842599850.a, A028012.P8144183488217041419.a] [A020973, A020973.P4529278794005261862.a]

end A028012

/-! ## A028012.P8144183488217041419

`a(n-1)+A020973(n)+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028012

/-- `a(n-1)+A020973(n)+a(n-1)` -/
def P8144183488217041419.Spec : Prop :=
  ∀ n, P8144183488217041419.a n = A028012 n

theorem P8144183488217041419.correct : P8144183488217041419.Spec := by
  intro n
  simp only [A028012]

end A028012

/-! ## A028012.P8517246989357125129

`Δ[A021244(n)-A021234(n)]`
-/

namespace A028012.P8517246989357125129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021244 n - A021234 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028012.P8517246989357125129

namespace A028012

/-- `Δ[A021244(n)-A021234(n)]` -/
def P8517246989357125129.Spec : Prop :=
  ∀ n, P8517246989357125129.a n = A028012 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8517246989357125129.correct : P8517246989357125129.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028012] [A028012.P8517246989357125129.f1, A028012.P8517246989357125129.a, A028012.P8144183488217041419.a] [A020973, A020973.P4529278794005261862.a, A021234, A021234.P15410938248954583349.a, A021244, A021244.P14968163150115551335.a]

end A028012

/-! ## A028012.P6704945112045252763

`2*A025955(n)-A025945(n)`
-/

namespace A028012.P6704945112045252763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025955 n - A025945 n

end

end A028012.P6704945112045252763

namespace A028012

/-- `2*A025955(n)-A025945(n)` -/
def P6704945112045252763.Spec : Prop :=
  ∀ n, P6704945112045252763.a n = A028012 n

end A028012

/-! ## A028012.P13882925640627624496

`2*A028010(n)-A028009(n)`
-/

namespace A028012.P13882925640627624496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028010 n - A028009 n

end

end A028012.P13882925640627624496

namespace A028012

/-- `2*A028010(n)-A028009(n)` -/
def P13882925640627624496.Spec : Prop :=
  ∀ n, P13882925640627624496.a n = A028012 n

end A028012

/-! ## A028012.P6586501940207860291

`A028006(n)+A028018(n)-A028007(n)`
-/

namespace A028012.P6586501940207860291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028006 n + (A028018 n - A028007 n)

end

end A028012.P6586501940207860291

namespace A028012

/-- `A028006(n)+A028018(n)-A028007(n)` -/
def P6586501940207860291.Spec : Prop :=
  ∀ n, P6586501940207860291.a n = A028012 n

end A028012

/-! ## A028012.P13075368656561146267

`A028007(n)+A028016(n)-A028009(n)`
-/

namespace A028012.P13075368656561146267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028007 n + (A028016 n - A028009 n)

end

end A028012.P13075368656561146267

namespace A028012

/-- `A028007(n)+A028016(n)-A028009(n)` -/
def P13075368656561146267.Spec : Prop :=
  ∀ n, P13075368656561146267.a n = A028012 n

end A028012

/-! ## A028012.P10814847760237917817

`2*A028013(n)-A028014(n)`
-/

namespace A028012.P10814847760237917817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028013 n - A028014 n

end

end A028012.P10814847760237917817

namespace A028012

/-- `2*A028013(n)-A028014(n)` -/
def P10814847760237917817.Spec : Prop :=
  ∀ n, P10814847760237917817.a n = A028012 n

end A028012

/-!
# A028013: Expansion of 1/((1-2*x)*(1-7*x)*(1-10*x)*(1-12*x)).

The programs for A028013, there is no canonical definition to state claims against.
-/

/-! ## A028013.P15155610313116818147

`A020974(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A028013.P15155610313116818147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A020974 n + 2 * a (n - 1)

end

end A028013.P15155610313116818147

/-! ## A028013.P16523273919882346192

`2*A025984(n)-A025975(n)`
-/

namespace A028013.P16523273919882346192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025984 n - A025975 n

end

end A028013.P16523273919882346192

/-! ## A028013.P17034122647189155431

`2*A028008(n)-A028006(n)`
-/

namespace A028013.P17034122647189155431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028008 n - A028006 n

end

end A028013.P17034122647189155431

/-! ## A028013.P5210441111298032812

`(A028014(n)+A028012(n))/2`
-/

namespace A028013.P5210441111298032812
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028014 n + A028012 n : ℚ) / 2

end

end A028013.P5210441111298032812

/-! ## A028013.P14901458469353110610

`A025983(n)+A025985(n)-A025975(n)`
-/

namespace A028013.P14901458469353110610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025983 n + (A025985 n - A025975 n)

end

end A028013.P14901458469353110610

/-! ## A028013.P12988077024804157822

`A028009(n)+A028022(n)-A028011(n)`
-/

namespace A028013.P12988077024804157822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028009 n + (A028022 n - A028011 n)

end

end A028013.P12988077024804157822

/-!
# A028014: Expansion of 1/((1-2x)(1-7x)(1-11x)(1-12x)).

The programs for A028014, the canonical program `A028014.P7008320519138386544` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028014 has offset 0).

The definition of A028014 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028014.P7518189498338103450

`(18*12^(n+3)-25*11^(n+3)+9*7^(n+3)-2^(n+4))/900`
-/

namespace A028014.P7518189498338103450
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((18 * 12 ^ (n + 3) : ℤ) - (25 * 11 ^ (n + 3) : ℤ) + (9 * 7 ^ (n + 3) : ℤ) - (2 ^ (n + 4) : ℤ) : ℚ) / 900

end

end A028014.P7518189498338103450

namespace A028014

/-- `(18*12^(n+3)-25*11^(n+3)+9*7^(n+3)-2^(n+4))/900` -/
def P7518189498338103450.Spec : Prop :=
  ∀ n, P7518189498338103450.a n = (A028014 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7518189498338103450.correct : P7518189498338103450.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028014] [A028014.P7518189498338103450.a, A028014.P7008320519138386544.a] [A020975, A020975.P12728257005022162472.a]

end A028014

/-! ## A028014.P7008320519138386544

`a(n-1)+A020975(n)+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028014

/-- `a(n-1)+A020975(n)+a(n-1)` -/
def P7008320519138386544.Spec : Prop :=
  ∀ n, P7008320519138386544.a n = A028014 n

theorem P7008320519138386544.correct : P7008320519138386544.Spec := by
  intro n
  simp only [A028014]

end A028014

/-! ## A028014.P7294981682529315743

`Δ[A021254(n)-A021244(n)]`
-/

namespace A028014.P7294981682529315743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021254 n - A021244 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028014.P7294981682529315743

namespace A028014

/-- `Δ[A021254(n)-A021244(n)]` -/
def P7294981682529315743.Spec : Prop :=
  ∀ n, P7294981682529315743.a n = A028014 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7294981682529315743.correct : P7294981682529315743.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028014] [A028014.P7294981682529315743.f1, A028014.P7294981682529315743.a, A028014.P7008320519138386544.a] [A020975, A020975.P12728257005022162472.a, A021244, A021244.P14968163150115551335.a, A021254, A021254.P10160061760933465685.a]

end A028014

/-! ## A028014.P6970040150804328530

`2*A025957(n)-A025947(n)`
-/

namespace A028014.P6970040150804328530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025957 n - A025947 n

end

end A028014.P6970040150804328530

namespace A028014

/-- `2*A025957(n)-A025947(n)` -/
def P6970040150804328530.Spec : Prop :=
  ∀ n, P6970040150804328530.a n = A028014 n

end A028014

/-! ## A028014.P10367939412950613658

`2*A028013(n)-A028012(n)`
-/

namespace A028014.P10367939412950613658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028013 n - A028012 n

end

end A028014.P10367939412950613658

namespace A028014

/-- `2*A028013(n)-A028012(n)` -/
def P10367939412950613658.Spec : Prop :=
  ∀ n, P10367939412950613658.a n = A028014 n

end A028014

/-! ## A028014.P3978495214590086753

`A028007(n)+A028020(n)-A028008(n)`
-/

namespace A028014.P3978495214590086753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028007 n + (A028020 n - A028008 n)

end

end A028014.P3978495214590086753

namespace A028014

/-- `A028007(n)+A028020(n)-A028008(n)` -/
def P3978495214590086753.Spec : Prop :=
  ∀ n, P3978495214590086753.a n = A028014 n

end A028014

/-!
# A028015: Expansion of 1/((1-2x)(1-8x)(1-9x)(1-10x)).

The programs for A028015, the canonical program `A028015.P14222818167732332837` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028015 has offset 0).

The definition of A028015 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028015.P13197273361062074034

`(21*10^(n+3)-48*9^(n+3)+28*8^(n+3)-2^(n+3))/336`
-/

namespace A028015.P13197273361062074034
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((21 * 10 ^ (n + 3) : ℤ) - (48 * 9 ^ (n + 3) : ℤ) + (28 * 8 ^ (n + 3) : ℤ) - (2 ^ (n + 3) : ℤ) : ℚ) / 336

end

end A028015.P13197273361062074034

namespace A028015

/-- `(21*10^(n+3)-48*9^(n+3)+28*8^(n+3)-2^(n+3))/336` -/
def P13197273361062074034.Spec : Prop :=
  ∀ n, P13197273361062074034.a n = (A028015 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13197273361062074034.correct : P13197273361062074034.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028015] [A028015.P13197273361062074034.a, A028015.P14222818167732332837.a] [A020976, A020976.P7934533177074195732.a]

end A028015

/-! ## A028015.P4321392004599809577

`A016316(n)+10*a(n-1)` with `a(0)=1`
-/

namespace A028015.P4321392004599809577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016316 n + 10 * a (n - 1)

end

end A028015.P4321392004599809577

namespace A028015

/-- `A016316(n)+10*a(n-1)` -/
def P4321392004599809577.Spec : Prop :=
  ∀ n, P4321392004599809577.a n = A028015 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4321392004599809577.correct : P4321392004599809577.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028015] [A028015.P4321392004599809577.a, A028015.P14222818167732332837.a] [A016316, A016316.P11305439540744214303.a, A020976, A020976.P7934533177074195732.a]

end A028015

/-! ## A028015.P14222818167732332837

`a(n-1)+A020976(n)+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028015

/-- `a(n-1)+A020976(n)+a(n-1)` -/
def P14222818167732332837.Spec : Prop :=
  ∀ n, P14222818167732332837.a n = A028015 n

theorem P14222818167732332837.correct : P14222818167732332837.Spec := by
  intro n
  simp only [A028015]

end A028015

/-! ## A028015.P7442426281988432922

`Δ[A021268(n)-A021264(n)]`
-/

namespace A028015.P7442426281988432922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021268 n - A021264 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028015.P7442426281988432922

namespace A028015

/-- `Δ[A021268(n)-A021264(n)]` -/
def P7442426281988432922.Spec : Prop :=
  ∀ n, P7442426281988432922.a n = A028015 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7442426281988432922.correct : P7442426281988432922.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028015] [A028015.P7442426281988432922.f1, A028015.P7442426281988432922.a, A028015.P14222818167732332837.a] [A020976, A020976.P7934533177074195732.a, A021264, A021264.P9366244983471317747.a, A021268, A021268.P2729354166550572141.a]

end A028015

/-! ## A028015.P9037549498404324663

`2*A028009(n)-A028006(n)`
-/

namespace A028015.P9037549498404324663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028009 n - A028006 n

end

end A028015.P9037549498404324663

namespace A028015

/-- `2*A028009(n)-A028006(n)` -/
def P9037549498404324663.Spec : Prop :=
  ∀ n, P9037549498404324663.a n = A028015 n

end A028015

/-! ## A028015.P17908852309830957383

`A016317(n+1)-A016316(n+1)`
-/

namespace A028015.P17908852309830957383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016317 (n + 1) - A016316 (n + 1)

end

end A028015.P17908852309830957383

namespace A028015

/-- `A016317(n+1)-A016316(n+1)` -/
def P17908852309830957383.Spec : Prop :=
  ∀ n, P17908852309830957383.a n = A028015 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17908852309830957383.correct : P17908852309830957383.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028015] [A028015.P17908852309830957383.a, A028015.P14222818167732332837.a] [A016316, A016316.P11305439540744214303.a, A016317, A016317.P7368477840031860448.a, A020976, A020976.P7934533177074195732.a]

end A028015

/-! ## A028015.P13680728500525530137

`A028006(n)+A028009(n)-A028005(n)`
-/

namespace A028015.P13680728500525530137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028006 n + (A028009 n - A028005 n)

end

end A028015.P13680728500525530137

namespace A028015

/-- `A028006(n)+A028009(n)-A028005(n)` -/
def P13680728500525530137.Spec : Prop :=
  ∀ n, P13680728500525530137.a n = A028015 n

end A028015

/-! ## A028015.P15625619662173410473

`Δ[A021284(n)-A021268(n)]`
-/

namespace A028015.P15625619662173410473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021284 n - A021268 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028015.P15625619662173410473

namespace A028015

/-- `Δ[A021284(n)-A021268(n)]` -/
def P15625619662173410473.Spec : Prop :=
  ∀ n, P15625619662173410473.a n = A028015 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15625619662173410473.correct : P15625619662173410473.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028015] [A028015.P15625619662173410473.f1, A028015.P15625619662173410473.a, A028015.P14222818167732332837.a] [A020976, A020976.P7934533177074195732.a, A021268, A021268.P2729354166550572141.a, A021284, A021284.P3579301319372053362.a]

end A028015

/-! ## A028015.P15008743710614732621

`2*A028017(n)-A028022(n)`
-/

namespace A028015.P15008743710614732621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028017 n - A028022 n

end

end A028015.P15008743710614732621

namespace A028015

/-- `2*A028017(n)-A028022(n)` -/
def P15008743710614732621.Spec : Prop :=
  ∀ n, P15008743710614732621.a n = A028015 n

end A028015

/-!
# A028016: Expansion of 1/((1-2x)(1-8x)(1-9x)(1-11x)).

The programs for A028016, the canonical program `A028016.P12864495882455985379` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028016 has offset 0).

The definition of A028016 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028016.P7444843843300628289

`(7*11^(n+3)-3*9^(n+4)+21*8^(n+3)-2^(n+3))/378`
-/

namespace A028016.P7444843843300628289
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((7 * 11 ^ (n + 3) : ℤ) - (3 * 9 ^ (n + 4) : ℤ) + (21 * 8 ^ (n + 3) : ℤ) - (2 ^ (n + 3) : ℤ) : ℚ) / 378

end

end A028016.P7444843843300628289

namespace A028016

/-- `(7*11^(n+3)-3*9^(n+4)+21*8^(n+3)-2^(n+3))/378` -/
def P7444843843300628289.Spec : Prop :=
  ∀ n, P7444843843300628289.a n = (A028016 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7444843843300628289.correct : P7444843843300628289.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028016] [A028016.P7444843843300628289.a, A028016.P12864495882455985379.a] [A020977, A020977.P8877902374104096923.a]

end A028016

/-! ## A028016.P879115546888886391

`A016316(n)+11*a(n-1)` with `a(0)=1`
-/

namespace A028016.P879115546888886391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016316 n + 11 * a (n - 1)

end

end A028016.P879115546888886391

namespace A028016

/-- `A016316(n)+11*a(n-1)` -/
def P879115546888886391.Spec : Prop :=
  ∀ n, P879115546888886391.a n = A028016 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P879115546888886391.correct : P879115546888886391.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028016] [A028016.P879115546888886391.a, A028016.P12864495882455985379.a] [A016316, A016316.P11305439540744214303.a, A020977, A020977.P8877902374104096923.a]

end A028016

/-! ## A028016.P12864495882455985379

`a(n-1)+A020977(n)+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028016

/-- `a(n-1)+A020977(n)+a(n-1)` -/
def P12864495882455985379.Spec : Prop :=
  ∀ n, P12864495882455985379.a n = A028016 n

theorem P12864495882455985379.correct : P12864495882455985379.Spec := by
  intro n
  simp only [A028016]

end A028016

/-! ## A028016.P18101670961570083134

`Δ[A021294(n)-A021274(n)]`
-/

namespace A028016.P18101670961570083134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021294 n - A021274 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028016.P18101670961570083134

namespace A028016

/-- `Δ[A021294(n)-A021274(n)]` -/
def P18101670961570083134.Spec : Prop :=
  ∀ n, P18101670961570083134.a n = A028016 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18101670961570083134.correct : P18101670961570083134.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028016] [A028016.P18101670961570083134.f1, A028016.P18101670961570083134.a, A028016.P12864495882455985379.a] [A020977, A020977.P8877902374104096923.a, A021274, A021274.P5183250278270804037.a, A021294, A021294.P11565409429936747982.a]

end A028016

/-! ## A028016.P13913389541570950867

`2*A028007(n)-A028005(n)`
-/

namespace A028016.P13913389541570950867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028007 n - A028005 n

end

end A028016.P13913389541570950867

namespace A028016

/-- `2*A028007(n)-A028005(n)` -/
def P13913389541570950867.Spec : Prop :=
  ∀ n, P13913389541570950867.a n = A028016 n

end A028016

/-! ## A028016.P15372889276968278720

`2*A028010(n)-A028007(n)`
-/

namespace A028016.P15372889276968278720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028010 n - A028007 n

end

end A028016.P15372889276968278720

namespace A028016

/-- `2*A028010(n)-A028007(n)` -/
def P15372889276968278720.Spec : Prop :=
  ∀ n, P15372889276968278720.a n = A028016 n

end A028016

/-! ## A028016.P6104591429083067434

`2*A028018(n)-A028021(n)`
-/

namespace A028016.P6104591429083067434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028018 n - A028021 n

end

end A028016.P6104591429083067434

namespace A028016

/-- `2*A028018(n)-A028021(n)` -/
def P6104591429083067434.Spec : Prop :=
  ∀ n, P6104591429083067434.a n = A028016 n

end A028016

/-! ## A028016.P1070722198364577906

`A028009(n)+A028012(n)-A028007(n)`
-/

namespace A028016.P1070722198364577906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028009 n + (A028012 n - A028007 n)

end

end A028016.P1070722198364577906

namespace A028016

/-- `A028009(n)+A028012(n)-A028007(n)` -/
def P1070722198364577906.Spec : Prop :=
  ∀ n, P1070722198364577906.a n = A028016 n

end A028016

/-!
# A028017: Expansion of 1/((1-2x)(1-8x)(1-9x)(1-12x)).

The programs for A028017, the canonical program `A028017.P11896928351038224592` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028017 has offset 0).

The definition of A028017 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028017.P17563709142539021129

`(7*12^(n+3)-40*9^(n+3)+35*8^(n+3)-2^(n+4))/840`
-/

namespace A028017.P17563709142539021129
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((7 * 12 ^ (n + 3) : ℤ) - (40 * 9 ^ (n + 3) : ℤ) + (35 * 8 ^ (n + 3) : ℤ) - (2 ^ (n + 4) : ℤ) : ℚ) / 840

end

end A028017.P17563709142539021129

namespace A028017

/-- `(7*12^(n+3)-40*9^(n+3)+35*8^(n+3)-2^(n+4))/840` -/
def P17563709142539021129.Spec : Prop :=
  ∀ n, P17563709142539021129.a n = (A028017 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17563709142539021129.correct : P17563709142539021129.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028017] [A028017.P17563709142539021129.a, A028017.P11896928351038224592.a] [A020978, A020978.P7583788856405194188.a]

end A028017

/-! ## A028017.P11896928351038224592

`A020978(n)+2*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028017

/-- `A020978(n)+2*a(n-1)` -/
def P11896928351038224592.Spec : Prop :=
  ∀ n, P11896928351038224592.a n = A028017 n

theorem P11896928351038224592.correct : P11896928351038224592.Spec := by
  intro n
  simp only [A028017]

end A028017

/-! ## A028017.P2555330627320306758

`8*a(n-1)+A016324(n)` with `a(0)=1`
-/

namespace A028017.P2555330627320306758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  8 * a (n - 1) + A016324 n

end

end A028017.P2555330627320306758

namespace A028017

/-- `8*a(n-1)+A016324(n)` -/
def P2555330627320306758.Spec : Prop :=
  ∀ n, P2555330627320306758.a n = A028017 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2555330627320306758.correct : P2555330627320306758.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028017] [A028017.P2555330627320306758.a, A028017.P11896928351038224592.a] [A016324, A016324.P13160395799458971181.a, A020978, A020978.P7583788856405194188.a]

end A028017

/-! ## A028017.P7258343919787584848

`A016316(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A028017.P7258343919787584848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016316 n + 12 * a (n - 1)

end

end A028017.P7258343919787584848

namespace A028017

/-- `A016316(n)+12*a(n-1)` -/
def P7258343919787584848.Spec : Prop :=
  ∀ n, P7258343919787584848.a n = A028017 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7258343919787584848.correct : P7258343919787584848.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028017] [A028017.P7258343919787584848.a, A028017.P11896928351038224592.a] [A016316, A016316.P11305439540744214303.a, A020978, A020978.P7583788856405194188.a]

end A028017

/-! ## A028017.P15953262597204018074

`2*A028011(n)-A028008(n)`
-/

namespace A028017.P15953262597204018074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028011 n - A028008 n

end

end A028017.P15953262597204018074

namespace A028017

/-- `2*A028011(n)-A028008(n)` -/
def P15953262597204018074.Spec : Prop :=
  ∀ n, P15953262597204018074.a n = A028017 n

end A028017

/-! ## A028017.P914170238448384934

`2*A028019(n)-A028022(n)`
-/

namespace A028017.P914170238448384934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028019 n - A028022 n

end

end A028017.P914170238448384934

namespace A028017

/-- `2*A028019(n)-A028022(n)` -/
def P914170238448384934.Spec : Prop :=
  ∀ n, P914170238448384934.a n = A028017 n

end A028017

/-! ## A028017.P11049468357703114810

`A028016(n)+A028023(n)-A028020(n)`
-/

namespace A028017.P11049468357703114810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028016 n + (A028023 n - A028020 n)

end

end A028017.P11049468357703114810

namespace A028017

/-- `A028016(n)+A028023(n)-A028020(n)` -/
def P11049468357703114810.Spec : Prop :=
  ∀ n, P11049468357703114810.a n = A028017 n

end A028017

/-! ## A028017.P6231373437291086626

`A028018(n)+A028020(n)-A028022(n)`
-/

namespace A028017.P6231373437291086626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028018 n + (A028020 n - A028022 n)

end

end A028017.P6231373437291086626

namespace A028017

/-- `A028018(n)+A028020(n)-A028022(n)` -/
def P6231373437291086626.Spec : Prop :=
  ∀ n, P6231373437291086626.a n = A028017 n

end A028017

/-! ## A028017.P12479598134906357482

`Δ[A021304(n)-A021279(n)]`
-/

namespace A028017.P12479598134906357482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021304 n - A021279 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028017.P12479598134906357482

namespace A028017

/-- `Δ[A021304(n)-A021279(n)]` -/
def P12479598134906357482.Spec : Prop :=
  ∀ n, P12479598134906357482.a n = A028017 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12479598134906357482.correct : P12479598134906357482.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028017] [A028017.P12479598134906357482.f1, A028017.P12479598134906357482.a, A028017.P11896928351038224592.a] [A020978, A020978.P7583788856405194188.a, A021279, A021279.P147926018533270593.a, A021304, A021304.P4544040288360977447.a]

end A028017

/-!
# A028018: Expansion of 1/((1-2x)(1-8x)(1-10x)(1-11x)).

The programs for A028018, the canonical program `A028018.P7332876187517723187` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028018 has offset 0).

The definition of A028018 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028018.P3000566333833015566

`(16*11^(n+3)-27*10^(n+3)+12*8^(n+3)-2^(n+3))/432`
-/

namespace A028018.P3000566333833015566
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((16 * 11 ^ (n + 3) : ℤ) - (27 * 10 ^ (n + 3) : ℤ) + (12 * 8 ^ (n + 3) : ℤ) - (2 ^ (n + 3) : ℤ) : ℚ) / 432

end

end A028018.P3000566333833015566

namespace A028018

/-- `(16*11^(n+3)-27*10^(n+3)+12*8^(n+3)-2^(n+3))/432` -/
def P3000566333833015566.Spec : Prop :=
  ∀ n, P3000566333833015566.a n = (A028018 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3000566333833015566.correct : P3000566333833015566.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028018] [A028018.P3000566333833015566.a, A028018.P7332876187517723187.a] [A020979, A020979.P9921577355019025596.a]

end A028018

/-! ## A028018.P7332876187517723187

`a(n-1)+A020979(n)+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028018

/-- `a(n-1)+A020979(n)+a(n-1)` -/
def P7332876187517723187.Spec : Prop :=
  ∀ n, P7332876187517723187.a n = A028018 n

theorem P7332876187517723187.correct : P7332876187517723187.Spec := by
  intro n
  simp only [A028018]

end A028018

/-! ## A028018.P17646172892806312185

`Δ[A021274(n)-A021268(n)]`
-/

namespace A028018.P17646172892806312185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021274 n - A021268 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028018.P17646172892806312185

namespace A028018

/-- `Δ[A021274(n)-A021268(n)]` -/
def P17646172892806312185.Spec : Prop :=
  ∀ n, P17646172892806312185.a n = A028018 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17646172892806312185.correct : P17646172892806312185.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028018] [A028018.P17646172892806312185.f1, A028018.P17646172892806312185.a, A028018.P7332876187517723187.a] [A020979, A020979.P9921577355019025596.a, A021268, A021268.P2729354166550572141.a, A021274, A021274.P5183250278270804037.a]

end A028018

/-! ## A028018.P1505422057620408622

`2*A028016(n)-A028015(n)`
-/

namespace A028018.P1505422057620408622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028016 n - A028015 n

end

end A028018.P1505422057620408622

namespace A028018

/-- `2*A028016(n)-A028015(n)` -/
def P1505422057620408622.Spec : Prop :=
  ∀ n, P1505422057620408622.a n = A028018 n

end A028018

/-! ## A028018.P18371118580768081545

`A028007(n)+A028012(n)-A028006(n)`
-/

namespace A028018.P18371118580768081545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028007 n + (A028012 n - A028006 n)

end

end A028018.P18371118580768081545

namespace A028018

/-- `A028007(n)+A028012(n)-A028006(n)` -/
def P18371118580768081545.Spec : Prop :=
  ∀ n, P18371118580768081545.a n = A028018 n

end A028018

/-! ## A028018.P5562140213493174828

`2*A028019(n)-A028020(n)`
-/

namespace A028018.P5562140213493174828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028019 n - A028020 n

end

end A028018.P5562140213493174828

namespace A028018

/-- `2*A028019(n)-A028020(n)` -/
def P5562140213493174828.Spec : Prop :=
  ∀ n, P5562140213493174828.a n = A028018 n

end A028018

/-! ## A028018.P11732310077280231628

`2*A028020(n)-A028024(n)`
-/

namespace A028018.P11732310077280231628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028020 n - A028024 n

end

end A028018.P11732310077280231628

namespace A028018

/-- `2*A028020(n)-A028024(n)` -/
def P11732310077280231628.Spec : Prop :=
  ∀ n, P11732310077280231628.a n = A028018 n

end A028018

/-!
# A028019: Expansion of 1/((1-2x)(1-8x)(1-10x)(1-12x)).

The programs for A028019, the canonical program `A028019.P10698110048470142119` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028019 has offset 0).

The definition of A028019 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028019.P1757697459447434439

`(6*12^(n+3)-15*10^(n+3)+10*8^(n+3)-2^(n+3))/480`
-/

namespace A028019.P1757697459447434439
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((6 * 12 ^ (n + 3) : ℤ) - (15 * 10 ^ (n + 3) : ℤ) + (10 * 8 ^ (n + 3) : ℤ) - (2 ^ (n + 3) : ℤ) : ℚ) / 480

end

end A028019.P1757697459447434439

namespace A028019

/-- `(6*12^(n+3)-15*10^(n+3)+10*8^(n+3)-2^(n+3))/480` -/
def P1757697459447434439.Spec : Prop :=
  ∀ n, P1757697459447434439.a n = (A028019 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1757697459447434439.correct : P1757697459447434439.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028019] [A028019.P1757697459447434439.a, A028019.P10698110048470142119.a] [A020980, A020980.P9511233741445216713.a]

end A028019

/-! ## A028019.P14339561167881306366

`2^n*A021744(n)`
-/

namespace A028019.P14339561167881306366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A021744 n

end

end A028019.P14339561167881306366

namespace A028019

/-- `2^n*A021744(n)` -/
def P14339561167881306366.Spec : Prop :=
  ∀ n, P14339561167881306366.a n = A028019 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14339561167881306366.correct : P14339561167881306366.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028019] [A028019.P14339561167881306366.a, A028019.P10698110048470142119.a] [A020980, A020980.P9511233741445216713.a, A021744, A021744.P16595495495281196083.a]

end A028019

/-! ## A028019.P17535959789990035952

`2^n*∑[A016103(n)]`
-/

namespace A028019.P17535959789990035952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016103 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A028019.P17535959789990035952

namespace A028019

/-- `2^n*∑[A016103(n)]` -/
def P17535959789990035952.Spec : Prop :=
  ∀ n, P17535959789990035952.a n = A028019 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17535959789990035952.correct : P17535959789990035952.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028019] [A028019.P17535959789990035952.f1, A028019.P17535959789990035952.a, A028019.P10698110048470142119.a] [A016103, A016103.P5976294777569307564.a, A020980, A020980.P9511233741445216713.a]

end A028019

/-! ## A028019.P10698110048470142119

`A020980(n)+2*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028019

/-- `A020980(n)+2*a(n-1)` -/
def P10698110048470142119.Spec : Prop :=
  ∀ n, P10698110048470142119.a n = A028019 n

theorem P10698110048470142119.correct : P10698110048470142119.Spec := by
  intro n
  simp only [A028019]

end A028019

/-! ## A028019.P14486949010242985935

`A016326(n)+8*a(n-1)` with `a(0)=1`
-/

namespace A028019.P14486949010242985935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016326 n + 8 * a (n - 1)

end

end A028019.P14486949010242985935

namespace A028019

/-- `A016326(n)+8*a(n-1)` -/
def P14486949010242985935.Spec : Prop :=
  ∀ n, P14486949010242985935.a n = A028019 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14486949010242985935.correct : P14486949010242985935.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028019] [A028019.P14486949010242985935.a, A028019.P10698110048470142119.a] [A016326, A016326.P8213885468996060004.a, A020980, A020980.P9511233741445216713.a]

end A028019

/-! ## A028019.P12181576394126959957

`2^n*∑[A245020(n+2)/2]`
-/

namespace A028019.P12181576394126959957
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A245020 (n + 2) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℚ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A028019.P12181576394126959957

namespace A028019

/-- `2^n*∑[A245020(n+2)/2]` -/
def P12181576394126959957.Spec : Prop :=
  ∀ n, P12181576394126959957.a n = (A028019 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12181576394126959957.correct : P12181576394126959957.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028019] [A028019.P12181576394126959957.f1, A028019.P12181576394126959957.a, A028019.P10698110048470142119.a] [A020980, A020980.P9511233741445216713.a, A245020, A245020.P14869026212502226553.a]

end A028019

/-! ## A028019.P3098688607747915932

`∑[A016103(n)]*A000079(n)`
-/

namespace A028019.P3098688607747915932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016103 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000079 n

end

end A028019.P3098688607747915932

namespace A028019

/-- `∑[A016103(n)]*A000079(n)` -/
def P3098688607747915932.Spec : Prop :=
  ∀ n, P3098688607747915932.a n = A028019 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3098688607747915932.correct : P3098688607747915932.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028019] [A028019.P3098688607747915932.f1, A028019.P3098688607747915932.a, A028019.P10698110048470142119.a] [A000079, A000079.P10855139691139572931.a, A016103, A016103.P5976294777569307564.a, A020980, A020980.P9511233741445216713.a]

end A028019

/-! ## A028019.P4164293075710992811

`∑[A016103(n)]*Δ[A000225(n)]`
-/

namespace A028019.P4164293075710992811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016103 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (f2 (n + 1) - f2 n)

end

end A028019.P4164293075710992811

namespace A028019

/-- `∑[A016103(n)]*Δ[A000225(n)]` -/
def P4164293075710992811.Spec : Prop :=
  ∀ n, P4164293075710992811.a n = A028019 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4164293075710992811.correct : P4164293075710992811.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028019] [A028019.P4164293075710992811.f1, A028019.P4164293075710992811.f2, A028019.P4164293075710992811.a, A028019.P10698110048470142119.a] [A000225, A000225.P6535533121115206393.a, A016103, A016103.P5976294777569307564.a, A020980, A020980.P9511233741445216713.a]

end A028019

/-!
# A028020: Expansion of 1/((1-2x)(1-8x)(1-11x)(1-12x)).

The programs for A028020, there is no canonical definition to state claims against.
-/

/-! ## A028020.P893965491936789402

`a(n-1)+A020981(n)+a(n-1)` with `a(0)=1`
-/

namespace A028020.P893965491936789402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A020981 n + a (n - 1))

end

end A028020.P893965491936789402

/-! ## A028020.P17902734271556235396

`Δ[A021279(n)-A021274(n)]`
-/

namespace A028020.P17902734271556235396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021279 n - A021274 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028020.P17902734271556235396

/-! ## A028020.P15848969010522769161

`2*A028019(n)-A028018(n)`
-/

namespace A028020.P15848969010522769161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028019 n - A028018 n

end

end A028020.P15848969010522769161

/-! ## A028020.P12058875450760397170

`A028008(n)+A028014(n)-A028007(n)`
-/

namespace A028020.P12058875450760397170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028008 n + (A028014 n - A028007 n)

end

end A028020.P12058875450760397170

/-! ## A028020.P8554209805495311775

`A028016(n)+A028023(n)-A028017(n)`
-/

namespace A028020.P8554209805495311775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028016 n + (A028023 n - A028017 n)

end

end A028020.P8554209805495311775

/-! ## A028020.P1039513790552585665

`(A028024(n)+A028018(n))/2`
-/

namespace A028020.P1039513790552585665
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028024 n + A028018 n : ℚ) / 2

end

end A028020.P1039513790552585665

/-!
# A028021: Expansion of 1/((1-2x)(1-9x)(1-10x)(1-11x)).

The programs for A028021, the canonical program `A028021.P14313229799173487280` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028021 has offset 0).

The definition of A028021 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028021.P13457334057264455486

`(28*11^(n+3)-63*10^(n+3)+36*9^(n+3)-2^(n+3))/504`
-/

namespace A028021.P13457334057264455486
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((28 * 11 ^ (n + 3) : ℤ) - (63 * 10 ^ (n + 3) : ℤ) + (36 * 9 ^ (n + 3) : ℤ) - (2 ^ (n + 3) : ℤ) : ℚ) / 504

end

end A028021.P13457334057264455486

namespace A028021

/-- `(28*11^(n+3)-63*10^(n+3)+36*9^(n+3)-2^(n+3))/504` -/
def P13457334057264455486.Spec : Prop :=
  ∀ n, P13457334057264455486.a n = (A028021 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13457334057264455486.correct : P13457334057264455486.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028021] [A028021.P13457334057264455486.a, A028021.P14313229799173487280.a] [A020982, A020982.P14037398491337518063.a]

end A028021

/-! ## A028021.P14313229799173487280

`A020982(n)+2*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028021

/-- `A020982(n)+2*a(n-1)` -/
def P14313229799173487280.Spec : Prop :=
  ∀ n, P14313229799173487280.a n = A028021 n

theorem P14313229799173487280.correct : P14313229799173487280.Spec := by
  intro n
  simp only [A028021]

end A028021

/-! ## A028021.P17301044694954167191

`Δ[A021294(n)-A021284(n)]`
-/

namespace A028021.P17301044694954167191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021294 n - A021284 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028021.P17301044694954167191

namespace A028021

/-- `Δ[A021294(n)-A021284(n)]` -/
def P17301044694954167191.Spec : Prop :=
  ∀ n, P17301044694954167191.a n = A028021 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17301044694954167191.correct : P17301044694954167191.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028021] [A028021.P17301044694954167191.f1, A028021.P17301044694954167191.a, A028021.P14313229799173487280.a] [A020982, A020982.P14037398491337518063.a, A021284, A021284.P3579301319372053362.a, A021294, A021294.P11565409429936747982.a]

end A028021

/-! ## A028021.P1850578492489358203

`2*A028012(n)-A028009(n)`
-/

namespace A028021.P1850578492489358203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028012 n - A028009 n

end

end A028021.P1850578492489358203

namespace A028021

/-- `2*A028012(n)-A028009(n)` -/
def P1850578492489358203.Spec : Prop :=
  ∀ n, P1850578492489358203.a n = A028021 n

end A028021

/-! ## A028021.P7948311288490096958

`A016322(n+1)-A016321(n+1)`
-/

namespace A028021.P7948311288490096958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016322 (n + 1) - A016321 (n + 1)

end

end A028021.P7948311288490096958

namespace A028021

/-- `A016322(n+1)-A016321(n+1)` -/
def P7948311288490096958.Spec : Prop :=
  ∀ n, P7948311288490096958.a n = A028021 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7948311288490096958.correct : P7948311288490096958.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028021] [A028021.P7948311288490096958.a, A028021.P14313229799173487280.a] [A016321, A016321.P9144890870131321632.a, A016322, A016322.P2833447724312579266.a, A020982, A020982.P14037398491337518063.a]

end A028021

/-! ## A028021.P6303029300358751749

`Δ[A021314(n)-A021294(n)]`
-/

namespace A028021.P6303029300358751749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021314 n - A021294 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028021.P6303029300358751749

namespace A028021

/-- `Δ[A021314(n)-A021294(n)]` -/
def P6303029300358751749.Spec : Prop :=
  ∀ n, P6303029300358751749.a n = A028021 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6303029300358751749.correct : P6303029300358751749.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028021] [A028021.P6303029300358751749.f1, A028021.P6303029300358751749.a, A028021.P14313229799173487280.a] [A020982, A020982.P14037398491337518063.a, A021294, A021294.P11565409429936747982.a, A021314, A021314.P9584296389445846807.a]

end A028021

/-! ## A028021.P14221775398198560611

`A016325(n+1)-A016322(n+1)`
-/

namespace A028021.P14221775398198560611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016325 (n + 1) - A016322 (n + 1)

end

end A028021.P14221775398198560611

namespace A028021

/-- `A016325(n+1)-A016322(n+1)` -/
def P14221775398198560611.Spec : Prop :=
  ∀ n, P14221775398198560611.a n = A028021 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14221775398198560611.correct : P14221775398198560611.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028021] [A028021.P14221775398198560611.a, A028021.P14313229799173487280.a] [A016322, A016322.P2833447724312579266.a, A016325, A016325.P9167250881476659031.a, A020982, A020982.P14037398491337518063.a]

end A028021

/-! ## A028021.P857450532289376178

`2*A028022(n)-A028023(n)`
-/

namespace A028021.P857450532289376178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028022 n - A028023 n

end

end A028021.P857450532289376178

namespace A028021

/-- `2*A028022(n)-A028023(n)` -/
def P857450532289376178.Spec : Prop :=
  ∀ n, P857450532289376178.a n = A028021 n

end A028021

/-! ## A028021.P2810135904336771410

`A028022(n)+A028023(n)-A028024(n)`
-/

namespace A028021.P2810135904336771410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028022 n + (A028023 n - A028024 n)

end

end A028021.P2810135904336771410

namespace A028021

/-- `A028022(n)+A028023(n)-A028024(n)` -/
def P2810135904336771410.Spec : Prop :=
  ∀ n, P2810135904336771410.a n = A028021 n

end A028021

/-!
# A028022: Expansion of 1/((1-2x)(1-9x)(1-10x)(1-12x)).

The programs for A028022, there is no canonical definition to state claims against.
-/

/-! ## A028022.P14797865362122542602

`a(n-1)+A020983(n)+a(n-1)` with `a(0)=1`
-/

namespace A028022.P14797865362122542602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A020983 n + a (n - 1))

end

end A028022.P14797865362122542602

/-! ## A028022.P2395498265148247599

`a(n-1)+A016326(n)+8*a(n-1)` with `a(0)=1`
-/

namespace A028022.P2395498265148247599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016326 n + 8 * a (n - 1))

end

end A028022.P2395498265148247599

/-! ## A028022.P4735496980240442346

`2*A028017(n)-A028015(n)`
-/

namespace A028022.P4735496980240442346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028017 n - A028015 n

end

end A028022.P4735496980240442346

/-! ## A028022.P704090064623403948

`2*A028019(n)-A028017(n)`
-/

namespace A028022.P704090064623403948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028019 n - A028017 n

end

end A028022.P704090064623403948

/-! ## A028022.P8946593744968427719

`(A028023(n)+A028021(n))/2`
-/

namespace A028022.P8946593744968427719
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028023 n + A028021 n : ℚ) / 2

end

end A028022.P8946593744968427719

/-! ## A028022.P16272365904107962435

`A028011(n)+A028013(n)-A028009(n)`
-/

namespace A028022.P16272365904107962435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028011 n + (A028013 n - A028009 n)

end

end A028022.P16272365904107962435

/-! ## A028022.P18187086377374889247

`A028018(n)+A028020(n)-A028017(n)`
-/

namespace A028022.P18187086377374889247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028018 n + (A028020 n - A028017 n)

end

end A028022.P18187086377374889247

/-! ## A028022.P5708183703069794409

`Δ[A021324(n)-A021304(n)]`
-/

namespace A028022.P5708183703069794409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021324 n - A021304 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028022.P5708183703069794409

/-! ## A028022.P17085285780542874316

`2*A028023(n)-A028024(n)`
-/

namespace A028022.P17085285780542874316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028023 n - A028024 n

end

end A028022.P17085285780542874316

/-! ## A028022.P4037840404079224088

`A028021(n)+A028024(n)-A028023(n)`
-/

namespace A028022.P4037840404079224088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028021 n + (A028024 n - A028023 n)

end

end A028022.P4037840404079224088

/-!
# A028023: Expansion of 1/((1-2x)(1-9x)(1-11x)(1-12x)).

The programs for A028023, the canonical program `A028023.P5486097411109568343` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028023 has offset 0).

The definition of A028023 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028023.P8177061928968976377

`(21*12^(n+3)-35*11^(n+3)+15*9^(n+3)-2^(n+3))/630`
-/

namespace A028023.P8177061928968976377
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((21 * 12 ^ (n + 3) : ℤ) - (35 * 11 ^ (n + 3) : ℤ) + (15 * 9 ^ (n + 3) : ℤ) - (2 ^ (n + 3) : ℤ) : ℚ) / 630

end

end A028023.P8177061928968976377

namespace A028023

/-- `(21*12^(n+3)-35*11^(n+3)+15*9^(n+3)-2^(n+3))/630` -/
def P8177061928968976377.Spec : Prop :=
  ∀ n, P8177061928968976377.a n = (A028023 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8177061928968976377.correct : P8177061928968976377.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028023] [A028023.P8177061928968976377.a, A028023.P5486097411109568343.a] [A020984, A020984.P15929729813084616417.a]

end A028023

/-! ## A028023.P5486097411109568343

`A020984(n)+2*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028023

/-- `A020984(n)+2*a(n-1)` -/
def P5486097411109568343.Spec : Prop :=
  ∀ n, P5486097411109568343.a n = A028023 n

theorem P5486097411109568343.correct : P5486097411109568343.Spec := by
  intro n
  simp only [A028023]

end A028023

/-! ## A028023.P7307694448063002660

`2*A028004(n)-A028000(n)`
-/

namespace A028023.P7307694448063002660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028004 n - A028000 n

end

end A028023.P7307694448063002660

namespace A028023

/-- `2*A028004(n)-A028000(n)` -/
def P7307694448063002660.Spec : Prop :=
  ∀ n, P7307694448063002660.a n = A028023 n

end A028023

/-! ## A028023.P2177120562637677508

`2*A028022(n)-A028021(n)`
-/

namespace A028023.P2177120562637677508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028022 n - A028021 n

end

end A028023.P2177120562637677508

namespace A028023

/-- `2*A028022(n)-A028021(n)` -/
def P2177120562637677508.Spec : Prop :=
  ∀ n, P2177120562637677508.a n = A028023 n

end A028023

/-! ## A028023.P12404586478746743814

`A028014(n)+A028014(n)-A028011(n)`
-/

namespace A028023.P12404586478746743814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028014 n + (A028014 n - A028011 n)

end

end A028023.P12404586478746743814

namespace A028023

/-- `A028014(n)+A028014(n)-A028011(n)` -/
def P12404586478746743814.Spec : Prop :=
  ∀ n, P12404586478746743814.a n = A028023 n

end A028023

/-! ## A028023.P4874449408705567752

`Δ[A021304(n)-A021294(n)]`
-/

namespace A028023.P4874449408705567752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021304 n - A021294 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028023.P4874449408705567752

namespace A028023

/-- `Δ[A021304(n)-A021294(n)]` -/
def P4874449408705567752.Spec : Prop :=
  ∀ n, P4874449408705567752.a n = A028023 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4874449408705567752.correct : P4874449408705567752.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028023] [A028023.P4874449408705567752.f1, A028023.P4874449408705567752.a, A028023.P5486097411109568343.a] [A020984, A020984.P15929729813084616417.a, A021294, A021294.P11565409429936747982.a, A021304, A021304.P4544040288360977447.a]

end A028023

/-! ## A028023.P8673560259501615783

`2*A028014(n)-A028011(n)`
-/

namespace A028023.P8673560259501615783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028014 n - A028011 n

end

end A028023.P8673560259501615783

namespace A028023

/-- `2*A028014(n)-A028011(n)` -/
def P8673560259501615783.Spec : Prop :=
  ∀ n, P8673560259501615783.a n = A028023 n

end A028023

/-! ## A028023.P7317262768695245563

`A028021(n)+A028024(n)-A028022(n)`
-/

namespace A028023.P7317262768695245563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028021 n + (A028024 n - A028022 n)

end

end A028023.P7317262768695245563

namespace A028023

/-- `A028021(n)+A028024(n)-A028022(n)` -/
def P7317262768695245563.Spec : Prop :=
  ∀ n, P7317262768695245563.a n = A028023 n

end A028023

/-!
# A028024: Expansion of 1/((1-2x)(1-10x)(1-11x)(1-12x)).

The programs for A028024, the canonical program `A028024.P5272832580794478377` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028024 has offset 0).

The definition of A028024 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028024.P11342237976681919125

`(36*12^(n+3)-80*11^(n+3)+45*10^(n+3)-2^(n+3))/720`
-/

namespace A028024.P11342237976681919125
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((36 * 12 ^ (n + 3) : ℤ) - (80 * 11 ^ (n + 3) : ℤ) + (45 * 10 ^ (n + 3) : ℤ) - (2 ^ (n + 3) : ℤ) : ℚ) / 720

end

end A028024.P11342237976681919125

namespace A028024

/-- `(36*12^(n+3)-80*11^(n+3)+45*10^(n+3)-2^(n+3))/720` -/
def P11342237976681919125.Spec : Prop :=
  ∀ n, P11342237976681919125.a n = (A028024 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11342237976681919125.correct : P11342237976681919125.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028024] [A028024.P11342237976681919125.a, A028024.P5272832580794478377.a] [A021021, A021021.P2603919770948470769.a]

end A028024

/-! ## A028024.P5272832580794478377

`a(n-1)+A021021(n)+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028024

/-- `a(n-1)+A021021(n)+a(n-1)` -/
def P5272832580794478377.Spec : Prop :=
  ∀ n, P5272832580794478377.a n = A028024 n

theorem P5272832580794478377.correct : P5272832580794478377.Spec := by
  intro n
  simp only [A028024]

end A028024

/-! ## A028024.P1714342499695190584

`Δ[A021324(n)-A021314(n)]`
-/

namespace A028024.P1714342499695190584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021324 n - A021314 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028024.P1714342499695190584

namespace A028024

/-- `Δ[A021324(n)-A021314(n)]` -/
def P1714342499695190584.Spec : Prop :=
  ∀ n, P1714342499695190584.a n = A028024 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1714342499695190584.correct : P1714342499695190584.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028024] [A028024.P1714342499695190584.f1, A028024.P1714342499695190584.a, A028024.P5272832580794478377.a] [A021021, A021021.P2603919770948470769.a, A021314, A021314.P9584296389445846807.a, A021324, A021324.P10372275001688117466.a]

end A028024

/-! ## A028024.P5177266462550471044

`Δ[A021334(n)-A021324(n)]`
-/

namespace A028024.P5177266462550471044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021334 n - A021324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028024.P5177266462550471044

namespace A028024

/-- `Δ[A021334(n)-A021324(n)]` -/
def P5177266462550471044.Spec : Prop :=
  ∀ n, P5177266462550471044.a n = A028024 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5177266462550471044.correct : P5177266462550471044.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028024] [A028024.P5177266462550471044.f1, A028024.P5177266462550471044.a, A028024.P5272832580794478377.a] [A021021, A021021.P2603919770948470769.a, A021324, A021324.P10372275001688117466.a, A021334, A021334.P6469325585543703025.a]

end A028024

/-! ## A028024.P2177262628770722072

`2*A028020(n)-A028018(n)`
-/

namespace A028024.P2177262628770722072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028020 n - A028018 n

end

end A028024.P2177262628770722072

namespace A028024

/-- `2*A028020(n)-A028018(n)` -/
def P2177262628770722072.Spec : Prop :=
  ∀ n, P2177262628770722072.a n = A028024 n

end A028024

/-! ## A028024.P5404237409674194696

`2*A028023(n)-A028022(n)`
-/

namespace A028024.P5404237409674194696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028023 n - A028022 n

end

end A028024.P5404237409674194696

namespace A028024

/-- `2*A028023(n)-A028022(n)` -/
def P5404237409674194696.Spec : Prop :=
  ∀ n, P5404237409674194696.a n = A028024 n

end A028024

/-! ## A028024.P17583066363557032204

`A016326(n+1)-A016325(n+1)`
-/

namespace A028024.P17583066363557032204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016326 (n + 1) - A016325 (n + 1)

end

end A028024.P17583066363557032204

namespace A028024

/-- `A016326(n+1)-A016325(n+1)` -/
def P17583066363557032204.Spec : Prop :=
  ∀ n, P17583066363557032204.a n = A028024 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17583066363557032204.correct : P17583066363557032204.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028024] [A028024.P17583066363557032204.a, A028024.P5272832580794478377.a] [A016325, A016325.P9167250881476659031.a, A016326, A016326.P8213885468996060004.a, A021021, A021021.P2603919770948470769.a]

end A028024

/-! ## A028024.P5315403760940770238

`A028022(n)+A028023(n)-A028021(n)`
-/

namespace A028024.P5315403760940770238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028022 n + (A028023 n - A028021 n)

end

end A028024.P5315403760940770238

namespace A028024

/-- `A028022(n)+A028023(n)-A028021(n)` -/
def P5315403760940770238.Spec : Prop :=
  ∀ n, P5315403760940770238.a n = A028024 n

end A028024

/-!
# A028025: Expansion of 1/((1-3x)*(1-4x)*(1-5x)*(1-6x)).

The programs for A028025, the canonical program `A028025.P3713521141823869243` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028025 has offset 0).

The definition of A028025 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-18x+119x^2-342x^3+360x^4))` (program `A028025.P3713521141823869243`, by `A028025.P3713521141823869243.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028025.P3713521141823869243

`ogf(1/(1-18x+119x^2-342x^3+360x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028025

/-- `ogf(1/(1-18x+119x^2-342x^3+360x^4))` -/
def P3713521141823869243.Spec : Prop :=
  ∀ n, P3713521141823869243.a n = A028025 n

theorem P3713521141823869243.correct : P3713521141823869243.Spec := by
  intro n
  simp only [A028025]

end A028025

/-! ## A028025.P14754266355974012976

`A016103(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A028025.P14754266355974012976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016103 n + 3 * a (n - 1)

end

end A028025.P14754266355974012976

namespace A028025

/-- `A016103(n)+3*a(n-1)` -/
def P14754266355974012976.Spec : Prop :=
  ∀ n, P14754266355974012976.a n = A028025 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14754266355974012976.correct : P14754266355974012976.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028025] [A028025.P14754266355974012976.a, A028025.P3713521141823869243.a] [A016103, A016103.P5976294777569307564.a]

end A028025

/-! ## A028025.P6599344251456017264

`A017269(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A028025.P6599344251456017264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017269 n + 4 * a (n - 1)

end

end A028025.P6599344251456017264

namespace A028025

/-- `A017269(n)+4*a(n-1)` -/
def P6599344251456017264.Spec : Prop :=
  ∀ n, P6599344251456017264.a n = A028025 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6599344251456017264.correct : P6599344251456017264.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028025] [A028025.P6599344251456017264.a, A028025.P3713521141823869243.a] [A017269, A017269.P6427660025962019252.a]

end A028025

/-! ## A028025.P4409566276044538999

`Δ[A021354(n)-A021344(n)]`
-/

namespace A028025.P4409566276044538999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021354 n - A021344 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028025.P4409566276044538999

namespace A028025

/-- `Δ[A021354(n)-A021344(n)]` -/
def P4409566276044538999.Spec : Prop :=
  ∀ n, P4409566276044538999.a n = A028025 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4409566276044538999.correct : P4409566276044538999.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028025, Nat.add_sub_cancel, A028025.P4409566276044538999.f1, A028025.P4409566276044538999.a, A028025.P3713521141823869243.a, A021344, A021344.P500651923286587914.a, A021354, A021354.P14866241064526450960.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 119, -342, 360] [1, -13, 59, -107, 60] [1, -31, 412, -3058, 13813, -38671, 64974, -59040, 21600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -14, 67, -126, 72] [1, -17, 107, -295, 300] [1, -31, 412, -3058, 13813, -38671, 64974, -59040, 21600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -13, 59, -107, 60] [1, -18, 119, -342, 360] [1, -31, 412, -3058, 13813, -38671, 64974, -59040, 21600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 67, -126, 72] [1, -17, 107, -295, 300] [1, -31, 412, -3058, 13813, -38671, 64974, -59040, 21600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -13, 59, -107, 60] [1, -18, 119, -342, 360] [1, -31, 412, -3058, 13813, -38671, 64974, -59040, 21600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028025

/-! ## A028025.P8104828262566261442

`Δ[A021414(n)-A021354(n)]`
-/

namespace A028025.P8104828262566261442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021414 n - A021354 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028025.P8104828262566261442

namespace A028025

/-- `Δ[A021414(n)-A021354(n)]` -/
def P8104828262566261442.Spec : Prop :=
  ∀ n, P8104828262566261442.a n = A028025 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8104828262566261442.correct : P8104828262566261442.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028025, Nat.add_sub_cancel, A028025.P8104828262566261442.f1, A028025.P8104828262566261442.a, A028025.P3713521141823869243.a, A021354, A021354.P14866241064526450960.a, A021414, A021414.P12530873902836268994.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 119, -342, 360] [1, -14, 67, -126, 72] [1, -32, 438, -3340, 15461, -44244, 75780, -69984, 25920] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -15, 77, -153, 90] [1, -17, 106, -288, 288] [1, -32, 438, -3340, 15461, -44244, 75780, -69984, 25920] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -14, 67, -126, 72] [1, -18, 119, -342, 360] [1, -32, 438, -3340, 15461, -44244, 75780, -69984, 25920] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 77, -153, 90] [1, -17, 106, -288, 288] [1, -32, 438, -3340, 15461, -44244, 75780, -69984, 25920] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 67, -126, 72] [1, -18, 119, -342, 360] [1, -32, 438, -3340, 15461, -44244, 75780, -69984, 25920] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028025

/-! ## A028025.P1078074901727598955

`2*A016103(n)-A016753(n)`
-/

namespace A028025.P1078074901727598955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016103 n - A016753 n

end

end A028025.P1078074901727598955

namespace A028025

/-- `2*A016103(n)-A016753(n)` -/
def P1078074901727598955.Spec : Prop :=
  ∀ n, P1078074901727598955.a n = A028025 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1078074901727598955.correct : P1078074901727598955.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028025, Nat.add_sub_cancel, A028025.P1078074901727598955.a, A028025.P3713521141823869243.a, A016103, A016103.P5976294777569307564.a, A016753, A016753.P4778269406227184547.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 119, -342, 360] [1] [1, -18, 119, -342, 360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -12, 47, -60] [1, -6] [1, -18, 119, -342, 360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -15, 74, -120] [1, -3] [1, -18, 119, -342, 360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028025

/-! ## A028025.P4238587591171373092

`A016765(n+1)-A016753(n+1)`
-/

namespace A028025.P4238587591171373092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016765 (n + 1) - A016753 (n + 1)

end

end A028025.P4238587591171373092

namespace A028025

/-- `A016765(n+1)-A016753(n+1)` -/
def P4238587591171373092.Spec : Prop :=
  ∀ n, P4238587591171373092.a n = A028025 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4238587591171373092.correct : P4238587591171373092.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028025, Nat.add_sub_cancel, A028025.P4238587591171373092.a, A028025.P3713521141823869243.a, A016753, A016753.P4778269406227184547.a, A016765, A016765.P12707879281516995447.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 119, -342, 360] [1] [1, -18, 119, -342, 360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -13, 54, -72] [1, -5] [1, -18, 119, -342, 360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -12, 47, -60] [1, -6] [1, -18, 119, -342, 360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028025

/-! ## A028025.P11658421277416922533

`(A126629(n+2)-A126628(n+2))/2`
-/

namespace A028025.P11658421277416922533
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126629 (n + 2) - A126628 (n + 2) : ℚ) / 2

end

end A028025.P11658421277416922533

namespace A028025

/-- `(A126629(n+2)-A126628(n+2))/2` -/
def P11658421277416922533.Spec : Prop :=
  ∀ n, P11658421277416922533.a n = (A028025 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P11658421277416922533.correct : P11658421277416922533.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028025, Nat.add_sub_cancel, A028025.P11658421277416922533.a, A028025.P3713521141823869243.a, A126628, A126628.P17027644650768090544.a, A126629, A126629.P4738211352311107448.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 119, -342, 360] [1] [1, -18, 119, -342, 360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028025

/-! ## A028025.P15777930931512715878

`(A126632(n+2)-A126631(n+2))/2`
-/

namespace A028025.P15777930931512715878
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126632 (n + 2) - A126631 (n + 2) : ℚ) / 2

end

end A028025.P15777930931512715878

namespace A028025

/-- `(A126632(n+2)-A126631(n+2))/2` -/
def P15777930931512715878.Spec : Prop :=
  ∀ n, P15777930931512715878.a n = (A028025 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P15777930931512715878.correct : P15777930931512715878.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028025, Nat.add_sub_cancel, A028025.P15777930931512715878.a, A028025.P3713521141823869243.a, A126631, A126631.P1612555293829410929.a, A126632, A126632.P12192093326569028218.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 119, -342, 360] [1] [1, -18, 119, -342, 360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028025

/-! ## A028025.P17868696396984235605

`2*A028026(n)-A028032(n)`
-/

namespace A028025.P17868696396984235605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028026 n - A028032 n

end

end A028025.P17868696396984235605

namespace A028025

/-- `2*A028026(n)-A028032(n)` -/
def P17868696396984235605.Spec : Prop :=
  ∀ n, P17868696396984235605.a n = A028025 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17868696396984235605.correct : P17868696396984235605.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028025, Nat.add_sub_cancel, A028025.P17868696396984235605.a, A028025.P3713521141823869243.a, A028026, A028026.P1923192084868938032.a, A028032, A028032.P3713963102112847.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 119, -342, 360] [1, -19, 131, -389, 420] [1, -37, 592, -5350, 29869, -105493, 230178, -283680, 151200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 145, -450, 504] [1, -17, 107, -295, 300] [1, -37, 592, -5350, 29869, -105493, 230178, -283680, 151200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 131, -389, 420] [1, -18, 119, -342, 360] [1, -37, 592, -5350, 29869, -105493, 230178, -283680, 151200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028025

/-!
# A028026: Expansion of 1/((1-3x)(1-4x)(1-5x)(1-7x)).

The programs for A028026, the canonical program `A028026.P1923192084868938032` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028026 has offset 0).

The definition of A028026 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-19x+131x^2-389x^3+420x^4))` (program `A028026.P1923192084868938032`, by `A028026.P1923192084868938032.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028026.P1923192084868938032

`ogf(1/(1-19x+131x^2-389x^3+420x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028026

/-- `ogf(1/(1-19x+131x^2-389x^3+420x^4))` -/
def P1923192084868938032.Spec : Prop :=
  ∀ n, P1923192084868938032.a n = A028026 n

theorem P1923192084868938032.correct : P1923192084868938032.Spec := by
  intro n
  simp only [A028026]

end A028026

/-! ## A028026.P17713287493122255422

`(7^(n+3)-6*5^(n+3)+8*4^(n+3)-3^(n+4))/24`
-/

namespace A028026.P17713287493122255422
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((7 ^ (n + 3) : ℤ) - (6 * 5 ^ (n + 3) : ℤ) + (8 * 4 ^ (n + 3) : ℤ) - (3 ^ (n + 4) : ℤ) : ℚ) / 24

end

end A028026.P17713287493122255422

namespace A028026

/-- `(7^(n+3)-6*5^(n+3)+8*4^(n+3)-3^(n+4))/24` -/
def P17713287493122255422.Spec : Prop :=
  ∀ n, P17713287493122255422.a n = (A028026 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P17713287493122255422.correct : P17713287493122255422.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028026, Nat.add_sub_cancel, A028026.P17713287493122255422.a, A028026.P1923192084868938032.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A028026

/-! ## A028026.P16274657561358519296

`Δ[A021424(n)-A021364(n)]`
-/

namespace A028026.P16274657561358519296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021424 n - A021364 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028026.P16274657561358519296

namespace A028026

/-- `Δ[A021424(n)-A021364(n)]` -/
def P16274657561358519296.Spec : Prop :=
  ∀ n, P16274657561358519296.a n = A028026 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16274657561358519296.correct : P16274657561358519296.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028026, Nat.add_sub_cancel, A028026.P16274657561358519296.f1, A028026.P16274657561358519296.a, A028026.P1923192084868938032.a, A021364, A021364.P13091299508581558463.a, A021424, A021424.P102650957123181650.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 131, -389, 420] [1, -15, 75, -145, 84] [1, -34, 491, -3924, 18919, -56066, 98909, -93576, 35280] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -16, 86, -176, 105] [1, -18, 117, -328, 336] [1, -34, 491, -3924, 18919, -56066, 98909, -93576, 35280] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -15, 75, -145, 84] [1, -19, 131, -389, 420] [1, -34, 491, -3924, 18919, -56066, 98909, -93576, 35280] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 86, -176, 105] [1, -18, 117, -328, 336] [1, -34, 491, -3924, 18919, -56066, 98909, -93576, 35280] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 75, -145, 84] [1, -19, 131, -389, 420] [1, -34, 491, -3924, 18919, -56066, 98909, -93576, 35280] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028026

/-! ## A028026.P17353536663695620707

`Δ[A021754(n)-A021424(n)]`
-/

namespace A028026.P17353536663695620707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021754 n - A021424 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028026.P17353536663695620707

namespace A028026

/-- `Δ[A021754(n)-A021424(n)]` -/
def P17353536663695620707.Spec : Prop :=
  ∀ n, P17353536663695620707.a n = A028026 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17353536663695620707.correct : P17353536663695620707.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028026, Nat.add_sub_cancel, A028026.P17353536663695620707.f1, A028026.P17353536663695620707.a, A028026.P1923192084868938032.a, A021424, A021424.P102650957123181650.a, A021754, A021754.P98290156384513787.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 131, -389, 420] [1, -16, 86, -176, 105] [1, -35, 521, -4295, 21359, -65225, 118339, -114765, 44100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -17, 99, -223, 140] [1, -18, 116, -318, 315] [1, -35, 521, -4295, 21359, -65225, 118339, -114765, 44100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -16, 86, -176, 105] [1, -19, 131, -389, 420] [1, -35, 521, -4295, 21359, -65225, 118339, -114765, 44100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 99, -223, 140] [1, -18, 116, -318, 315] [1, -35, 521, -4295, 21359, -65225, 118339, -114765, 44100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 86, -176, 105] [1, -19, 131, -389, 420] [1, -35, 521, -4295, 21359, -65225, 118339, -114765, 44100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028026

/-! ## A028026.P1941111086670008410

`2*A021424(n)-A021344(n)`
-/

namespace A028026.P1941111086670008410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021424 n - A021344 n

end

end A028026.P1941111086670008410

namespace A028026

/-- `2*A021424(n)-A021344(n)` -/
def P1941111086670008410.Spec : Prop :=
  ∀ n, P1941111086670008410.a n = A028026 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1941111086670008410.correct : P1941111086670008410.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028026, Nat.add_sub_cancel, A028026.P1941111086670008410.a, A028026.P1923192084868938032.a, A021344, A021344.P500651923286587914.a, A021424, A021424.P102650957123181650.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 131, -389, 420] [1, -13, 59, -107, 60] [1, -32, 437, -3320, 15299, -43568, 74263, -68280, 25200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 86, -176, 105] [1, -16, 95, -248, 240] [1, -32, 437, -3320, 15299, -43568, 74263, -68280, 25200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -13, 59, -107, 60] [1, -19, 131, -389, 420] [1, -32, 437, -3320, 15299, -43568, 74263, -68280, 25200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028026

/-! ## A028026.P12217423901174945225

`2*A025959(n)-A025931(n)`
-/

namespace A028026.P12217423901174945225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025959 n - A025931 n

end

end A028026.P12217423901174945225

namespace A028026

/-- `2*A025959(n)-A025931(n)` -/
def P12217423901174945225.Spec : Prop :=
  ∀ n, P12217423901174945225.a n = A028026 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12217423901174945225.correct : P12217423901174945225.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028026, Nat.add_sub_cancel, A028026.P12217423901174945225.a, A028026.P1923192084868938032.a, A025931, A025931.P6192433816313007881.a, A025959, A025959.P5075423728799466021.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 131, -389, 420] [1, -17, 101, -247, 210] [1, -36, 555, -4782, 25167, -82776, 166013, -185430, 88200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 115, -306, 280] [1, -18, 116, -318, 315] [1, -36, 555, -4782, 25167, -82776, 166013, -185430, 88200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 101, -247, 210] [1, -19, 131, -389, 420] [1, -36, 555, -4782, 25167, -82776, 166013, -185430, 88200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028026

/-! ## A028026.P11185847642782439930

`2*A028032(n)-A028053(n)`
-/

namespace A028026.P11185847642782439930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028032 n - A028053 n

end

end A028026.P11185847642782439930

namespace A028026

/-- `2*A028032(n)-A028053(n)` -/
def P11185847642782439930.Spec : Prop :=
  ∀ n, P11185847642782439930.a n = A028026 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11185847642782439930.correct : P11185847642782439930.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028026, Nat.add_sub_cancel, A028026.P11185847642782439930.a, A028026.P1923192084868938032.a, A028032, A028032.P3713963102112847.a, A028053, A028053.P10059606726888186175.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 131, -389, 420] [1, -20, 145, -450, 504] [1, -39, 656, -6214, 36249, -133331, 301974, -385056, 211680] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 161, -531, 630] [1, -18, 117, -328, 336] [1, -39, 656, -6214, 36249, -133331, 301974, -385056, 211680] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 145, -450, 504] [1, -19, 131, -389, 420] [1, -39, 656, -6214, 36249, -133331, 301974, -385056, 211680] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028026

/-!
# A028027: Expansion of 1 / ((1 - 3*x)*(1 - 4*x)*(1 - 5*x)*(1 - 8*x)).

The programs for A028027, the canonical program `A028027.P5183383336306433763` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028027 has offset 0).

The definition of A028027 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+143x^2-436x^3+480x^4))` (program `A028027.P5183383336306433763`, by `A028027.P5183383336306433763.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028027.P5183383336306433763

`ogf(1/(1-20x+143x^2-436x^3+480x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028027

/-- `ogf(1/(1-20x+143x^2-436x^3+480x^4))` -/
def P5183383336306433763.Spec : Prop :=
  ∀ n, P5183383336306433763.a n = A028027 n

theorem P5183383336306433763.correct : P5183383336306433763.Spec := by
  intro n
  simp only [A028027]

end A028027

/-! ## A028027.P12816828639631211538

`(8^(n+3)-10*5^(n+3)+15*4^(n+3)-6*3^(n+3))/60`
-/

namespace A028027.P12816828639631211538
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((8 ^ (n + 3) : ℤ) - (10 * 5 ^ (n + 3) : ℤ) + (15 * 4 ^ (n + 3) : ℤ) - (6 * 3 ^ (n + 3) : ℤ) : ℚ) / 60

end

end A028027.P12816828639631211538

namespace A028027

/-- `(8^(n+3)-10*5^(n+3)+15*4^(n+3)-6*3^(n+3))/60` -/
def P12816828639631211538.Spec : Prop :=
  ∀ n, P12816828639631211538.a n = (A028027 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12816828639631211538.correct : P12816828639631211538.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028027, Nat.add_sub_cancel, A028027.P12816828639631211538.a, A028027.P5183383336306433763.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A028027

/-! ## A028027.P146250855424217773

`A018250(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A028027.P146250855424217773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A018250 n + 3 * a (n - 1)

end

end A028027.P146250855424217773

namespace A028027

/-- `A018250(n)+3*a(n-1)` -/
def P146250855424217773.Spec : Prop :=
  ∀ n, P146250855424217773.a n = A028027 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P146250855424217773.correct : P146250855424217773.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028027] [A028027.P146250855424217773.a, A028027.P5183383336306433763.a] [A018250, A018250.P3632611745006472584.a]

end A028027

/-! ## A028027.P5616651348989629627

`A016849(n)+5*a(n-1)` with `a(0)=1`
-/

namespace A028027.P5616651348989629627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016849 n + 5 * a (n - 1)

end

end A028027.P5616651348989629627

namespace A028027

/-- `A016849(n)+5*a(n-1)` -/
def P5616651348989629627.Spec : Prop :=
  ∀ n, P5616651348989629627.a n = A028027 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5616651348989629627.correct : P5616651348989629627.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028027] [A028027.P5616651348989629627.a, A028027.P5183383336306433763.a] [A016849, A016849.P812462295059179210.a]

end A028027

/-! ## A028027.P11473384670073793526

`2*A028033(n)-A028054(n)`
-/

namespace A028027.P11473384670073793526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028033 n - A028054 n

end

end A028027.P11473384670073793526

namespace A028027

/-- `2*A028033(n)-A028054(n)` -/
def P11473384670073793526.Spec : Prop :=
  ∀ n, P11473384670073793526.a n = A028027 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11473384670073793526.correct : P11473384670073793526.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028027, Nat.add_sub_cancel, A028027.P11473384670073793526.a, A028027.P5183383336306433763.a, A028033, A028033.P6471244570474442373.a, A028054, A028054.P15397680120491841412.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 143, -436, 480] [1, -21, 158, -504, 576] [1, -41, 721, -7103, 42886, -162560, 377952, -493056, 276480] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 175, -594, 720] [1, -19, 128, -368, 384] [1, -41, 721, -7103, 42886, -162560, 377952, -493056, 276480] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 158, -504, 576] [1, -20, 143, -436, 480] [1, -41, 721, -7103, 42886, -162560, 377952, -493056, 276480] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028027

/-! ## A028027.P18259949506500609170

`A021374(n)+A021434(n)-A021344(n)`
-/

namespace A028027.P18259949506500609170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021374 n + (A021434 n - A021344 n)

end

end A028027.P18259949506500609170

namespace A028027

/-- `A021374(n)+A021434(n)-A021344(n)` -/
def P18259949506500609170.Spec : Prop :=
  ∀ n, P18259949506500609170.a n = A028027 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18259949506500609170.correct : P18259949506500609170.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028027, Nat.add_sub_cancel, A028027.P18259949506500609170.a, A028027.P5183383336306433763.a, A021344, A021344.P500651923286587914.a, A021374, A021374.P3500286924474961342.a, A021434, A021434.P4015057971242735832.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 143, -436, 480] [1, -13, 59, -107, 60] [1, -33, 462, -3582, 16785, -48465, 83552, -77520, 28800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 95, -199, 120] [1, -16, 95, -248, 240] [1, -33, 462, -3582, 16785, -48465, 83552, -77520, 28800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 83, -164, 96] [1, -17, 107, -295, 300] [1, -33, 462, -3582, 16785, -48465, 83552, -77520, 28800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -13, 59, -107, 60] [1, -20, 143, -436, 480] [1, -33, 462, -3582, 16785, -48465, 83552, -77520, 28800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028027

/-! ## A028027.P6411042958552424959

`Δ[A021434(n)-A021374(n)]`
-/

namespace A028027.P6411042958552424959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021434 n - A021374 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028027.P6411042958552424959

namespace A028027

/-- `Δ[A021434(n)-A021374(n)]` -/
def P6411042958552424959.Spec : Prop :=
  ∀ n, P6411042958552424959.a n = A028027 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6411042958552424959.correct : P6411042958552424959.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028027, Nat.add_sub_cancel, A028027.P6411042958552424959.f1, A028027.P6411042958552424959.a, A028027.P5183383336306433763.a, A021374, A021374.P3500286924474961342.a, A021434, A021434.P4015057971242735832.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 143, -436, 480] [1, -16, 83, -164, 96] [1, -36, 546, -4548, 22701, -69240, 125072, -120576, 46080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -17, 95, -199, 120] [1, -19, 128, -368, 384] [1, -36, 546, -4548, 22701, -69240, 125072, -120576, 46080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -16, 83, -164, 96] [1, -20, 143, -436, 480] [1, -36, 546, -4548, 22701, -69240, 125072, -120576, 46080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 95, -199, 120] [1, -19, 128, -368, 384] [1, -36, 546, -4548, 22701, -69240, 125072, -120576, 46080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 83, -164, 96] [1, -20, 143, -436, 480] [1, -36, 546, -4548, 22701, -69240, 125072, -120576, 46080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028027

/-! ## A028027.P2479233627676870326

`2*A028030(n)-A028045(n)`
-/

namespace A028027.P2479233627676870326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028030 n - A028045 n

end

end A028027.P2479233627676870326

namespace A028027

/-- `2*A028030(n)-A028045(n)` -/
def P2479233627676870326.Spec : Prop :=
  ∀ n, P2479233627676870326.a n = A028027 n

end A028027

/-!
# A028028: Expansion of 1/((1-3*x)*(1-4*x)*(1-5*x)*(1-9*x)).

The programs for A028028, the canonical program `A028028.P11765546910853905069` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028028 has offset 0).

The definition of A028028 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+155x^2-483x^3+540x^4))` (program `A028028.P11765546910853905069`, by `A028028.P11765546910853905069.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028028.P11765546910853905069

`ogf(1/(1-21x+155x^2-483x^3+540x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028028

/-- `ogf(1/(1-21x+155x^2-483x^3+540x^4))` -/
def P11765546910853905069.Spec : Prop :=
  ∀ n, P11765546910853905069.a n = A028028 n

theorem P11765546910853905069.correct : P11765546910853905069.Spec := by
  intro n
  simp only [A028028]

end A028028

/-! ## A028028.P12018773882128858980

`243/40*9^n-125/8*5^n+64/5*4^n-9/4*3^n`
-/

namespace A028028.P12018773882128858980
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (243 : ℚ) / 40 * (9 ^ n : ℚ) - (125 : ℚ) / 8 * (5 ^ n : ℚ) + (64 : ℚ) / 5 * (4 ^ n : ℚ) - (9 : ℚ) / 4 * (3 ^ n : ℚ)

end

end A028028.P12018773882128858980

namespace A028028

/-- `243/40*9^n-125/8*5^n+64/5*4^n-9/4*3^n` -/
def P12018773882128858980.Spec : Prop :=
  ∀ n, P12018773882128858980.a n = (A028028 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12018773882128858980.correct : P12018773882128858980.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028028, Nat.add_sub_cancel, A028028.P12018773882128858980.a, A028028.P11765546910853905069.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A028028

/-! ## A028028.P14472866375101212500

`Δ[A021454(n)-A021379(n)]`
-/

namespace A028028.P14472866375101212500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021454 n - A021379 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028028.P14472866375101212500

namespace A028028

/-- `Δ[A021454(n)-A021379(n)]` -/
def P14472866375101212500.Spec : Prop :=
  ∀ n, P14472866375101212500.a n = A028028 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14472866375101212500.correct : P14472866375101212500.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028028, Nat.add_sub_cancel, A028028.P14472866375101212500.f1, A028028.P14472866375101212500.a, A028028.P11765546910853905069.a, A021379, A021379.P12839643759343790784.a, A021454, A021454.P13458891443214044424.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 155, -483, 540] [1, -17, 91, -183, 108] [1, -38, 603, -5212, 26807, -83766, 154269, -150984, 58320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -18, 104, -222, 135] [1, -20, 139, -408, 432] [1, -38, 603, -5212, 26807, -83766, 154269, -150984, 58320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -17, 91, -183, 108] [1, -21, 155, -483, 540] [1, -38, 603, -5212, 26807, -83766, 154269, -150984, 58320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 104, -222, 135] [1, -20, 139, -408, 432] [1, -38, 603, -5212, 26807, -83766, 154269, -150984, 58320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 91, -183, 108] [1, -21, 155, -483, 540] [1, -38, 603, -5212, 26807, -83766, 154269, -150984, 58320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028028

/-! ## A028028.P9706357290374909579

`Δ[A021772(n)-A021454(n)]`
-/

namespace A028028.P9706357290374909579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021772 n - A021454 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028028.P9706357290374909579

namespace A028028

/-- `Δ[A021772(n)-A021454(n)]` -/
def P9706357290374909579.Spec : Prop :=
  ∀ n, P9706357290374909579.a n = A028028 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9706357290374909579.correct : P9706357290374909579.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028028, Nat.add_sub_cancel, A028028.P9706357290374909579.f1, A028028.P9706357290374909579.a, A028028.P11765546910853905069.a, A021454, A021454.P13458891443214044424.a, A021772, A021772.P6663284415815659963.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 155, -483, 540] [1, -18, 104, -222, 135] [1, -39, 637, -5679, 30151, -97197, 184311, -185085, 72900] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -19, 119, -281, 180] [1, -20, 138, -396, 405] [1, -39, 637, -5679, 30151, -97197, 184311, -185085, 72900] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -18, 104, -222, 135] [1, -21, 155, -483, 540] [1, -39, 637, -5679, 30151, -97197, 184311, -185085, 72900] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 119, -281, 180] [1, -20, 138, -396, 405] [1, -39, 637, -5679, 30151, -97197, 184311, -185085, 72900] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 104, -222, 135] [1, -21, 155, -483, 540] [1, -39, 637, -5679, 30151, -97197, 184311, -185085, 72900] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028028

/-!
# A028029: Expansion of 1/((1-3x)(1-4x)(1-5x)(1-10x)).

The programs for A028029, the canonical program `A028029.P8839622255318130593` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028029 has offset 0).

The definition of A028029 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+167x^2-530x^3+600x^4))` (program `A028029.P8839622255318130593`, by `A028029.P8839622255318130593.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028029.P8839622255318130593

`ogf(1/(1-22x+167x^2-530x^3+600x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028029

/-- `ogf(1/(1-22x+167x^2-530x^3+600x^4))` -/
def P8839622255318130593.Spec : Prop :=
  ∀ n, P8839622255318130593.a n = A028029 n

theorem P8839622255318130593.correct : P8839622255318130593.Spec := by
  intro n
  simp only [A028029]

end A028029

/-! ## A028029.P5114941386363700503

`(10^(n+3)-21*5^(n+3)+35*4^(n+3)-15*3^(n+3))/210`
-/

namespace A028029.P5114941386363700503
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 ^ (n + 3) : ℤ) - (21 * 5 ^ (n + 3) : ℤ) + (35 * 4 ^ (n + 3) : ℤ) - (15 * 3 ^ (n + 3) : ℤ) : ℚ) / 210

end

end A028029.P5114941386363700503

namespace A028029

/-- `(10^(n+3)-21*5^(n+3)+35*4^(n+3)-15*3^(n+3))/210` -/
def P5114941386363700503.Spec : Prop :=
  ∀ n, P5114941386363700503.a n = (A028029 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P5114941386363700503.correct : P5114941386363700503.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028029, Nat.add_sub_cancel, A028029.P5114941386363700503.a, A028029.P8839622255318130593.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A028029

/-! ## A028029.P11733673184683336964

`A018912(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A028029.P11733673184683336964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A018912 n + 3 * a (n - 1)

end

end A028029.P11733673184683336964

namespace A028029

/-- `A018912(n)+3*a(n-1)` -/
def P11733673184683336964.Spec : Prop :=
  ∀ n, P11733673184683336964.a n = A028029 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11733673184683336964.correct : P11733673184683336964.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028029] [A028029.P11733673184683336964.a, A028029.P8839622255318130593.a] [A018912, A018912.P15710589351109860964.a]

end A028029

/-! ## A028029.P8430907734962746335

`A016753(n)+10*a(n-1)` with `a(0)=1`
-/

namespace A028029.P8430907734962746335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016753 n + 10 * a (n - 1)

end

end A028029.P8430907734962746335

namespace A028029

/-- `A016753(n)+10*a(n-1)` -/
def P8430907734962746335.Spec : Prop :=
  ∀ n, P8430907734962746335.a n = A028029 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8430907734962746335.correct : P8430907734962746335.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028029] [A028029.P8430907734962746335.a, A028029.P8839622255318130593.a] [A016753, A016753.P4778269406227184547.a]

end A028029

/-! ## A028029.P16152363468150253938

`2*A025962(n)-A025934(n)`
-/

namespace A028029.P16152363468150253938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025962 n - A025934 n

end

end A028029.P16152363468150253938

namespace A028029

/-- `2*A025962(n)-A025934(n)` -/
def P16152363468150253938.Spec : Prop :=
  ∀ n, P16152363468150253938.a n = A028029 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16152363468150253938.correct : P16152363468150253938.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028029, Nat.add_sub_cancel, A028029.P16152363468150253938.a, A028029.P8839622255318130593.a, A025934, A025934.P7806361068706034674.a, A025962, A025962.P11549914178098841906.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 167, -530, 600] [1, -20, 131, -340, 300] [1, -42, 738, -7092, 40857, -144810, 308900, -363000, 180000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 148, -420, 400] [1, -21, 149, -435, 450] [1, -42, 738, -7092, 40857, -144810, 308900, -363000, 180000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 131, -340, 300] [1, -22, 167, -530, 600] [1, -42, 738, -7092, 40857, -144810, 308900, -363000, 180000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028029

/-! ## A028029.P281107005611170757

`A021049(n)+A021144(n)-A021074(n)`
-/

namespace A028029.P281107005611170757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021049 n + (A021144 n - A021074 n)

end

end A028029.P281107005611170757

namespace A028029

/-- `A021049(n)+A021144(n)-A021074(n)` -/
def P281107005611170757.Spec : Prop :=
  ∀ n, P281107005611170757.a n = A028029 n

/-- Found by the tactic `common_recurrence`. -/
theorem P281107005611170757.correct : P281107005611170757.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028029, Nat.add_sub_cancel, A028029.P281107005611170757.a, A028029.P8839622255318130593.a, A021049, A021049.P12472805449362523376.a, A021074, A021074.P7040385720536305455.a, A021144, A021144.P1040866349038426301.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 167, -530, 600] [1, -16, 71, -116, 60] [1, -38, 590, -4880, 23549, -67922, 114100, -101400, 36000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 97, -180, 100] [1, -20, 133, -366, 360] [1, -38, 590, -4880, 23549, -67922, 114100, -101400, 36000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -12, 49, -78, 40] [1, -26, 229, -780, 900] [1, -38, 590, -4880, 23549, -67922, 114100, -101400, 36000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 71, -116, 60] [1, -22, 167, -530, 600] [1, -38, 590, -4880, 23549, -67922, 114100, -101400, 36000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028029

/-! ## A028029.P14680757188843747956

`Δ[A021464(n)-A021384(n)]`
-/

namespace A028029.P14680757188843747956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021464 n - A021384 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028029.P14680757188843747956

namespace A028029

/-- `Δ[A021464(n)-A021384(n)]` -/
def P14680757188843747956.Spec : Prop :=
  ∀ n, P14680757188843747956.a n = A028029 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14680757188843747956.correct : P14680757188843747956.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028029, Nat.add_sub_cancel, A028029.P14680757188843747956.f1, A028029.P14680757188843747956.a, A028029.P8839622255318130593.a, A021384, A021384.P5643060835469474527.a, A021464, A021464.P15147923074116986162.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 167, -530, 600] [1, -18, 99, -202, 120] [1, -40, 662, -5916, 31237, -99644, 186500, -184800, 72000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -19, 113, -245, 150] [1, -21, 150, -448, 480] [1, -40, 662, -5916, 31237, -99644, 186500, -184800, 72000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -18, 99, -202, 120] [1, -22, 167, -530, 600] [1, -40, 662, -5916, 31237, -99644, 186500, -184800, 72000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 113, -245, 150] [1, -21, 150, -448, 480] [1, -40, 662, -5916, 31237, -99644, 186500, -184800, 72000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 99, -202, 120] [1, -22, 167, -530, 600] [1, -40, 662, -5916, 31237, -99644, 186500, -184800, 72000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028029

/-! ## A028029.P7452085948103576849

`Δ[A021774(n)-A021464(n)]`
-/

namespace A028029.P7452085948103576849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021774 n - A021464 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028029.P7452085948103576849

namespace A028029

/-- `Δ[A021774(n)-A021464(n)]` -/
def P7452085948103576849.Spec : Prop :=
  ∀ n, P7452085948103576849.a n = A028029 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7452085948103576849.correct : P7452085948103576849.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028029, Nat.add_sub_cancel, A028029.P7452085948103576849.f1, A028029.P7452085948103576849.a, A028029.P8839622255318130593.a, A021464, A021464.P15147923074116986162.a, A021774, A021774.P1059246052225354503.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 167, -530, 600] [1, -19, 113, -245, 150] [1, -41, 698, -6434, 35081, -115505, 222700, -226500, 90000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -20, 129, -310, 200] [1, -21, 149, -435, 450] [1, -41, 698, -6434, 35081, -115505, 222700, -226500, 90000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -19, 113, -245, 150] [1, -22, 167, -530, 600] [1, -41, 698, -6434, 35081, -115505, 222700, -226500, 90000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 129, -310, 200] [1, -21, 149, -435, 450] [1, -41, 698, -6434, 35081, -115505, 222700, -226500, 90000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 113, -245, 150] [1, -22, 167, -530, 600] [1, -41, 698, -6434, 35081, -115505, 222700, -226500, 90000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028029

/-! ## A028029.P17144807246983291311

`A028033(n)+A028044(n)-A028056(n)`
-/

namespace A028029.P17144807246983291311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028033 n + (A028044 n - A028056 n)

end

end A028029.P17144807246983291311

namespace A028029

/-- `A028033(n)+A028044(n)-A028056(n)` -/
def P17144807246983291311.Spec : Prop :=
  ∀ n, P17144807246983291311.a n = A028029 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17144807246983291311.correct : P17144807246983291311.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028029, Nat.add_sub_cancel, A028029.P17144807246983291311.a, A028029.P8839622255318130593.a, A028033, A028033.P6471244570474442373.a, A028044, A028044.P3217071603415050511.a, A028056, A028056.P5600474672624184947.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 167, -530, 600] [1, -21, 158, -504, 576] [1, -43, 787, -8017, 49780, -193180, 458112, -607680, 345600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 203, -720, 900] [1, -19, 128, -368, 384] [1, -43, 787, -8017, 49780, -193180, 458112, -607680, 345600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 218, -776, 960] [1, -18, 119, -342, 360] [1, -43, 787, -8017, 49780, -193180, 458112, -607680, 345600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 158, -504, 576] [1, -22, 167, -530, 600] [1, -43, 787, -8017, 49780, -193180, 458112, -607680, 345600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028029

/-!
# A028030: Expansion of 1/((1-3x)(1-4x)(1-5x)(1-11x)).

The programs for A028030, the canonical program `A028030.P10058989265557616425` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028030 has offset 0).

The definition of A028030 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+179x^2-577x^3+660x^4))` (program `A028030.P10058989265557616425`, by `A028030.P10058989265557616425.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028030.P10058989265557616425

`ogf(1/(1-23x+179x^2-577x^3+660x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028030

/-- `ogf(1/(1-23x+179x^2-577x^3+660x^4))` -/
def P10058989265557616425.Spec : Prop :=
  ∀ n, P10058989265557616425.a n = A028030 n

theorem P10058989265557616425.correct : P10058989265557616425.Spec := by
  intro n
  simp only [A028030]

end A028030

/-! ## A028030.P17354880496093594523

`(11^(n+3)-28*5^(n+3)+48*4^(n+3)-21*3^(n+3))/336`
-/

namespace A028030.P17354880496093594523
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((11 ^ (n + 3) : ℤ) - (28 * 5 ^ (n + 3) : ℤ) + (48 * 4 ^ (n + 3) : ℤ) - (21 * 3 ^ (n + 3) : ℤ) : ℚ) / 336

end

end A028030.P17354880496093594523

namespace A028030

/-- `(11^(n+3)-28*5^(n+3)+48*4^(n+3)-21*3^(n+3))/336` -/
def P17354880496093594523.Spec : Prop :=
  ∀ n, P17354880496093594523.a n = (A028030 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P17354880496093594523.correct : P17354880496093594523.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028030, Nat.add_sub_cancel, A028030.P17354880496093594523.a, A028030.P10058989265557616425.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A028030

/-! ## A028030.P7817841653260344584

`A017917(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A028030.P7817841653260344584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017917 n + 4 * a (n - 1)

end

end A028030.P7817841653260344584

namespace A028030

/-- `A017917(n)+4*a(n-1)` -/
def P7817841653260344584.Spec : Prop :=
  ∀ n, P7817841653260344584.a n = A028030 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7817841653260344584.correct : P7817841653260344584.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028030] [A028030.P7817841653260344584.a, A028030.P10058989265557616425.a] [A017917, A017917.P964929443226726715.a]

end A028030

/-! ## A028030.P3970870187837087918

`A017065(n)+5*a(n-1)` with `a(0)=1`
-/

namespace A028030.P3970870187837087918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017065 n + 5 * a (n - 1)

end

end A028030.P3970870187837087918

namespace A028030

/-- `A017065(n)+5*a(n-1)` -/
def P3970870187837087918.Spec : Prop :=
  ∀ n, P3970870187837087918.a n = A028030 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3970870187837087918.correct : P3970870187837087918.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028030] [A028030.P3970870187837087918.a, A028030.P10058989265557616425.a] [A017065, A017065.P16261294259500469655.a]

end A028030

/-! ## A028030.P11029508177474973694

`2*A021784(n)-A021394(n)`
-/

namespace A028030.P11029508177474973694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021784 n - A021394 n

end

end A028030.P11029508177474973694

namespace A028030

/-- `2*A021784(n)-A021394(n)` -/
def P11029508177474973694.Spec : Prop :=
  ∀ n, P11029508177474973694.a n = A028030 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11029508177474973694.correct : P11029508177474973694.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028030, Nat.add_sub_cancel, A028030.P11029508177474973694.a, A028030.P10058989265557616425.a, A021394, A021394.P4011665387219565409.a, A021784, A021784.P2890425032740243851.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 179, -577, 660] [1, -19, 107, -221, 132] [1, -42, 723, -6660, 35991, -116874, 221765, -222024, 87120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 139, -339, 220] [1, -21, 143, -399, 396] [1, -42, 723, -6660, 35991, -116874, 221765, -222024, 87120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 107, -221, 132] [1, -23, 179, -577, 660] [1, -42, 723, -6660, 35991, -116874, 221765, -222024, 87120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028030

/-! ## A028030.P17723988067497163019

`2*A025963(n)-A025935(n)`
-/

namespace A028030.P17723988067497163019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025963 n - A025935 n

end

end A028030.P17723988067497163019

namespace A028030

/-- `2*A025963(n)-A025935(n)` -/
def P17723988067497163019.Spec : Prop :=
  ∀ n, P17723988067497163019.a n = A028030 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17723988067497163019.correct : P17723988067497163019.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028030, Nat.add_sub_cancel, A028030.P17723988067497163019.a, A028030.P10058989265557616425.a, A025935, A025935.P573524739943700715.a, A025963, A025963.P15210157227148246694.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 179, -577, 660] [1, -21, 141, -371, 330] [1, -44, 803, -7950, 46879, -169216, 366197, -435270, 217800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 159, -458, 440] [1, -22, 160, -474, 495] [1, -44, 803, -7950, 46879, -169216, 366197, -435270, 217800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 141, -371, 330] [1, -23, 179, -577, 660] [1, -44, 803, -7950, 46879, -169216, 366197, -435270, 217800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028030

/-! ## A028030.P15043978158424466648

`2*A028036(n)-A028057(n)`
-/

namespace A028030.P15043978158424466648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028036 n - A028057 n

end

end A028030.P15043978158424466648

namespace A028030

/-- `2*A028036(n)-A028057(n)` -/
def P15043978158424466648.Spec : Prop :=
  ∀ n, P15043978158424466648.a n = A028030 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15043978158424466648.correct : P15043978158424466648.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028030, Nat.add_sub_cancel, A028030.P15043978158424466648.a, A028030.P10058989265557616425.a, A028036, A028036.P949425641134687206.a, A028057, A028057.P5197919689534140541.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 179, -577, 660] [1, -24, 197, -666, 792] [1, -47, 928, -10070, 65881, -266939, 656070, -896544, 522720] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 217, -783, 990] [1, -22, 161, -488, 528] [1, -47, 928, -10070, 65881, -266939, 656070, -896544, 522720] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 197, -666, 792] [1, -23, 179, -577, 660] [1, -47, 928, -10070, 65881, -266939, 656070, -896544, 522720] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028030

/-! ## A028030.P8310366075514814083

`A021764(n)+A021924(n)-A021394(n)`
-/

namespace A028030.P8310366075514814083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021764 n + (A021924 n - A021394 n)

end

end A028030.P8310366075514814083

namespace A028030

/-- `A021764(n)+A021924(n)-A021394(n)` -/
def P8310366075514814083.Spec : Prop :=
  ∀ n, P8310366075514814083.a n = A028030 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8310366075514814083.correct : P8310366075514814083.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028030, Nat.add_sub_cancel, A028030.P8310366075514814083.a, A028030.P10058989265557616425.a, A021394, A021394.P4011665387219565409.a, A021764, A021764.P10707987546713008558.a, A021924, A021924.P5924130423377341986.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 12 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -23, 179, -577, 660] [1, -37, 558, -4470, 20721, -56469, 87200, -68624, 21120] [1, -60, 1588, -24504, 245422, -1679568, 8042516, -27088392, 63466745, -100353396, 100928528, -57478080, 13939200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -24, 187, -516, 352] [1, -36, 537, -4368, 21243, -63156, 111419, -105240, 39600] [1, -60, 1588, -24504, 245422, -1679568, 8042516, -27088392, 63466745, -100353396, 100928528, -57478080, 13939200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -18, 109, -252, 160] [1, -42, 723, -6660, 35991, -116874, 221765, -222024, 87120] [1, -60, 1588, -24504, 245422, -1679568, 8042516, -27088392, 63466745, -100353396, 100928528, -57478080, 13939200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -19, 107, -221, 132] [1, -41, 702, -6558, 36513, -123561, 245984, -258640, 105600] [1, -60, 1588, -24504, 245422, -1679568, 8042516, -27088392, 63466745, -100353396, 100928528, -57478080, 13939200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028030

/-! ## A028030.P2759261559568320854

`A025935(n)+A025963(n)-A025928(n)`
-/

namespace A028030.P2759261559568320854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025935 n + (A025963 n - A025928 n)

end

end A028030.P2759261559568320854

namespace A028030

/-- `A025935(n)+A025963(n)-A025928(n)` -/
def P2759261559568320854.Spec : Prop :=
  ∀ n, P2759261559568320854.a n = A028030 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2759261559568320854.correct : P2759261559568320854.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028030, Nat.add_sub_cancel, A028030.P2759261559568320854.a, A028030.P10058989265557616425.a, A025928, A025928.P12448923680843202092.a, A025935, A025935.P573524739943700715.a, A025963, A025963.P15210157227148246694.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 179, -577, 660] [1, -20, 125, -310, 264] [1, -43, 764, -7342, 41969, -146887, 308626, -356928, 174240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 159, -458, 440] [1, -21, 143, -399, 396] [1, -43, 764, -7342, 41969, -146887, 308626, -356928, 174240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 141, -371, 330] [1, -22, 161, -488, 528] [1, -43, 764, -7342, 41969, -146887, 308626, -356928, 174240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 125, -310, 264] [1, -23, 179, -577, 660] [1, -43, 764, -7342, 41969, -146887, 308626, -356928, 174240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028030

/-!
# A028031: Expansion of 1/((1-3x)(1-4x)(1-5x)(1-12x)).

The programs for A028031, the canonical program `A028031.P12044386049409834800` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028031 has offset 0).

The definition of A028031 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-24x+191x^2-624x^3+720x^4))` (program `A028031.P12044386049409834800`, by `A028031.P12044386049409834800.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028031.P12044386049409834800

`ogf(1/(1-24x+191x^2-624x^3+720x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028031

/-- `ogf(1/(1-24x+191x^2-624x^3+720x^4))` -/
def P12044386049409834800.Spec : Prop :=
  ∀ n, P12044386049409834800.a n = A028031 n

theorem P12044386049409834800.correct : P12044386049409834800.Spec := by
  intro n
  simp only [A028031]

end A028031

/-! ## A028031.P10857721197199582604

`(12^(n+3)-36*5^(n+3)+63*4^(n+3)-28*3^(n+3))/504`
-/

namespace A028031.P10857721197199582604
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((12 ^ (n + 3) : ℤ) - (36 * 5 ^ (n + 3) : ℤ) + (63 * 4 ^ (n + 3) : ℤ) - (28 * 3 ^ (n + 3) : ℤ) : ℚ) / 504

end

end A028031.P10857721197199582604

namespace A028031

/-- `(12^(n+3)-36*5^(n+3)+63*4^(n+3)-28*3^(n+3))/504` -/
def P10857721197199582604.Spec : Prop :=
  ∀ n, P10857721197199582604.a n = (A028031 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10857721197199582604.correct : P10857721197199582604.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028031, Nat.add_sub_cancel, A028031.P10857721197199582604.a, A028031.P12044386049409834800.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A028031

/-! ## A028031.P5058020317750146026

`A019041(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A028031.P5058020317750146026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019041 n + 3 * a (n - 1)

end

end A028031.P5058020317750146026

namespace A028031

/-- `A019041(n)+3*a(n-1)` -/
def P5058020317750146026.Spec : Prop :=
  ∀ n, P5058020317750146026.a n = A028031 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5058020317750146026.correct : P5058020317750146026.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028031] [A028031.P5058020317750146026.a, A028031.P12044386049409834800.a] [A019041, A019041.P11546893890793356001.a]

end A028031

/-! ## A028031.P8139413005861704337

`A016753(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A028031.P8139413005861704337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016753 n + 12 * a (n - 1)

end

end A028031.P8139413005861704337

namespace A028031

/-- `A016753(n)+12*a(n-1)` -/
def P8139413005861704337.Spec : Prop :=
  ∀ n, P8139413005861704337.a n = A028031 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8139413005861704337.correct : P8139413005861704337.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028031] [A028031.P8139413005861704337.a, A028031.P12044386049409834800.a] [A016753, A016753.P4778269406227184547.a]

end A028031

/-! ## A028031.P14160392483506163026

`A021794(n)+A021794(n)-A021404(n)`
-/

namespace A028031.P14160392483506163026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021794 n + (A021794 n - A021404 n)

end

end A028031.P14160392483506163026

namespace A028031

/-- `A021794(n)+A021794(n)-A021404(n)` -/
def P14160392483506163026.Spec : Prop :=
  ∀ n, P14160392483506163026.a n = A028031 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14160392483506163026.correct : P14160392483506163026.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028031, Nat.add_sub_cancel, A028031.P14160392483506163026.a, A028031.P12044386049409834800.a, A021404, A021404.P3032887642216013212.a, A021794, A021794.P8477416988508594353.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 191, -624, 720] [1, -20, 115, -240, 144] [1, -44, 786, -7444, 41069, -135456, 260064, -262656, 103680] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 149, -368, 240] [1, -22, 153, -432, 432] [1, -44, 786, -7444, 41069, -135456, 260064, -262656, 103680] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 115, -240, 144] [1, -24, 191, -624, 720] [1, -44, 786, -7444, 41069, -135456, 260064, -262656, 103680] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028031

/-! ## A028031.P3060964449140605964

`A025936(n)+A025964(n)-A025929(n)`
-/

namespace A028031.P3060964449140605964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025936 n + (A025964 n - A025929 n)

end

end A028031.P3060964449140605964

namespace A028031

/-- `A025936(n)+A025964(n)-A025929(n)` -/
def P3060964449140605964.Spec : Prop :=
  ∀ n, P3060964449140605964.a n = A028031 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3060964449140605964.correct : P3060964449140605964.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028031, Nat.add_sub_cancel, A028031.P3060964449140605964.a, A028031.P12044386049409834800.a, A025929, A025929.P1450500254308624067.a, A025936, A025936.P16454778568757350075.a, A025964, A025964.P5490970805256872022.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 191, -624, 720] [1, -21, 134, -336, 288] [1, -45, 829, -8187, 47770, -169824, 361152, -421632, 207360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 170, -496, 480] [1, -22, 153, -432, 432] [1, -45, 829, -8187, 47770, -169824, 361152, -421632, 207360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 151, -402, 360] [1, -23, 172, -528, 576] [1, -45, 829, -8187, 47770, -169824, 361152, -421632, 207360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 134, -336, 288] [1, -24, 191, -624, 720] [1, -45, 829, -8187, 47770, -169824, 361152, -421632, 207360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028031

/-! ## A028031.P18427609847133463811

`Δ[A021484(n)-A021404(n)]`
-/

namespace A028031.P18427609847133463811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021484 n - A021404 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028031.P18427609847133463811

namespace A028031

/-- `Δ[A021484(n)-A021404(n)]` -/
def P18427609847133463811.Spec : Prop :=
  ∀ n, P18427609847133463811.a n = A028031 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18427609847133463811.correct : P18427609847133463811.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028031, Nat.add_sub_cancel, A028031.P18427609847133463811.f1, A028031.P18427609847133463811.a, A028031.P12044386049409834800.a, A021404, A021404.P3032887642216013212.a, A021484, A021484.P16377536325579660163.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 191, -624, 720] [1, -20, 115, -240, 144] [1, -44, 786, -7444, 41069, -135456, 260064, -262656, 103680] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -21, 131, -291, 180] [1, -23, 172, -528, 576] [1, -44, 786, -7444, 41069, -135456, 260064, -262656, 103680] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -20, 115, -240, 144] [1, -24, 191, -624, 720] [1, -44, 786, -7444, 41069, -135456, 260064, -262656, 103680] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 131, -291, 180] [1, -23, 172, -528, 576] [1, -44, 786, -7444, 41069, -135456, 260064, -262656, 103680] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 115, -240, 144] [1, -24, 191, -624, 720] [1, -44, 786, -7444, 41069, -135456, 260064, -262656, 103680] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028031

/-! ## A028031.P4951486456387361463

`2*A021794(n)-A021404(n)`
-/

namespace A028031.P4951486456387361463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021794 n - A021404 n

end

end A028031.P4951486456387361463

namespace A028031

/-- `2*A021794(n)-A021404(n)` -/
def P4951486456387361463.Spec : Prop :=
  ∀ n, P4951486456387361463.a n = A028031 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4951486456387361463.correct : P4951486456387361463.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028031, Nat.add_sub_cancel, A028031.P4951486456387361463.a, A028031.P12044386049409834800.a, A021404, A021404.P3032887642216013212.a, A021794, A021794.P8477416988508594353.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 191, -624, 720] [1, -20, 115, -240, 144] [1, -44, 786, -7444, 41069, -135456, 260064, -262656, 103680] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 149, -368, 240] [1, -22, 153, -432, 432] [1, -44, 786, -7444, 41069, -135456, 260064, -262656, 103680] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 115, -240, 144] [1, -24, 191, -624, 720] [1, -44, 786, -7444, 41069, -135456, 260064, -262656, 103680] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028031

/-! ## A028031.P11136220936353485415

`2*A025964(n)-A025936(n)`
-/

namespace A028031.P11136220936353485415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025964 n - A025936 n

end

end A028031.P11136220936353485415

namespace A028031

/-- `2*A025964(n)-A025936(n)` -/
def P11136220936353485415.Spec : Prop :=
  ∀ n, P11136220936353485415.a n = A028031 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11136220936353485415.correct : P11136220936353485415.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028031, Nat.add_sub_cancel, A028031.P11136220936353485415.a, A028031.P12044386049409834800.a, A025936, A025936.P16454778568757350075.a, A025964, A025964.P5490970805256872022.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 191, -624, 720] [1, -22, 151, -402, 360] [1, -46, 870, -8852, 53297, -195486, 428328, -514080, 259200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 170, -496, 480] [1, -23, 171, -513, 540] [1, -46, 870, -8852, 53297, -195486, 428328, -514080, 259200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 151, -402, 360] [1, -24, 191, -624, 720] [1, -46, 870, -8852, 53297, -195486, 428328, -514080, 259200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028031

/-!
# A028032: Expansion of 1/((1-3x)(1-4x)(1-6x)(1-7x)).

The programs for A028032, the canonical program `A028032.P3713963102112847` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028032 has offset 0).

The definition of A028032 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+145x^2-450x^3+504x^4))` (program `A028032.P3713963102112847`, by `A028032.P3713963102112847.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028032.P3713963102112847

`ogf(1/(1-20x+145x^2-450x^3+504x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028032

/-- `ogf(1/(1-20x+145x^2-450x^3+504x^4))` -/
def P3713963102112847.Spec : Prop :=
  ∀ n, P3713963102112847.a n = A028032 n

theorem P3713963102112847.correct : P3713963102112847.Spec := by
  intro n
  simp only [A028032]

end A028032

/-! ## A028032.P17711119966446657567

`(7^(n+3)-2*6^(n+3)+2*4^(n+3)-3^(n+3))/12`
-/

namespace A028032.P17711119966446657567
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((7 ^ (n + 3) : ℤ) - (2 * 6 ^ (n + 3) : ℤ) + (2 * 4 ^ (n + 3) : ℤ) - (3 ^ (n + 3) : ℤ) : ℚ) / 12

end

end A028032.P17711119966446657567

namespace A028032

/-- `(7^(n+3)-2*6^(n+3)+2*4^(n+3)-3^(n+3))/12` -/
def P17711119966446657567.Spec : Prop :=
  ∀ n, P17711119966446657567.a n = (A028032 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P17711119966446657567.correct : P17711119966446657567.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028032, Nat.add_sub_cancel, A028032.P17711119966446657567.a, A028032.P3713963102112847.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A028032

/-! ## A028032.P1185249201229276202

`a(n-1)+a(n-1)+A019316(n)+a(n-1)` with `a(0)=1`
-/

namespace A028032.P1185249201229276202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (a (n - 1) + (A019316 n + a (n - 1)))

end

end A028032.P1185249201229276202

namespace A028032

/-- `a(n-1)+a(n-1)+A019316(n)+a(n-1)` -/
def P1185249201229276202.Spec : Prop :=
  ∀ n, P1185249201229276202.a n = A028032 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1185249201229276202.correct : P1185249201229276202.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028032] [A028032.P1185249201229276202.a, A028032.P3713963102112847.a] [A019316, A019316.P16142719524141664612.a]

end A028032

/-! ## A028032.P14472863431289528019

`Δ[A021364(n)-A021354(n)]`
-/

namespace A028032.P14472863431289528019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021364 n - A021354 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028032.P14472863431289528019

namespace A028032

/-- `Δ[A021364(n)-A021354(n)]` -/
def P14472863431289528019.Spec : Prop :=
  ∀ n, P14472863431289528019.a n = A028032 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14472863431289528019.correct : P14472863431289528019.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028032, Nat.add_sub_cancel, A028032.P14472863431289528019.f1, A028032.P14472863431289528019.a, A028032.P3713963102112847.a, A021354, A021354.P14866241064526450960.a, A021364, A021364.P13091299508581558463.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 145, -450, 504] [1, -14, 67, -126, 72] [1, -34, 492, -3946, 19111, -56916, 100908, -95904, 36288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -15, 75, -145, 84] [1, -19, 132, -396, 432] [1, -34, 492, -3946, 19111, -56916, 100908, -95904, 36288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -14, 67, -126, 72] [1, -20, 145, -450, 504] [1, -34, 492, -3946, 19111, -56916, 100908, -95904, 36288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 75, -145, 84] [1, -19, 132, -396, 432] [1, -34, 492, -3946, 19111, -56916, 100908, -95904, 36288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 67, -126, 72] [1, -20, 145, -450, 504] [1, -34, 492, -3946, 19111, -56916, 100908, -95904, 36288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028032

/-! ## A028032.P3454844260938731903

`2*A021494(n)-A021354(n)`
-/

namespace A028032.P3454844260938731903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021494 n - A021354 n

end

end A028032.P3454844260938731903

namespace A028032

/-- `2*A021494(n)-A021354(n)` -/
def P3454844260938731903.Spec : Prop :=
  ∀ n, P3454844260938731903.a n = A028032 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3454844260938731903.correct : P3454844260938731903.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028032, Nat.add_sub_cancel, A028032.P3454844260938731903.a, A028032.P3713963102112847.a, A021354, A021354.P14866241064526450960.a, A021494, A021494.P11943266353281723206.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 145, -450, 504] [1, -14, 67, -126, 72] [1, -34, 492, -3946, 19111, -56916, 100908, -95904, 36288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 97, -207, 126] [1, -17, 106, -288, 288] [1, -34, 492, -3946, 19111, -56916, 100908, -95904, 36288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 67, -126, 72] [1, -20, 145, -450, 504] [1, -34, 492, -3946, 19111, -56916, 100908, -95904, 36288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028032

/-! ## A028032.P16248882976445785074

`2*A025965(n)-A025937(n)`
-/

namespace A028032.P16248882976445785074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025965 n - A025937 n

end

end A028032.P16248882976445785074

namespace A028032

/-- `2*A025965(n)-A025937(n)` -/
def P16248882976445785074.Spec : Prop :=
  ∀ n, P16248882976445785074.a n = A028032 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16248882976445785074.correct : P16248882976445785074.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028032, Nat.add_sub_cancel, A028032.P16248882976445785074.a, A028032.P3713963102112847.a, A025937, A025937.P16511030986786114502.a, A025965, A025965.P5113574865928377612.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 145, -450, 504] [1, -18, 113, -288, 252] [1, -38, 618, -5608, 31001, -106722, 223092, -258552, 127008] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 128, -356, 336] [1, -19, 129, -369, 378] [1, -38, 618, -5608, 31001, -106722, 223092, -258552, 127008] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 113, -288, 252] [1, -20, 145, -450, 504] [1, -38, 618, -5608, 31001, -106722, 223092, -258552, 127008] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028032

/-! ## A028032.P2878222889514438535

`2*A028026(n)-A028025(n)`
-/

namespace A028032.P2878222889514438535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028026 n - A028025 n

end

end A028032.P2878222889514438535

namespace A028032

/-- `2*A028026(n)-A028025(n)` -/
def P2878222889514438535.Spec : Prop :=
  ∀ n, P2878222889514438535.a n = A028032 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2878222889514438535.correct : P2878222889514438535.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028032, Nat.add_sub_cancel, A028032.P2878222889514438535.a, A028032.P3713963102112847.a, A028025, A028025.P3713521141823869243.a, A028026, A028026.P1923192084868938032.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 145, -450, 504] [1, -18, 119, -342, 360] [1, -38, 624, -5782, 33059, -119412, 266076, -334368, 181440] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 131, -389, 420] [1, -19, 132, -396, 432] [1, -38, 624, -5782, 33059, -119412, 266076, -334368, 181440] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 119, -342, 360] [1, -20, 145, -450, 504] [1, -38, 624, -5782, 33059, -119412, 266076, -334368, 181440] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028032

/-! ## A028032.P7106443310827658462

`Δ[A021804(n)-A021494(n)]`
-/

namespace A028032.P7106443310827658462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021804 n - A021494 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028032.P7106443310827658462

namespace A028032

/-- `Δ[A021804(n)-A021494(n)]` -/
def P7106443310827658462.Spec : Prop :=
  ∀ n, P7106443310827658462.a n = A028032 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7106443310827658462.correct : P7106443310827658462.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028032, Nat.add_sub_cancel, A028032.P7106443310827658462.f1, A028032.P7106443310827658462.a, A028032.P3713963102112847.a, A021494, A021494.P11943266353281723206.a, A021804, A021804.P15920761303070559128.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 145, -450, 504] [1, -17, 97, -207, 126] [1, -37, 582, -5062, 26485, -84753, 160308, -161028, 63504] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -18, 111, -262, 168] [1, -19, 129, -369, 378] [1, -37, 582, -5062, 26485, -84753, 160308, -161028, 63504] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -17, 97, -207, 126] [1, -20, 145, -450, 504] [1, -37, 582, -5062, 26485, -84753, 160308, -161028, 63504] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 111, -262, 168] [1, -19, 129, -369, 378] [1, -37, 582, -5062, 26485, -84753, 160308, -161028, 63504] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 97, -207, 126] [1, -20, 145, -450, 504] [1, -37, 582, -5062, 26485, -84753, 160308, -161028, 63504] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028032

/-! ## A028032.P16096155447189836901

`2*A028035(n)-A028076(n)`
-/

namespace A028032.P16096155447189836901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028035 n - A028076 n

end

end A028032.P16096155447189836901

namespace A028032

/-- `2*A028035(n)-A028076(n)` -/
def P16096155447189836901.Spec : Prop :=
  ∀ n, P16096155447189836901.a n = A028032 n

end A028032

/-! ## A028032.P14357140253435288899

`2*A028036(n)-A028133(n)`
-/

namespace A028032.P14357140253435288899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028036 n - A028133 n

end

end A028032.P14357140253435288899

namespace A028032

/-- `2*A028036(n)-A028133(n)` -/
def P14357140253435288899.Spec : Prop :=
  ∀ n, P14357140253435288899.a n = A028032 n

end A028032

/-!
# A028033: Expansion of 1/((1-3x)(1-4x)(1-6x)(1-8x)).

The programs for A028033, the canonical program `A028033.P6471244570474442373` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028033 has offset 0).

The definition of A028033 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+158x^2-504x^3+576x^4))` (program `A028033.P6471244570474442373`, by `A028033.P6471244570474442373.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028033.P6471244570474442373

`ogf(1/(1-21x+158x^2-504x^3+576x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028033

/-- `ogf(1/(1-21x+158x^2-504x^3+576x^4))` -/
def P6471244570474442373.Spec : Prop :=
  ∀ n, P6471244570474442373.a n = A028033 n

theorem P6471244570474442373.correct : P6471244570474442373.Spec := by
  intro n
  simp only [A028033]

end A028033

/-! ## A028033.P5326427776762067664

`Δ[A016214(n)-A016222(n)]`
-/

namespace A028033.P5326427776762067664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016214 n - A016222 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028033.P5326427776762067664

namespace A028033

/-- `Δ[A016214(n)-A016222(n)]` -/
def P5326427776762067664.Spec : Prop :=
  ∀ n, P5326427776762067664.a n = A028033 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5326427776762067664.correct : P5326427776762067664.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028033, Nat.add_sub_cancel, A028033.P5326427776762067664.f1, A028033.P5326427776762067664.a, A028033.P6471244570474442373.a, A016214, A016214.P5556812510382951738.a, A016222, A016222.P9048036607457873513.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -21, 158, -504, 576] [1, -12, 35, -24] [1, -33, 445, -3159, 12658, -28344, 32256, -13824] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -11, 34, -24] [1, -22, 169, -528, 576] [1, -33, 445, -3159, 12658, -28344, 32256, -13824] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -12, 35, -24] [1, -21, 158, -504, 576] [1, -33, 445, -3159, 12658, -28344, 32256, -13824] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -11, 34, -24] [1, -22, 169, -528, 576] [1, -33, 445, -3159, 12658, -28344, 32256, -13824] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -12, 35, -24] [1, -21, 158, -504, 576] [1, -33, 445, -3159, 12658, -28344, 32256, -13824] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028033

/-! ## A028033.P7342905289593050797

`(A028038(n)+A028032(n))/2`
-/

namespace A028033.P7342905289593050797
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028038 n + A028032 n : ℚ) / 2

end

end A028033.P7342905289593050797

namespace A028033

/-- `(A028038(n)+A028032(n))/2` -/
def P7342905289593050797.Spec : Prop :=
  ∀ n, P7342905289593050797.a n = (A028033 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P7342905289593050797.correct : P7342905289593050797.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028033, Nat.add_sub_cancel, A028033.P7342905289593050797.a, A028033.P6471244570474442373.a, A028032, A028032.P3713963102112847.a, A028038, A028038.P13000999380578106198.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 158, -504, 576] [1, -20, 145, -450, 504] [1, -41, 723, -7159, 43520, -166284, 389952, -513216, 290304] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 173, -572, 672] [1, -19, 132, -396, 432] [1, -41, 723, -7159, 43520, -166284, 389952, -513216, 290304] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 145, -450, 504] [1, -21, 158, -504, 576] [1, -41, 723, -7159, 43520, -166284, 389952, -513216, 290304] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028033

/-! ## A028033.P2572734842822734106

`2*A028054(n)-A028110(n)`
-/

namespace A028033.P2572734842822734106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028054 n - A028110 n

end

end A028033.P2572734842822734106

namespace A028033

/-- `2*A028054(n)-A028110(n)` -/
def P2572734842822734106.Spec : Prop :=
  ∀ n, P2572734842822734106.a n = A028033 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2572734842822734106.correct : P2572734842822734106.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028033, Nat.add_sub_cancel, A028033.P2572734842822734106.a, A028033.P6471244570474442373.a, A028054, A028054.P15397680120491841412.a, A028110, A028110.P16946968270700974550.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 158, -504, 576] [1, -22, 175, -594, 720] [1, -43, 795, -8249, 52508, -209844, 513936, -705024, 414720] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 194, -712, 960] [1, -20, 141, -414, 432] [1, -43, 795, -8249, 52508, -209844, 513936, -705024, 414720] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 175, -594, 720] [1, -21, 158, -504, 576] [1, -43, 795, -8249, 52508, -209844, 513936, -705024, 414720] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028033

/-! ## A028033.P17974000375311839983

`A016140(n+1)-A016149(n+1)`
-/

namespace A028033.P17974000375311839983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016140 (n + 1) - A016149 (n + 1)

end

end A028033.P17974000375311839983

namespace A028033

/-- `A016140(n+1)-A016149(n+1)` -/
def P17974000375311839983.Spec : Prop :=
  ∀ n, P17974000375311839983.a n = A028033 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17974000375311839983.correct : P17974000375311839983.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028033, Nat.add_sub_cancel, A028033.P17974000375311839983.a, A028033.P6471244570474442373.a, A016140, A016140.P9756361888958634665.a, A016149, A016149.P6860525270807941389.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -21, 158, -504, 576] [1] [1, -21, 158, -504, 576] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -10, 24] [1, -11, 24] [1, -21, 158, -504, 576] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -11, 24] [1, -10, 24] [1, -21, 158, -504, 576] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028033

/-! ## A028033.P4132173133886480643

`Δ[A021814(n)-A021503(n)]`
-/

namespace A028033.P4132173133886480643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021814 n - A021503 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028033.P4132173133886480643

namespace A028033

/-- `Δ[A021814(n)-A021503(n)]` -/
def P4132173133886480643.Spec : Prop :=
  ∀ n, P4132173133886480643.a n = A028033 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4132173133886480643.correct : P4132173133886480643.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028033, Nat.add_sub_cancel, A028033.P4132173133886480643.f1, A028033.P4132173133886480643.a, A028033.P6471244570474442373.a, A021503, A021503.P17777882166042042487.a, A021814, A021814.P9641796085075778855.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 158, -504, 576] [1, -18, 107, -234, 144] [1, -39, 643, -5829, 31612, -104292, 202320, -207360, 82944] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -19, 122, -296, 192] [1, -20, 141, -414, 432] [1, -39, 643, -5829, 31612, -104292, 202320, -207360, 82944] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -18, 107, -234, 144] [1, -21, 158, -504, 576] [1, -39, 643, -5829, 31612, -104292, 202320, -207360, 82944] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 122, -296, 192] [1, -20, 141, -414, 432] [1, -39, 643, -5829, 31612, -104292, 202320, -207360, 82944] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 107, -234, 144] [1, -21, 158, -504, 576] [1, -39, 643, -5829, 31612, -104292, 202320, -207360, 82944] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028033

/-! ## A028033.P8330213316256738660

`2*A028035(n)-A028044(n)`
-/

namespace A028033.P8330213316256738660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028035 n - A028044 n

end

end A028033.P8330213316256738660

namespace A028033

/-- `2*A028035(n)-A028044(n)` -/
def P8330213316256738660.Spec : Prop :=
  ∀ n, P8330213316256738660.a n = A028033 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8330213316256738660.correct : P8330213316256738660.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028033, Nat.add_sub_cancel, A028033.P8330213316256738660.a, A028033.P6471244570474442373.a, A028035, A028035.P14179390172017265055.a, A028044, A028044.P3217071603415050511.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 158, -504, 576] [1, -23, 184, -612, 720] [1, -44, 825, -8614, 54812, -217800, 528192, -715392, 414720] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 218, -776, 960] [1, -19, 132, -396, 432] [1, -44, 825, -8614, 54812, -217800, 528192, -715392, 414720] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 184, -612, 720] [1, -21, 158, -504, 576] [1, -44, 825, -8614, 54812, -217800, 528192, -715392, 414720] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028033

/-!
# A028034: Expansion of 1/((1-3x)(1-4x)(1-6x)(1-9x)).

The programs for A028034, the canonical program `A028034.P2548755882178282930` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028034 has offset 0).

The definition of A028034 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+171x^2-558x^3+648x^4))` (program `A028034.P2548755882178282930`, by `A028034.P2548755882178282930.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028034.P2548755882178282930

`ogf(1/(1-22x+171x^2-558x^3+648x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028034

/-- `ogf(1/(1-22x+171x^2-558x^3+648x^4))` -/
def P2548755882178282930.Spec : Prop :=
  ∀ n, P2548755882178282930.a n = A028034 n

theorem P2548755882178282930.correct : P2548755882178282930.Spec := by
  intro n
  simp only [A028034]

end A028034

/-! ## A028034.P11537605159952484375

`(9^(n+3)-5*6^(n+3)+9*4^(n+3)-5*3^(n+3))/90`
-/

namespace A028034.P11537605159952484375
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 ^ (n + 3) : ℤ) - (5 * 6 ^ (n + 3) : ℤ) + (9 * 4 ^ (n + 3) : ℤ) - (5 * 3 ^ (n + 3) : ℤ) : ℚ) / 90

end

end A028034.P11537605159952484375

namespace A028034

/-- `(9^(n+3)-5*6^(n+3)+9*4^(n+3)-5*3^(n+3))/90` -/
def P11537605159952484375.Spec : Prop :=
  ∀ n, P11537605159952484375.a n = (A028034 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11537605159952484375.correct : P11537605159952484375.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028034, Nat.add_sub_cancel, A028034.P11537605159952484375.a, A028034.P2548755882178282930.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A028034

/-! ## A028034.P5996553873998948589

`A019443(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A028034.P5996553873998948589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019443 n + 3 * a (n - 1)

end

end A028034.P5996553873998948589

namespace A028034

/-- `A019443(n)+3*a(n-1)` -/
def P5996553873998948589.Spec : Prop :=
  ∀ n, P5996553873998948589.a n = A028034 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5996553873998948589.correct : P5996553873998948589.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028034] [A028034.P5996553873998948589.a, A028034.P2548755882178282930.a] [A019443, A019443.P1733080711529265469.a]

end A028034

/-! ## A028034.P12053485832887062402

`A017933(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A028034.P12053485832887062402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017933 n + 4 * a (n - 1)

end

end A028034.P12053485832887062402

namespace A028034

/-- `A017933(n)+4*a(n-1)` -/
def P12053485832887062402.Spec : Prop :=
  ∀ n, P12053485832887062402.a n = A028034 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12053485832887062402.correct : P12053485832887062402.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028034] [A028034.P12053485832887062402.a, A028034.P2548755882178282930.a] [A017933, A017933.P12837446611480350974.a]

end A028034

/-! ## A028034.P16534116035022150400

`A016765(n)+9*a(n-1)` with `a(0)=1`
-/

namespace A028034.P16534116035022150400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016765 n + 9 * a (n - 1)

end

end A028034.P16534116035022150400

namespace A028034

/-- `A016765(n)+9*a(n-1)` -/
def P16534116035022150400.Spec : Prop :=
  ∀ n, P16534116035022150400.a n = A028034 n

/-! `P16534116035022150400.correct` is a hand-written proof in `Proof.A028.A028034.P16534116035022150400`. -/

end A028034

/-! ## A028034.P134204425815411048

`a(n-1)+A016909(n)+5*a(n-1)` with `a(0)=1`
-/

namespace A028034.P134204425815411048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A016909 n + 5 * a (n - 1)

end

end A028034.P134204425815411048

namespace A028034

/-- `a(n-1)+A016909(n)+5*a(n-1)` -/
def P134204425815411048.Spec : Prop :=
  ∀ n, P134204425815411048.a n = A028034 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P134204425815411048.correct : P134204425815411048.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028034] [A028034.P134204425815411048.a, A028034.P2548755882178282930.a] [A016909, A016909.P4694015933510336226.a]

end A028034

/-! ## A028034.P17416411224659340142

`2*A025967(n)-A025939(n)`
-/

namespace A028034.P17416411224659340142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025967 n - A025939 n

end

end A028034.P17416411224659340142

namespace A028034

/-- `2*A025967(n)-A025939(n)` -/
def P17416411224659340142.Spec : Prop :=
  ∀ n, P17416411224659340142.a n = A028034 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17416411224659340142.correct : P17416411224659340142.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028034, Nat.add_sub_cancel, A028034.P17416411224659340142.a, A028034.P2548755882178282930.a, A025939, A025939.P14170853985063328595.a, A025967, A025967.P18256091866271679677.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 171, -558, 648] [1, -20, 135, -360, 324] [1, -42, 746, -7308, 43137, -156978, 343764, -414072, 209952] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 152, -444, 432] [1, -21, 153, -459, 486] [1, -42, 746, -7308, 43137, -156978, 343764, -414072, 209952] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 135, -360, 324] [1, -22, 171, -558, 648] [1, -42, 746, -7308, 43137, -156978, 343764, -414072, 209952] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028034

/-! ## A028034.P13495616616342729052

`2*A028055(n)-A028111(n)`
-/

namespace A028034.P13495616616342729052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028055 n - A028111 n

end

end A028034.P13495616616342729052

namespace A028034

/-- `2*A028055(n)-A028111(n)` -/
def P13495616616342729052.Spec : Prop :=
  ∀ n, P13495616616342729052.a n = A028034 n

end A028034

/-! ## A028034.P12584581359677216636

`A021379(n)+A021504(n)-A021354(n)`
-/

namespace A028034.P12584581359677216636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021379 n + (A021504 n - A021354 n)

end

end A028034.P12584581359677216636

namespace A028034

/-- `A021379(n)+A021504(n)-A021354(n)` -/
def P12584581359677216636.Spec : Prop :=
  ∀ n, P12584581359677216636.a n = A028034 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12584581359677216636.correct : P12584581359677216636.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028034, Nat.add_sub_cancel, A028034.P12584581359677216636.a, A028034.P2548755882178282930.a, A021354, A021354.P14866241064526450960.a, A021379, A021379.P12839643759343790784.a, A021504, A021504.P15521397290571296023.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 171, -558, 648] [1, -14, 67, -126, 72] [1, -36, 546, -4552, 22761, -69588, 126036, -121824, 46656] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 117, -261, 162] [1, -17, 106, -288, 288] [1, -36, 546, -4552, 22761, -69588, 126036, -121824, 46656] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 91, -183, 108] [1, -19, 132, -396, 432] [1, -36, 546, -4552, 22761, -69588, 126036, -121824, 46656] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 67, -126, 72] [1, -22, 171, -558, 648] [1, -36, 546, -4552, 22761, -69588, 126036, -121824, 46656] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028034

/-! ## A028034.P18107107572982223784

`Δ[A021824(n)-A021504(n)]`
-/

namespace A028034.P18107107572982223784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021824 n - A021504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028034.P18107107572982223784

namespace A028034

/-- `Δ[A021824(n)-A021504(n)]` -/
def P18107107572982223784.Spec : Prop :=
  ∀ n, P18107107572982223784.a n = A028034 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18107107572982223784.correct : P18107107572982223784.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028034, Nat.add_sub_cancel, A028034.P18107107572982223784.f1, A028034.P18107107572982223784.a, A028034.P2548755882178282930.a, A021504, A021504.P15521397290571296023.a, A021824, A021824.P16481986653914597002.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 171, -558, 648] [1, -19, 117, -261, 162] [1, -41, 706, -6642, 37161, -125793, 249156, -259524, 104976] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -20, 133, -330, 216] [1, -21, 153, -459, 486] [1, -41, 706, -6642, 37161, -125793, 249156, -259524, 104976] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -19, 117, -261, 162] [1, -22, 171, -558, 648] [1, -41, 706, -6642, 37161, -125793, 249156, -259524, 104976] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 133, -330, 216] [1, -21, 153, -459, 486] [1, -41, 706, -6642, 37161, -125793, 249156, -259524, 104976] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 117, -261, 162] [1, -22, 171, -558, 648] [1, -41, 706, -6642, 37161, -125793, 249156, -259524, 104976] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028034

/-!
# A028035: Expansion of 1/((1-3x)(1-4x)(1-6x)(1-10x)).

The programs for A028035, the canonical program `A028035.P14179390172017265055` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028035 has offset 0).

The definition of A028035 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+184x^2-612x^3+720x^4))` (program `A028035.P14179390172017265055`, by `A028035.P14179390172017265055.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028035.P14179390172017265055

`ogf(1/(1-23x+184x^2-612x^3+720x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028035

/-- `ogf(1/(1-23x+184x^2-612x^3+720x^4))` -/
def P14179390172017265055.Spec : Prop :=
  ∀ n, P14179390172017265055.a n = A028035 n

theorem P14179390172017265055.correct : P14179390172017265055.Spec := by
  intro n
  simp only [A028035]

end A028035

/-! ## A028035.P10814708552198430760

`(10^(n+3)-7*6^(n+3)+14*4^(n+3)-8*3^(n+3))/168`
-/

namespace A028035.P10814708552198430760
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 ^ (n + 3) : ℤ) - (7 * 6 ^ (n + 3) : ℤ) + (14 * 4 ^ (n + 3) : ℤ) - (8 * 3 ^ (n + 3) : ℤ) : ℚ) / 168

end

end A028035.P10814708552198430760

namespace A028035

/-- `(10^(n+3)-7*6^(n+3)+14*4^(n+3)-8*3^(n+3))/168` -/
def P10814708552198430760.Spec : Prop :=
  ∀ n, P10814708552198430760.a n = (A028035 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10814708552198430760.correct : P10814708552198430760.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028035, Nat.add_sub_cancel, A028035.P10814708552198430760.a, A028035.P14179390172017265055.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A028035

/-! ## A028035.P10285559136102962896

`a(n-1)+a(n-1)+A019483(n)+a(n-1)` with `a(0)=1`
-/

namespace A028035.P10285559136102962896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (a (n - 1) + (A019483 n + a (n - 1)))

end

end A028035.P10285559136102962896

namespace A028035

/-- `a(n-1)+a(n-1)+A019483(n)+a(n-1)` -/
def P10285559136102962896.Spec : Prop :=
  ∀ n, P10285559136102962896.a n = A028035 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10285559136102962896.correct : P10285559136102962896.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028035] [A028035.P10285559136102962896.a, A028035.P14179390172017265055.a] [A019483, A019483.P14845587659777777394.a]

end A028035

/-! ## A028035.P9123577667297382357

`2*A025940(n)-A025927(n)`
-/

namespace A028035.P9123577667297382357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025940 n - A025927 n

end

end A028035.P9123577667297382357

namespace A028035

/-- `2*A025940(n)-A025927(n)` -/
def P9123577667297382357.Spec : Prop :=
  ∀ n, P9123577667297382357.a n = A028035 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9123577667297382357.correct : P9123577667297382357.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028035, Nat.add_sub_cancel, A028035.P9123577667297382357.a, A028035.P14179390172017265055.a, A025927, A025927.P65022773241989024.a, A025940, A025940.P3738193732538223966.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 184, -612, 720] [1, -19, 116, -284, 240] [1, -42, 737, -7060, 40464, -142448, 301488, -351360, 172800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 146, -396, 360] [1, -21, 150, -448, 480] [1, -42, 737, -7060, 40464, -142448, 301488, -351360, 172800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 116, -284, 240] [1, -23, 184, -612, 720] [1, -42, 737, -7060, 40464, -142448, 301488, -351360, 172800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028035

/-! ## A028035.P17949683109734532223

`6*a(n-1)+A016981(n)+A000007(n)` with `a(0)=1`
-/

namespace A028035.P17949683109734532223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  6 * a (n - 1) + (A016981 n + A000007 n)

end

end A028035.P17949683109734532223

namespace A028035

/-- `6*a(n-1)+A016981(n)+A000007(n)` -/
def P17949683109734532223.Spec : Prop :=
  ∀ n, P17949683109734532223.a n = A028035 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17949683109734532223.correct : P17949683109734532223.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028035] [A028035.P17949683109734532223.a, A028035.P14179390172017265055.a] [A000007, A000007.P6599383543502402472.a, A016981, A016981.P17017557752430919804.a]

end A028035

/-! ## A028035.P10457770057667564411

`A025938(n)+A025949(n)-A025927(n)`
-/

namespace A028035.P10457770057667564411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025938 n + (A025949 n - A025927 n)

end

end A028035.P10457770057667564411

namespace A028035

/-- `A025938(n)+A025949(n)-A025927(n)` -/
def P10457770057667564411.Spec : Prop :=
  ∀ n, P10457770057667564411.a n = A028035 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10457770057667564411.correct : P10457770057667564411.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028035, Nat.add_sub_cancel, A028035.P10457770057667564411.a, A028035.P14179390172017265055.a, A025927, A025927.P65022773241989024.a, A025938, A025938.P1078947030807843564.a, A025949, A025949.P18230896524775221650.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 12 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -23, 184, -612, 720] [1, -38, 601, -5168, 26464, -82832, 155184, -159552, 69120] [1, -61, 1659, -26595, 279888, -2037588, 10525232, -38886800, 102039936, -185558976, 222096384, -157178880, 49766400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -23, 176, -508, 480] [1, -38, 609, -5392, 28904, -96192, 194256, -217728, 103680] [1, -61, 1659, -26595, 279888, -2037588, 10525232, -38886800, 102039936, -185558976, 222096384, -157178880, 49766400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -19, 124, -324, 288] [1, -42, 737, -7060, 40464, -142448, 301488, -351360, 172800] [1, -61, 1659, -26595, 279888, -2037588, 10525232, -38886800, 102039936, -185558976, 222096384, -157178880, 49766400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -19, 116, -284, 240] [1, -42, 745, -7284, 42904, -155808, 340560, -409536, 207360] [1, -61, 1659, -26595, 279888, -2037588, 10525232, -38886800, 102039936, -185558976, 222096384, -157178880, 49766400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028035

/-! ## A028035.P3014339035334007232

`A025945(n)+A025965(n)-A025937(n)`
-/

namespace A028035.P3014339035334007232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025945 n + (A025965 n - A025937 n)

end

end A028035.P3014339035334007232

namespace A028035

/-- `A025945(n)+A025965(n)-A025937(n)` -/
def P3014339035334007232.Spec : Prop :=
  ∀ n, P3014339035334007232.a n = A028035 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3014339035334007232.correct : P3014339035334007232.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028035, Nat.add_sub_cancel, A028035.P3014339035334007232.a, A028035.P14179390172017265055.a, A025937, A025937.P16511030986786114502.a, A025945, A025945.P11866499576573147729.a, A025965, A025965.P5113574865928377612.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 184, -612, 720] [1, -18, 113, -288, 252] [1, -41, 711, -6811, 39404, -140904, 303984, -361584, 181440] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 128, -356, 336] [1, -22, 165, -504, 540] [1, -41, 711, -6811, 39404, -140904, 303984, -361584, 181440] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 161, -452, 420] [1, -19, 132, -396, 432] [1, -41, 711, -6811, 39404, -140904, 303984, -361584, 181440] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 113, -288, 252] [1, -23, 184, -612, 720] [1, -41, 711, -6811, 39404, -140904, 303984, -361584, 181440] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028035

/-! ## A028035.P8767261608311675282

`Δ[A021829(n)-A021514(n)]`
-/

namespace A028035.P8767261608311675282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021829 n - A021514 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028035.P8767261608311675282

namespace A028035

/-- `Δ[A021829(n)-A021514(n)]` -/
def P8767261608311675282.Spec : Prop :=
  ∀ n, P8767261608311675282.a n = A028035 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8767261608311675282.correct : P8767261608311675282.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028035, Nat.add_sub_cancel, A028035.P8767261608311675282.f1, A028035.P8767261608311675282.a, A028035.P14179390172017265055.a, A021514, A021514.P17346643647973288659.a, A021829, A021829.P16155495565926117822.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 184, -612, 720] [1, -20, 127, -288, 180] [1, -43, 771, -7501, 43132, -149256, 300816, -317520, 129600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -21, 144, -364, 240] [1, -22, 165, -504, 540] [1, -43, 771, -7501, 43132, -149256, 300816, -317520, 129600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -20, 127, -288, 180] [1, -23, 184, -612, 720] [1, -43, 771, -7501, 43132, -149256, 300816, -317520, 129600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 144, -364, 240] [1, -22, 165, -504, 540] [1, -43, 771, -7501, 43132, -149256, 300816, -317520, 129600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 127, -288, 180] [1, -23, 184, -612, 720] [1, -43, 771, -7501, 43132, -149256, 300816, -317520, 129600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028035

/-!
# A028036: Expansion of 1/((1-3x)(1-4x)(1-6x)(1-11x)).

The programs for A028036, the canonical program `A028036.P949425641134687206` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028036 has offset 0).

The definition of A028036 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-24x+197x^2-666x^3+792x^4))` (program `A028036.P949425641134687206`, by `A028036.P949425641134687206.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028036.P949425641134687206

`ogf(1/(1-24x+197x^2-666x^3+792x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028036

/-- `ogf(1/(1-24x+197x^2-666x^3+792x^4))` -/
def P949425641134687206.Spec : Prop :=
  ∀ n, P949425641134687206.a n = A028036 n

theorem P949425641134687206.correct : P949425641134687206.Spec := by
  intro n
  simp only [A028036]

end A028036

/-! ## A028036.P11300287888822984865

`A017065(n)+6*a(n-1)` with `a(0)=1`
-/

namespace A028036.P11300287888822984865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017065 n + 6 * a (n - 1)

end

end A028036.P11300287888822984865

namespace A028036

/-- `A017065(n)+6*a(n-1)` -/
def P11300287888822984865.Spec : Prop :=
  ∀ n, P11300287888822984865.a n = A028036 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11300287888822984865.correct : P11300287888822984865.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028036] [A028036.P11300287888822984865.a, A028036.P949425641134687206.a] [A017065, A017065.P16261294259500469655.a]

end A028036

/-! ## A028036.P16826272358594833466

`2*A021394(n)-A021354(n)`
-/

namespace A028036.P16826272358594833466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021394 n - A021354 n

end

end A028036.P16826272358594833466

namespace A028036

/-- `2*A021394(n)-A021354(n)` -/
def P16826272358594833466.Spec : Prop :=
  ∀ n, P16826272358594833466.a n = A028036 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16826272358594833466.correct : P16826272358594833466.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028036, Nat.add_sub_cancel, A028036.P16826272358594833466.a, A028036.P949425641134687206.a, A021354, A021354.P14866241064526450960.a, A021394, A021394.P4011665387219565409.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 197, -666, 792] [1, -14, 67, -126, 72] [1, -38, 600, -5158, 26411, -82260, 151164, -147744, 57024] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 107, -221, 132] [1, -19, 132, -396, 432] [1, -38, 600, -5158, 26411, -82260, 151164, -147744, 57024] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 67, -126, 72] [1, -24, 197, -666, 792] [1, -38, 600, -5158, 26411, -82260, 151164, -147744, 57024] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028036

/-! ## A028036.P2429065691036388304

`2*A025941(n)-A025928(n)`
-/

namespace A028036.P2429065691036388304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025941 n - A025928 n

end

end A028036.P2429065691036388304

namespace A028036

/-- `2*A025941(n)-A025928(n)` -/
def P2429065691036388304.Spec : Prop :=
  ∀ n, P2429065691036388304.a n = A028036 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2429065691036388304.correct : P2429065691036388304.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028036, Nat.add_sub_cancel, A028036.P2429065691036388304.a, A028036.P949425641134687206.a, A025928, A025928.P12448923680843202092.a, A025941, A025941.P7086496740029948699.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 197, -666, 792] [1, -20, 125, -310, 264] [1, -44, 802, -7916, 46441, -166496, 357468, -421344, 209088] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 157, -432, 396] [1, -22, 161, -488, 528] [1, -44, 802, -7916, 46441, -166496, 357468, -421344, 209088] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 125, -310, 264] [1, -24, 197, -666, 792] [1, -44, 802, -7916, 46441, -166496, 357468, -421344, 209088] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028036

/-! ## A028036.P2493208407058270765

`2*A025969(n)-A025941(n)`
-/

namespace A028036.P2493208407058270765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025969 n - A025941 n

end

end A028036.P2493208407058270765

namespace A028036

/-- `2*A025969(n)-A025941(n)` -/
def P2493208407058270765.Spec : Prop :=
  ∀ n, P2493208407058270765.a n = A028036 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2493208407058270765.correct : P2493208407058270765.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028036, Nat.add_sub_cancel, A028036.P2493208407058270765.a, A028036.P949425641134687206.a, A025941, A025941.P7086496740029948699.a, A025969, A025969.P9085330704218293080.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 197, -666, 792] [1, -22, 157, -432, 396] [1, -46, 882, -9200, 57137, -216594, 490068, -605880, 313632] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 176, -532, 528] [1, -23, 177, -549, 594] [1, -46, 882, -9200, 57137, -216594, 490068, -605880, 313632] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 157, -432, 396] [1, -24, 197, -666, 792] [1, -46, 882, -9200, 57137, -216594, 490068, -605880, 313632] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028036

/-! ## A028036.P6870864129004378537

`(A028133(n)+A028032(n))/2`
-/

namespace A028036.P6870864129004378537
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028133 n + A028032 n : ℚ) / 2

end

end A028036.P6870864129004378537

namespace A028036

/-- `(A028133(n)+A028032(n))/2` -/
def P6870864129004378537.Spec : Prop :=
  ∀ n, P6870864129004378537.a n = (A028036 n : ℚ)

end A028036

/-! ## A028036.P1022960984553458881

`2*A028048(n)-A028140(n)`
-/

namespace A028036.P1022960984553458881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028048 n - A028140 n

end

end A028036.P1022960984553458881

namespace A028036

/-- `2*A028048(n)-A028140(n)` -/
def P1022960984553458881.Spec : Prop :=
  ∀ n, P1022960984553458881.a n = A028036 n

end A028036

/-!
# A028037: Expansion of 1/((1-3x)(1-4x)(1-6x)(1-12x)).

The programs for A028037, the canonical program `A028037.P10700964131762498958` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028037 has offset 0).

The definition of A028037 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-25x+210x^2-720x^3+864x^4))` (program `A028037.P10700964131762498958`, by `A028037.P10700964131762498958.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028037.P10700964131762498958

`ogf(1/(1-25x+210x^2-720x^3+864x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028037

/-- `ogf(1/(1-25x+210x^2-720x^3+864x^4))` -/
def P10700964131762498958.Spec : Prop :=
  ∀ n, P10700964131762498958.a n = A028037 n

theorem P10700964131762498958.correct : P10700964131762498958.Spec := by
  intro n
  simp only [A028037]

end A028037

/-! ## A028037.P4655326577807636979

`(12^(n+3)-12*6^(n+3)+27*4^(n+3)-16*3^(n+3))/432`
-/

namespace A028037.P4655326577807636979
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((12 ^ (n + 3) : ℤ) - (12 * 6 ^ (n + 3) : ℤ) + (27 * 4 ^ (n + 3) : ℤ) - (16 * 3 ^ (n + 3) : ℤ) : ℚ) / 432

end

end A028037.P4655326577807636979

namespace A028037

/-- `(12^(n+3)-12*6^(n+3)+27*4^(n+3)-16*3^(n+3))/432` -/
def P4655326577807636979.Spec : Prop :=
  ∀ n, P4655326577807636979.a n = (A028037 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4655326577807636979.correct : P4655326577807636979.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028037, Nat.add_sub_cancel, A028037.P4655326577807636979.a, A028037.P10700964131762498958.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A028037

/-! ## A028037.P15230669752807564445

`A025942(n)+A025942(n)-A025929(n)`
-/

namespace A028037.P15230669752807564445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025942 n + (A025942 n - A025929 n)

end

end A028037.P15230669752807564445

namespace A028037

/-- `A025942(n)+A025942(n)-A025929(n)` -/
def P15230669752807564445.Spec : Prop :=
  ∀ n, P15230669752807564445.a n = A028037 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15230669752807564445.correct : P15230669752807564445.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028037, Nat.add_sub_cancel, A028037.P15230669752807564445.a, A028037.P10700964131762498958.a, A025929, A025929.P1450500254308624067.a, A025942, A025942.P2671199277006489010.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 210, -720, 864] [1, -21, 134, -336, 288] [1, -46, 869, -8816, 52812, -192384, 418176, -497664, 248832] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 168, -468, 432] [1, -23, 172, -528, 576] [1, -46, 869, -8816, 52812, -192384, 418176, -497664, 248832] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 134, -336, 288] [1, -25, 210, -720, 864] [1, -46, 869, -8816, 52812, -192384, 418176, -497664, 248832] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028037

/-! ## A028037.P12189764138047667522

`A025970(n)+A025970(n)-A025942(n)`
-/

namespace A028037.P12189764138047667522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025970 n + (A025970 n - A025942 n)

end

end A028037.P12189764138047667522

namespace A028037

/-- `A025970(n)+A025970(n)-A025942(n)` -/
def P12189764138047667522.Spec : Prop :=
  ∀ n, P12189764138047667522.a n = A028037 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12189764138047667522.correct : P12189764138047667522.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028037, Nat.add_sub_cancel, A028037.P12189764138047667522.a, A028037.P10700964131762498958.a, A025942, A025942.P2671199277006489010.a, A025970, A025970.P16565674075204638229.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 210, -720, 864] [1, -23, 168, -468, 432] [1, -48, 953, -10218, 64836, -249912, 572832, -715392, 373248] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 188, -576, 576] [1, -24, 189, -594, 648] [1, -48, 953, -10218, 64836, -249912, 572832, -715392, 373248] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 168, -468, 432] [1, -25, 210, -720, 864] [1, -48, 953, -10218, 64836, -249912, 572832, -715392, 373248] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028037

/-! ## A028037.P4895261585617387818

`2*A025942(n)-A025929(n)`
-/

namespace A028037.P4895261585617387818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025942 n - A025929 n

end

end A028037.P4895261585617387818

namespace A028037

/-- `2*A025942(n)-A025929(n)` -/
def P4895261585617387818.Spec : Prop :=
  ∀ n, P4895261585617387818.a n = A028037 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4895261585617387818.correct : P4895261585617387818.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028037, Nat.add_sub_cancel, A028037.P4895261585617387818.a, A028037.P10700964131762498958.a, A025929, A025929.P1450500254308624067.a, A025942, A025942.P2671199277006489010.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 210, -720, 864] [1, -21, 134, -336, 288] [1, -46, 869, -8816, 52812, -192384, 418176, -497664, 248832] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 168, -468, 432] [1, -23, 172, -528, 576] [1, -46, 869, -8816, 52812, -192384, 418176, -497664, 248832] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 134, -336, 288] [1, -25, 210, -720, 864] [1, -46, 869, -8816, 52812, -192384, 418176, -497664, 248832] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028037

/-! ## A028037.P8683872574533507710

`2*A025970(n)-A025942(n)`
-/

namespace A028037.P8683872574533507710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025970 n - A025942 n

end

end A028037.P8683872574533507710

namespace A028037

/-- `2*A025970(n)-A025942(n)` -/
def P8683872574533507710.Spec : Prop :=
  ∀ n, P8683872574533507710.a n = A028037 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8683872574533507710.correct : P8683872574533507710.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028037, Nat.add_sub_cancel, A028037.P8683872574533507710.a, A028037.P10700964131762498958.a, A025942, A025942.P2671199277006489010.a, A025970, A025970.P16565674075204638229.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 210, -720, 864] [1, -23, 168, -468, 432] [1, -48, 953, -10218, 64836, -249912, 572832, -715392, 373248] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 188, -576, 576] [1, -24, 189, -594, 648] [1, -48, 953, -10218, 64836, -249912, 572832, -715392, 373248] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 168, -468, 432] [1, -25, 210, -720, 864] [1, -48, 953, -10218, 64836, -249912, 572832, -715392, 373248] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028037

/-!
# A028038: Expansion of 1/((1-3x)(1-4x)(1-7x)(1-8x)).

The programs for A028038, the canonical program `A028038.P13000999380578106198` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028038 has offset 0).

The definition of A028038 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+173x^2-572x^3+672x^4))` (program `A028038.P13000999380578106198`, by `A028038.P13000999380578106198.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028038.P13000999380578106198

`ogf(1/(1-22x+173x^2-572x^3+672x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028038

/-- `ogf(1/(1-22x+173x^2-572x^3+672x^4))` -/
def P13000999380578106198.Spec : Prop :=
  ∀ n, P13000999380578106198.a n = A028038 n

theorem P13000999380578106198.correct : P13000999380578106198.Spec := by
  intro n
  simp only [A028038]

end A028038

/-! ## A028038.P13657263197382989896

`(3*8^(n+3)-5*7^(n+3)+5*4^(n+3)-3^(n+4))/60`
-/

namespace A028038.P13657263197382989896
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * 8 ^ (n + 3) : ℤ) - (5 * 7 ^ (n + 3) : ℤ) + (5 * 4 ^ (n + 3) : ℤ) - (3 ^ (n + 4) : ℤ) : ℚ) / 60

end

end A028038.P13657263197382989896

namespace A028038

/-- `(3*8^(n+3)-5*7^(n+3)+5*4^(n+3)-3^(n+4))/60` -/
def P13657263197382989896.Spec : Prop :=
  ∀ n, P13657263197382989896.a n = (A028038 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13657263197382989896.correct : P13657263197382989896.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028038, Nat.add_sub_cancel, A028038.P13657263197382989896.a, A028038.P13000999380578106198.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A028038

/-! ## A028038.P2043332630580451610

`A016849(n)+7*a(n-1)` with `a(0)=1`
-/

namespace A028038.P2043332630580451610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016849 n + 7 * a (n - 1)

end

end A028038.P2043332630580451610

namespace A028038

/-- `A016849(n)+7*a(n-1)` -/
def P2043332630580451610.Spec : Prop :=
  ∀ n, P2043332630580451610.a n = A028038 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2043332630580451610.correct : P2043332630580451610.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028038] [A028038.P2043332630580451610.a, A028038.P13000999380578106198.a] [A016849, A016849.P812462295059179210.a]

end A028038

/-! ## A028038.P6484746096855016890

`Δ[A021374(n)-A021364(n)]`
-/

namespace A028038.P6484746096855016890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021374 n - A021364 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028038.P6484746096855016890

namespace A028038

/-- `Δ[A021374(n)-A021364(n)]` -/
def P6484746096855016890.Spec : Prop :=
  ∀ n, P6484746096855016890.a n = A028038 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6484746096855016890.correct : P6484746096855016890.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028038, Nat.add_sub_cancel, A028038.P6484746096855016890.f1, A028038.P6484746096855016890.a, A028038.P13000999380578106198.a, A021364, A021364.P13091299508581558463.a, A021374, A021374.P3500286924474961342.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 173, -572, 672] [1, -15, 75, -145, 84] [1, -37, 578, -4962, 25501, -79913, 147872, -145488, 56448] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -16, 83, -164, 96] [1, -21, 159, -511, 588] [1, -37, 578, -4962, 25501, -79913, 147872, -145488, 56448] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -15, 75, -145, 84] [1, -22, 173, -572, 672] [1, -37, 578, -4962, 25501, -79913, 147872, -145488, 56448] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 83, -164, 96] [1, -21, 159, -511, 588] [1, -37, 578, -4962, 25501, -79913, 147872, -145488, 56448] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 75, -145, 84] [1, -22, 173, -572, 672] [1, -37, 578, -4962, 25501, -79913, 147872, -145488, 56448] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028038

/-! ## A028038.P13849622640078596868

`2*A021544(n)-A021374(n)`
-/

namespace A028038.P13849622640078596868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021544 n - A021374 n

end

end A028038.P13849622640078596868

namespace A028038

/-- `2*A021544(n)-A021374(n)` -/
def P13849622640078596868.Spec : Prop :=
  ∀ n, P13849622640078596868.a n = A028038 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13849622640078596868.correct : P13849622640078596868.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028038, Nat.add_sub_cancel, A028038.P13849622640078596868.a, A028038.P13000999380578106198.a, A021374, A021374.P3500286924474961342.a, A021544, A021544.P1947391946574971869.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 173, -572, 672] [1, -16, 83, -164, 96] [1, -38, 608, -5330, 27887, -88712, 166192, -165120, 64512] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 119, -269, 168] [1, -19, 128, -368, 384] [1, -38, 608, -5330, 27887, -88712, 166192, -165120, 64512] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 83, -164, 96] [1, -22, 173, -572, 672] [1, -38, 608, -5330, 27887, -88712, 166192, -165120, 64512] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028038

/-! ## A028038.P5742907955679434433

`2*A028033(n)-A028032(n)`
-/

namespace A028038.P5742907955679434433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028033 n - A028032 n

end

end A028038.P5742907955679434433

namespace A028038

/-- `2*A028033(n)-A028032(n)` -/
def P5742907955679434433.Spec : Prop :=
  ∀ n, P5742907955679434433.a n = A028038 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5742907955679434433.correct : P5742907955679434433.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028038, Nat.add_sub_cancel, A028038.P5742907955679434433.a, A028038.P13000999380578106198.a, A028032, A028032.P3713963102112847.a, A028033, A028033.P6471244570474442373.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 173, -572, 672] [1, -20, 145, -450, 504] [1, -42, 758, -7672, 47601, -185318, 442032, -590688, 338688] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 158, -504, 576] [1, -21, 159, -511, 588] [1, -42, 758, -7672, 47601, -185318, 442032, -590688, 338688] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 145, -450, 504] [1, -22, 173, -572, 672] [1, -42, 758, -7672, 47601, -185318, 442032, -590688, 338688] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028038

/-! ## A028038.P7933045532318587409

`Δ[A021854(n)-A021544(n)]`
-/

namespace A028038.P7933045532318587409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021854 n - A021544 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028038.P7933045532318587409

namespace A028038

/-- `Δ[A021854(n)-A021544(n)]` -/
def P7933045532318587409.Spec : Prop :=
  ∀ n, P7933045532318587409.a n = A028038 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7933045532318587409.correct : P7933045532318587409.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028038, Nat.add_sub_cancel, A028038.P7933045532318587409.f1, A028038.P7933045532318587409.a, A028038.P13000999380578106198.a, A021544, A021544.P1947391946574971869.a, A021854, A021854.P7124006697052963040.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 173, -572, 672] [1, -19, 119, -269, 168] [1, -41, 710, -6746, 38213, -131069, 262900, -276864, 112896] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -20, 135, -340, 224] [1, -21, 155, -471, 504] [1, -41, 710, -6746, 38213, -131069, 262900, -276864, 112896] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -19, 119, -269, 168] [1, -22, 173, -572, 672] [1, -41, 710, -6746, 38213, -131069, 262900, -276864, 112896] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 135, -340, 224] [1, -21, 155, -471, 504] [1, -41, 710, -6746, 38213, -131069, 262900, -276864, 112896] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 119, -269, 168] [1, -22, 173, -572, 672] [1, -41, 710, -6746, 38213, -131069, 262900, -276864, 112896] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028038

/-!
# A028039: Expansion of 1/((1-3x)(1-4x)(1-7x)(1-9x)).

The programs for A028039, the canonical program `A028039.P11649914112226270183` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028039 has offset 0).

The definition of A028039 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+187x^2-633x^3+756x^4))` (program `A028039.P11649914112226270183`, by `A028039.P11649914112226270183.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028039.P11649914112226270183

`ogf(1/(1-23x+187x^2-633x^3+756x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028039

/-- `ogf(1/(1-23x+187x^2-633x^3+756x^4))` -/
def P11649914112226270183.Spec : Prop :=
  ∀ n, P11649914112226270183.a n = A028039 n

theorem P11649914112226270183.correct : P11649914112226270183.Spec := by
  intro n
  simp only [A028039]

end A028039

/-! ## A028039.P14687410652055840267

`A019613(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A028039.P14687410652055840267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019613 n + 3 * a (n - 1)

end

end A028039.P14687410652055840267

namespace A028039

/-- `A019613(n)+3*a(n-1)` -/
def P14687410652055840267.Spec : Prop :=
  ∀ n, P14687410652055840267.a n = A028039 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14687410652055840267.correct : P14687410652055840267.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028039] [A028039.P14687410652055840267.a, A028039.P11649914112226270183.a] [A019613, A019613.P7805268830255396809.a]

end A028039

/-! ## A028039.P8438472682461170408

`2*A021594(n)-A021379(n)`
-/

namespace A028039.P8438472682461170408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021594 n - A021379 n

end

end A028039.P8438472682461170408

namespace A028039

/-- `2*A021594(n)-A021379(n)` -/
def P8438472682461170408.Spec : Prop :=
  ∀ n, P8438472682461170408.a n = A028039 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8438472682461170408.correct : P8438472682461170408.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028039, Nat.add_sub_cancel, A028039.P8438472682461170408.a, A028039.P11649914112226270183.a, A021379, A021379.P12839643759343790784.a, A021594, A021594.P12796524301981661009.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 187, -633, 756] [1, -17, 91, -183, 108] [1, -40, 669, -6088, 32851, -107160, 204831, -206712, 81648] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 130, -300, 189] [1, -20, 139, -408, 432] [1, -40, 669, -6088, 32851, -107160, 204831, -206712, 81648] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 91, -183, 108] [1, -23, 187, -633, 756] [1, -40, 669, -6088, 32851, -107160, 204831, -206712, 81648] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028039

/-! ## A028039.P10327074616939028992

`2*A021824(n)-A021494(n)`
-/

namespace A028039.P10327074616939028992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021824 n - A021494 n

end

end A028039.P10327074616939028992

namespace A028039

/-- `2*A021824(n)-A021494(n)` -/
def P10327074616939028992.Spec : Prop :=
  ∀ n, P10327074616939028992.a n = A028039 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10327074616939028992.correct : P10327074616939028992.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028039, Nat.add_sub_cancel, A028039.P10327074616939028992.a, A028039.P11649914112226270183.a, A021494, A021494.P11943266353281723206.a, A021824, A021824.P16481986653914597002.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 187, -633, 756] [1, -17, 97, -207, 126] [1, -40, 675, -6250, 34543, -115860, 227925, -236250, 95256] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 133, -330, 216] [1, -20, 142, -420, 441] [1, -40, 675, -6250, 34543, -115860, 227925, -236250, 95256] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 97, -207, 126] [1, -23, 187, -633, 756] [1, -40, 675, -6250, 34543, -115860, 227925, -236250, 95256] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028039

/-! ## A028039.P3508643305214220809

`2*A028028(n)-A028026(n)`
-/

namespace A028039.P3508643305214220809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028028 n - A028026 n

end

end A028039.P3508643305214220809

namespace A028039

/-- `2*A028028(n)-A028026(n)` -/
def P3508643305214220809.Spec : Prop :=
  ∀ n, P3508643305214220809.a n = A028039 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3508643305214220809.correct : P3508643305214220809.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028039, Nat.add_sub_cancel, A028039.P3508643305214220809.a, A028039.P11649914112226270183.a, A028026, A028026.P1923192084868938032.a, A028028, A028028.P11765546910853905069.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 187, -633, 756] [1, -19, 131, -389, 420] [1, -42, 755, -7588, 46647, -179690, 423813, -559944, 317520] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 155, -483, 540] [1, -21, 159, -511, 588] [1, -42, 755, -7588, 46647, -179690, 423813, -559944, 317520] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 131, -389, 420] [1, -23, 187, -633, 756] [1, -42, 755, -7588, 46647, -179690, 423813, -559944, 317520] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028039

/-! ## A028039.P12387512025124477494

`A021544(n)+A021634(n)-A021379(n)`
-/

namespace A028039.P12387512025124477494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021544 n + (A021634 n - A021379 n)

end

end A028039.P12387512025124477494

namespace A028039

/-- `A021544(n)+A021634(n)-A021379(n)` -/
def P12387512025124477494.Spec : Prop :=
  ∀ n, P12387512025124477494.a n = A028039 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12387512025124477494.correct : P12387512025124477494.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028039, Nat.add_sub_cancel, A028039.P12387512025124477494.a, A028039.P11649914112226270183.a, A021379, A021379.P12839643759343790784.a, A021544, A021544.P1947391946574971869.a, A021634, A021634.P16953132023550520285.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 12 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -23, 187, -633, 756] [1, -36, 533, -4204, 19155, -51164, 77367, -59796, 18144] [1, -59, 1548, -23828, 239062, -1642482, 7900204, -26710244, 62729073, -99252459, 99733248, -56690928, 13716864] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -21, 143, -339, 216] [1, -38, 607, -5308, 27695, -87862, 164193, -162792, 63504] [1, -59, 1548, -23828, 239062, -1642482, 7900204, -26710244, 62729073, -99252459, 99733248, -56690928, 13716864] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -19, 119, -269, 168] [1, -40, 669, -6088, 32851, -107160, 204831, -206712, 81648] [1, -59, 1548, -23828, 239062, -1642482, 7900204, -26710244, 62729073, -99252459, 99733248, -56690928, 13716864] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -17, 91, -183, 108] [1, -42, 743, -7192, 41391, -143858, 291657, -309708, 127008] [1, -59, 1548, -23828, 239062, -1642482, 7900204, -26710244, 62729073, -99252459, 99733248, -56690928, 13716864] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028039

/-! ## A028039.P14264068034891020209

`Δ[A021864(n)-A021594(n)]`
-/

namespace A028039.P14264068034891020209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021864 n - A021594 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028039.P14264068034891020209

namespace A028039

/-- `Δ[A021864(n)-A021594(n)]` -/
def P14264068034891020209.Spec : Prop :=
  ∀ n, P14264068034891020209.a n = A028039 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14264068034891020209.correct : P14264068034891020209.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028039, Nat.add_sub_cancel, A028039.P14264068034891020209.f1, A028039.P14264068034891020209.a, A028039.P11649914112226270183.a, A021594, A021594.P12796524301981661009.a, A021864, A021864.P2308451394105468355.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 187, -633, 756] [1, -20, 130, -300, 189] [1, -43, 777, -7663, 44815, -157857, 323523, -346437, 142884] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -21, 147, -379, 252] [1, -22, 168, -522, 567] [1, -43, 777, -7663, 44815, -157857, 323523, -346437, 142884] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -20, 130, -300, 189] [1, -23, 187, -633, 756] [1, -43, 777, -7663, 44815, -157857, 323523, -346437, 142884] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 147, -379, 252] [1, -22, 168, -522, 567] [1, -43, 777, -7663, 44815, -157857, 323523, -346437, 142884] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 130, -300, 189] [1, -23, 187, -633, 756] [1, -43, 777, -7663, 44815, -157857, 323523, -346437, 142884] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028039

/-! ## A028039.P10930868563889655949

`2*A028041(n)-A028048(n)`
-/

namespace A028039.P10930868563889655949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028041 n - A028048 n

end

end A028039.P10930868563889655949

namespace A028039

/-- `2*A028041(n)-A028048(n)` -/
def P10930868563889655949.Spec : Prop :=
  ∀ n, P10930868563889655949.a n = A028039 n

end A028039

/-!
# A028040: Expansion of g.f. 1/((1-3*x)*(1-4*x)*(1-7*x)*(1-10*x)).

The programs for A028040, the canonical program `A028040.P15922013713485264157` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028040 has offset 0).

The definition of A028040 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-24x+201x^2-694x^3+840x^4))` (program `A028040.P15922013713485264157`, by `A028040.P15922013713485264157.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028040.P15922013713485264157

`ogf(1/(1-24x+201x^2-694x^3+840x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028040

/-- `ogf(1/(1-24x+201x^2-694x^3+840x^4))` -/
def P15922013713485264157.Spec : Prop :=
  ∀ n, P15922013713485264157.a n = A028040 n

theorem P15922013713485264157.correct : P15922013713485264157.Spec := by
  intro n
  simp only [A028040]

end A028040

/-! ## A028040.P7225720076472788256

`(2*10^(n+3)-7^(n+4)+14*4^(n+3)-3^(n+5))/252`
-/

namespace A028040.P7225720076472788256
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * 10 ^ (n + 3) : ℤ) - (7 ^ (n + 4) : ℤ) + (14 * 4 ^ (n + 3) : ℤ) - (3 ^ (n + 5) : ℤ) : ℚ) / 252

end

end A028040.P7225720076472788256

namespace A028040

/-- `(2*10^(n+3)-7^(n+4)+14*4^(n+3)-3^(n+5))/252` -/
def P7225720076472788256.Spec : Prop :=
  ∀ n, P7225720076472788256.a n = (A028040 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7225720076472788256.correct : P7225720076472788256.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028040, Nat.add_sub_cancel, A028040.P7225720076472788256.a, A028040.P15922013713485264157.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A028040

/-! ## A028040.P17164634964483329201

`A019618(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A028040.P17164634964483329201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019618 n + 3 * a (n - 1)

end

end A028040.P17164634964483329201

namespace A028040

/-- `A019618(n)+3*a(n-1)` -/
def P17164634964483329201.Spec : Prop :=
  ∀ n, P17164634964483329201.a n = A028040 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17164634964483329201.correct : P17164634964483329201.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028040] [A028040.P17164634964483329201.a, A028040.P15922013713485264157.a] [A019618, A019618.P17771959360364056164.a]

end A028040

/-! ## A028040.P4326054951366703539

`A021384(n)+A021604(n)-A021364(n)`
-/

namespace A028040.P4326054951366703539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021384 n + (A021604 n - A021364 n)

end

end A028040.P4326054951366703539

namespace A028040

/-- `A021384(n)+A021604(n)-A021364(n)` -/
def P4326054951366703539.Spec : Prop :=
  ∀ n, P4326054951366703539.a n = A028040 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4326054951366703539.correct : P4326054951366703539.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028040, Nat.add_sub_cancel, A028040.P4326054951366703539.a, A028040.P15922013713485264157.a, A021364, A021364.P13091299508581558463.a, A021384, A021384.P5643060835469474527.a, A021604, A021604.P1159854803239867497.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 201, -694, 840] [1, -15, 75, -145, 84] [1, -39, 636, -5654, 29889, -95811, 180514, -180096, 70560] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 141, -331, 210] [1, -18, 117, -328, 336] [1, -39, 636, -5654, 29889, -95811, 180514, -180096, 70560] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 99, -202, 120] [1, -21, 159, -511, 588] [1, -39, 636, -5654, 29889, -95811, 180514, -180096, 70560] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 75, -145, 84] [1, -24, 201, -694, 840] [1, -39, 636, -5654, 29889, -95811, 180514, -180096, 70560] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028040

/-! ## A028040.P3329997752249992678

`A025973(n)+A025973(n)-A025945(n)`
-/

namespace A028040.P3329997752249992678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025973 n + (A025973 n - A025945 n)

end

end A028040.P3329997752249992678

namespace A028040

/-- `A025973(n)+A025973(n)-A025945(n)` -/
def P3329997752249992678.Spec : Prop :=
  ∀ n, P3329997752249992678.a n = A028040 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3329997752249992678.correct : P3329997752249992678.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028040, Nat.add_sub_cancel, A028040.P3329997752249992678.a, A028040.P15922013713485264157.a, A025945, A025945.P11866499576573147729.a, A025973, A025973.P12335810758366524698.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 201, -694, 840] [1, -22, 161, -452, 420] [1, -46, 890, -9432, 59737, -231146, 533348, -671160, 352800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 180, -556, 560] [1, -23, 181, -573, 630] [1, -46, 890, -9432, 59737, -231146, 533348, -671160, 352800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 161, -452, 420] [1, -24, 201, -694, 840] [1, -46, 890, -9432, 59737, -231146, 533348, -671160, 352800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028040

/-! ## A028040.P8249460666237550071

`Δ[A021874(n)-A021604(n)]`
-/

namespace A028040.P8249460666237550071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021874 n - A021604 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028040.P8249460666237550071

namespace A028040

/-- `Δ[A021874(n)-A021604(n)]` -/
def P8249460666237550071.Spec : Prop :=
  ∀ n, P8249460666237550071.a n = A028040 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8249460666237550071.correct : P8249460666237550071.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028040, Nat.add_sub_cancel, A028040.P8249460666237550071.f1, A028040.P8249460666237550071.a, A028040.P15922013713485264157.a, A021604, A021604.P1159854803239867497.a, A021874, A021874.P14280050010223630525.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 201, -694, 840] [1, -21, 141, -331, 210] [1, -45, 846, -8630, 51909, -187065, 390364, -423780, 176400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -22, 159, -418, 280] [1, -23, 181, -573, 630] [1, -45, 846, -8630, 51909, -187065, 390364, -423780, 176400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -21, 141, -331, 210] [1, -24, 201, -694, 840] [1, -45, 846, -8630, 51909, -187065, 390364, -423780, 176400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 159, -418, 280] [1, -23, 181, -573, 630] [1, -45, 846, -8630, 51909, -187065, 390364, -423780, 176400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 141, -331, 210] [1, -24, 201, -694, 840] [1, -45, 846, -8630, 51909, -187065, 390364, -423780, 176400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028040

/-! ## A028040.P13982901007407139795

`2*A021604(n)-A021384(n)`
-/

namespace A028040.P13982901007407139795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021604 n - A021384 n

end

end A028040.P13982901007407139795

namespace A028040

/-- `2*A021604(n)-A021384(n)` -/
def P13982901007407139795.Spec : Prop :=
  ∀ n, P13982901007407139795.a n = A028040 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13982901007407139795.correct : P13982901007407139795.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028040, Nat.add_sub_cancel, A028040.P13982901007407139795.a, A028040.P15922013713485264157.a, A021384, A021384.P5643060835469474527.a, A021604, A021604.P1159854803239867497.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 201, -694, 840] [1, -18, 99, -202, 120] [1, -42, 732, -6890, 38199, -127308, 247468, -252960, 100800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 141, -331, 210] [1, -21, 150, -448, 480] [1, -42, 732, -6890, 38199, -127308, 247468, -252960, 100800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 99, -202, 120] [1, -24, 201, -694, 840] [1, -42, 732, -6890, 38199, -127308, 247468, -252960, 100800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028040

/-! ## A028040.P1229831793717404834

`2*A025973(n)-A025945(n)`
-/

namespace A028040.P1229831793717404834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025973 n - A025945 n

end

end A028040.P1229831793717404834

namespace A028040

/-- `2*A025973(n)-A025945(n)` -/
def P1229831793717404834.Spec : Prop :=
  ∀ n, P1229831793717404834.a n = A028040 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1229831793717404834.correct : P1229831793717404834.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028040, Nat.add_sub_cancel, A028040.P1229831793717404834.a, A028040.P15922013713485264157.a, A025945, A025945.P11866499576573147729.a, A025973, A025973.P12335810758366524698.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 201, -694, 840] [1, -22, 161, -452, 420] [1, -46, 890, -9432, 59737, -231146, 533348, -671160, 352800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 180, -556, 560] [1, -23, 181, -573, 630] [1, -46, 890, -9432, 59737, -231146, 533348, -671160, 352800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 161, -452, 420] [1, -24, 201, -694, 840] [1, -46, 890, -9432, 59737, -231146, 533348, -671160, 352800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028040

/-!
# A028041: Expansion of 1/((1-3x)(1-4x)(1-7x)(1-11x)).

The programs for A028041, the canonical program `A028041.P9924817263273570542` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028041 has offset 0).

The definition of A028041 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-25x+215x^2-755x^3+924x^4))` (program `A028041.P9924817263273570542`, by `A028041.P9924817263273570542.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028041.P9924817263273570542

`ogf(1/(1-25x+215x^2-755x^3+924x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028041

/-- `ogf(1/(1-25x+215x^2-755x^3+924x^4))` -/
def P9924817263273570542.Spec : Prop :=
  ∀ n, P9924817263273570542.a n = A028041 n

theorem P9924817263273570542.correct : P9924817263273570542.Spec := by
  intro n
  simp only [A028041]

end A028041

/-! ## A028041.P15319614732530033567

`A019623(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A028041.P15319614732530033567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019623 n + 3 * a (n - 1)

end

end A028041.P15319614732530033567

namespace A028041

/-- `A019623(n)+3*a(n-1)` -/
def P15319614732530033567.Spec : Prop :=
  ∀ n, P15319614732530033567.a n = A028041 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15319614732530033567.correct : P15319614732530033567.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028041] [A028041.P15319614732530033567.a, A028041.P9924817263273570542.a] [A019623, A019623.P5270057527989260971.a]

end A028041

/-! ## A028041.P2661798651409086239

`A017065(n)+7*a(n-1)` with `a(0)=1`
-/

namespace A028041.P2661798651409086239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017065 n + 7 * a (n - 1)

end

end A028041.P2661798651409086239

namespace A028041

/-- `A017065(n)+7*a(n-1)` -/
def P2661798651409086239.Spec : Prop :=
  ∀ n, P2661798651409086239.a n = A028041 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2661798651409086239.correct : P2661798651409086239.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028041] [A028041.P2661798651409086239.a, A028041.P9924817263273570542.a] [A017065, A017065.P16261294259500469655.a]

end A028041

/-! ## A028041.P13002746362273285185

`2*A021614(n)-A021394(n)`
-/

namespace A028041.P13002746362273285185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021614 n - A021394 n

end

end A028041.P13002746362273285185

namespace A028041

/-- `2*A021614(n)-A021394(n)` -/
def P13002746362273285185.Spec : Prop :=
  ∀ n, P13002746362273285185.a n = A028041 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13002746362273285185.correct : P13002746362273285185.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028041, Nat.add_sub_cancel, A028041.P13002746362273285185.a, A028041.P9924817263273570542.a, A021394, A021394.P4011665387219565409.a, A021614, A021614.P2490740901977754450.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 215, -755, 924] [1, -19, 107, -221, 132] [1, -44, 797, -7736, 43931, -149156, 294103, -303864, 121968] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 152, -362, 231] [1, -22, 161, -488, 528] [1, -44, 797, -7736, 43931, -149156, 294103, -303864, 121968] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 107, -221, 132] [1, -25, 215, -755, 924] [1, -44, 797, -7736, 43931, -149156, 294103, -303864, 121968] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028041

/-! ## A028041.P13916097165844125261

`2*A025974(n)-A025946(n)`
-/

namespace A028041.P13916097165844125261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025974 n - A025946 n

end

end A028041.P13916097165844125261

namespace A028041

/-- `2*A025974(n)-A025946(n)` -/
def P13916097165844125261.Spec : Prop :=
  ∀ n, P13916097165844125261.a n = A028041 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13916097165844125261.correct : P13916097165844125261.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028041, Nat.add_sub_cancel, A028041.P13916097165844125261.a, A028041.P9924817263273570542.a, A025946, A025946.P9825712097474966841.a, A025974, A025974.P15065351837245738236.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 215, -755, 924] [1, -23, 173, -493, 462] [1, -48, 963, -10518, 68271, -269412, 631397, -804342, 426888] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 193, -606, 616] [1, -24, 194, -624, 693] [1, -48, 963, -10518, 68271, -269412, 631397, -804342, 426888] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 173, -493, 462] [1, -25, 215, -755, 924] [1, -48, 963, -10518, 68271, -269412, 631397, -804342, 426888] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028041

/-! ## A028041.P94169101782504700

`A021474(n)+A021784(n)-A021424(n)`
-/

namespace A028041.P94169101782504700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021474 n + (A021784 n - A021424 n)

end

end A028041.P94169101782504700

namespace A028041

/-- `A021474(n)+A021784(n)-A021424(n)` -/
def P94169101782504700.Spec : Prop :=
  ∀ n, P94169101782504700.a n = A028041 n

/-- Found by the tactic `common_recurrence`. -/
theorem P94169101782504700.correct : P94169101782504700.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028041, Nat.add_sub_cancel, A028041.P94169101782504700.a, A028041.P9924817263273570542.a, A021424, A021424.P102650957123181650.a, A021474, A021474.P1153325411045422694.a, A021784, A021784.P2890425032740243851.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 215, -755, 924] [1, -16, 86, -176, 105] [1, -41, 701, -6521, 35999, -120179, 234919, -241899, 97020] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 139, -339, 220] [1, -20, 142, -420, 441] [1, -41, 701, -6521, 35999, -120179, 234919, -241899, 97020] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 122, -268, 165] [1, -21, 159, -511, 588] [1, -41, 701, -6521, 35999, -120179, 234919, -241899, 97020] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 86, -176, 105] [1, -25, 215, -755, 924] [1, -41, 701, -6521, 35999, -120179, 234919, -241899, 97020] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028041

/-! ## A028041.P12476960731225269291

`A021594(n)+A021694(n)-A021394(n)`
-/

namespace A028041.P12476960731225269291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021594 n + (A021694 n - A021394 n)

end

end A028041.P12476960731225269291

namespace A028041

/-- `A021594(n)+A021694(n)-A021394(n)` -/
def P12476960731225269291.Spec : Prop :=
  ∀ n, P12476960731225269291.a n = A028041 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12476960731225269291.correct : P12476960731225269291.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028041, Nat.add_sub_cancel, A028041.P12476960731225269291.a, A028041.P9924817263273570542.a, A021394, A021394.P4011665387219565409.a, A021594, A021594.P12796524301981661009.a, A021694, A021694.P3302483967888759343.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 12 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -25, 215, -755, 924] [1, -39, 617, -5131, 24351, -67061, 103683, -81369, 24948] [1, -64, 1807, -29696, 315650, -2280872, 11459686, -40217608, 97482397, -158363064, 162600507, -94020696, 23051952] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -24, 182, -456, 297] [1, -40, 665, -6000, 32083, -103760, 196835, -197400, 77616] [1, -64, 1807, -29696, 315650, -2280872, 11459686, -40217608, 97482397, -158363064, 162600507, -94020696, 23051952] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -20, 130, -300, 189] [1, -44, 797, -7736, 43931, -149156, 294103, -303864, 121968] [1, -64, 1807, -29696, 315650, -2280872, 11459686, -40217608, 97482397, -158363064, 162600507, -94020696, 23051952] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -19, 107, -221, 132] [1, -45, 845, -8605, 51663, -185855, 387255, -419895, 174636] [1, -64, 1807, -29696, 315650, -2280872, 11459686, -40217608, 97482397, -158363064, 162600507, -94020696, 23051952] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028041

/-! ## A028041.P16698652451815451333

`(A028048(n)+A028039(n))/2`
-/

namespace A028041.P16698652451815451333
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028048 n + A028039 n : ℚ) / 2

end

end A028041.P16698652451815451333

namespace A028041

/-- `(A028048(n)+A028039(n))/2` -/
def P16698652451815451333.Spec : Prop :=
  ∀ n, P16698652451815451333.a n = (A028041 n : ℚ)

end A028041

/-!
# A028042: Expansion of 1/((1-3x)(1-4x)(1-7x)(1-12x)).

The programs for A028042, the canonical program `A028042.P11002843079323115666` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028042 has offset 0).

The definition of A028042 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028042.P12878343662682153614

`(12^(n+3)-6*7^(n+3)+15*4^(n+3)-10*3^(n+3))/360`
-/

namespace A028042.P12878343662682153614
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((12 ^ (n + 3) : ℤ) - (6 * 7 ^ (n + 3) : ℤ) + (15 * 4 ^ (n + 3) : ℤ) - (10 * 3 ^ (n + 3) : ℤ) : ℚ) / 360

end

end A028042.P12878343662682153614

namespace A028042

/-- `(12^(n+3)-6*7^(n+3)+15*4^(n+3)-10*3^(n+3))/360` -/
def P12878343662682153614.Spec : Prop :=
  ∀ n, P12878343662682153614.a n = (A028042 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12878343662682153614.correct : P12878343662682153614.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028042] [A028042.P12878343662682153614.a, A028042.P11002843079323115666.f1, A028042.P11002843079323115666.a] [A021629, A021629.P9160962952772011255.a, A021894, A021894.P13642981273066872909.a]

end A028042

/-! ## A028042.P7279198666780545465

`A021629(n)+A021629(n)-A021404(n)`
-/

namespace A028042.P7279198666780545465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021629 n + (A021629 n - A021404 n)

end

end A028042.P7279198666780545465

namespace A028042

/-- `A021629(n)+A021629(n)-A021404(n)` -/
def P7279198666780545465.Spec : Prop :=
  ∀ n, P7279198666780545465.a n = A028042 n

end A028042

/-! ## A028042.P1893143644192325349

`A021484(n)+A022456(n)-A021404(n)`
-/

namespace A028042.P1893143644192325349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021484 n + (A022456 n - A021404 n)

end

end A028042.P1893143644192325349

namespace A028042

/-- `A021484(n)+A022456(n)-A021404(n)` -/
def P1893143644192325349.Spec : Prop :=
  ∀ n, P1893143644192325349.a n = A028042 n

end A028042

/-! ## A028042.P3769098631034940954

`A021794(n)+A022456(n)-A021484(n)`
-/

namespace A028042.P3769098631034940954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021794 n + (A022456 n - A021484 n)

end

end A028042.P3769098631034940954

namespace A028042

/-- `A021794(n)+A022456(n)-A021484(n)` -/
def P3769098631034940954.Spec : Prop :=
  ∀ n, P3769098631034940954.a n = A028042 n

end A028042

/-! ## A028042.P15486034649089977769

`A025975(n)+A025975(n)-A025947(n)`
-/

namespace A028042.P15486034649089977769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025975 n + (A025975 n - A025947 n)

end

end A028042.P15486034649089977769

namespace A028042

/-- `A025975(n)+A025975(n)-A025947(n)` -/
def P15486034649089977769.Spec : Prop :=
  ∀ n, P15486034649089977769.a n = A028042 n

end A028042

/-! ## A028042.P11002843079323115666

`Δ[A021894(n)-A021629(n)]`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028042

/-- `Δ[A021894(n)-A021629(n)]` -/
def P11002843079323115666.Spec : Prop :=
  ∀ n, P11002843079323115666.a n = A028042 n

theorem P11002843079323115666.correct : P11002843079323115666.Spec := by
  intro n
  simp only [A028042]

end A028042

/-! ## A028042.P8483662636434079236

`2*A021629(n)-A021404(n)`
-/

namespace A028042.P8483662636434079236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021629 n - A021404 n

end

end A028042.P8483662636434079236

namespace A028042

/-- `2*A021629(n)-A021404(n)` -/
def P8483662636434079236.Spec : Prop :=
  ∀ n, P8483662636434079236.a n = A028042 n

end A028042

/-! ## A028042.P7399448421026332198

`2*A025975(n)-A025947(n)`
-/

namespace A028042.P7399448421026332198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025975 n - A025947 n

end

end A028042.P7399448421026332198

namespace A028042

/-- `2*A025975(n)-A025947(n)` -/
def P7399448421026332198.Spec : Prop :=
  ∀ n, P7399448421026332198.a n = A028042 n

end A028042

/-! ## A028042.P18302319815624445787

`2*A028052(n)-A028154(n)`
-/

namespace A028042.P18302319815624445787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028052 n - A028154 n

end

end A028042.P18302319815624445787

namespace A028042

/-- `2*A028052(n)-A028154(n)` -/
def P18302319815624445787.Spec : Prop :=
  ∀ n, P18302319815624445787.a n = A028042 n

end A028042

/-!
# A028043: Expansion of 1/((1-3x)(1-4x)(1-8x)(1-9x)).

The programs for A028043, the canonical program `A028043.P9094414372539477382` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028043 has offset 0).

The definition of A028043 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-24x+203x^2-708x^3+864x^4))` (program `A028043.P9094414372539477382`, by `A028043.P9094414372539477382.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028043.P9094414372539477382

`ogf(1/(1-24x+203x^2-708x^3+864x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028043

/-- `ogf(1/(1-24x+203x^2-708x^3+864x^4))` -/
def P9094414372539477382.Spec : Prop :=
  ∀ n, P9094414372539477382.a n = A028043 n

theorem P9094414372539477382.correct : P9094414372539477382.Spec := by
  intro n
  simp only [A028043]

end A028043

/-! ## A028043.P12295758794997118413

`A019664(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A028043.P12295758794997118413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019664 n + 3 * a (n - 1)

end

end A028043.P12295758794997118413

namespace A028043

/-- `A019664(n)+3*a(n-1)` -/
def P12295758794997118413.Spec : Prop :=
  ∀ n, P12295758794997118413.a n = A028043 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12295758794997118413.correct : P12295758794997118413.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028043] [A028043.P12295758794997118413.a, A028043.P9094414372539477382.a] [A019664, A019664.P7145517900530001286.a]

end A028043

/-! ## A028043.P10306104810134960044

`A018056(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A028043.P10306104810134960044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A018056 n + 4 * a (n - 1)

end

end A028043.P10306104810134960044

namespace A028043

/-- `A018056(n)+4*a(n-1)` -/
def P10306104810134960044.Spec : Prop :=
  ∀ n, P10306104810134960044.a n = A028043 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10306104810134960044.correct : P10306104810134960044.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028043] [A028043.P10306104810134960044.a, A028043.P9094414372539477382.a] [A018056, A018056.P17713825640660678899.a]

end A028043

/-! ## A028043.P15367844163344072859

`Δ[A021379(n)-A021374(n)]`
-/

namespace A028043.P15367844163344072859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021379 n - A021374 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028043.P15367844163344072859

namespace A028043

/-- `Δ[A021379(n)-A021374(n)]` -/
def P15367844163344072859.Spec : Prop :=
  ∀ n, P15367844163344072859.a n = A028043 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15367844163344072859.correct : P15367844163344072859.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028043, Nat.add_sub_cancel, A028043.P15367844163344072859.f1, A028043.P15367844163344072859.a, A028043.P9094414372539477382.a, A021374, A021374.P3500286924474961342.a, A021379, A021379.P12839643759343790784.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 203, -708, 864] [1, -16, 83, -164, 96] [1, -40, 670, -6112, 33073, -108184, 207312, -209664, 82944] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -17, 91, -183, 108] [1, -23, 188, -640, 768] [1, -40, 670, -6112, 33073, -108184, 207312, -209664, 82944] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -16, 83, -164, 96] [1, -24, 203, -708, 864] [1, -40, 670, -6112, 33073, -108184, 207312, -209664, 82944] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 91, -183, 108] [1, -23, 188, -640, 768] [1, -40, 670, -6112, 33073, -108184, 207312, -209664, 82944] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 83, -164, 96] [1, -24, 203, -708, 864] [1, -40, 670, -6112, 33073, -108184, 207312, -209664, 82944] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028043

/-! ## A028043.P2490897181067167042

`2*A028039(n)-A028038(n)`
-/

namespace A028043.P2490897181067167042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028039 n - A028038 n

end

end A028043.P2490897181067167042

namespace A028043

/-- `2*A028039(n)-A028038(n)` -/
def P2490897181067167042.Spec : Prop :=
  ∀ n, P2490897181067167042.a n = A028043 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2490897181067167042.correct : P2490897181067167042.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028043, Nat.add_sub_cancel, A028043.P2490897181067167042.a, A028043.P9094414372539477382.a, A028038, A028038.P13000999380578106198.a, A028039, A028039.P11649914112226270183.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 203, -708, 864] [1, -22, 173, -572, 672] [1, -46, 904, -9898, 65959, -273736, 690864, -969984, 580608] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 187, -633, 756] [1, -23, 188, -640, 768] [1, -46, 904, -9898, 65959, -273736, 690864, -969984, 580608] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 173, -572, 672] [1, -24, 203, -708, 864] [1, -46, 904, -9898, 65959, -273736, 690864, -969984, 580608] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028043

/-! ## A028043.P14611381361901950424

`Δ[A021904(n)-A021634(n)]`
-/

namespace A028043.P14611381361901950424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021904 n - A021634 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028043.P14611381361901950424

namespace A028043

/-- `Δ[A021904(n)-A021634(n)]` -/
def P14611381361901950424.Spec : Prop :=
  ∀ n, P14611381361901950424.a n = A028043 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14611381361901950424.correct : P14611381361901950424.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028043, Nat.add_sub_cancel, A028043.P14611381361901950424.f1, A028043.P14611381361901950424.a, A028043.P9094414372539477382.a, A021634, A021634.P16953132023550520285.a, A021904, A021904.P7020825903415638066.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 203, -708, 864] [1, -21, 143, -339, 216] [1, -45, 850, -8742, 53113, -193389, 407412, -445824, 186624] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -22, 161, -428, 288] [1, -23, 183, -585, 648] [1, -45, 850, -8742, 53113, -193389, 407412, -445824, 186624] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -21, 143, -339, 216] [1, -24, 203, -708, 864] [1, -45, 850, -8742, 53113, -193389, 407412, -445824, 186624] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 161, -428, 288] [1, -23, 183, -585, 648] [1, -45, 850, -8742, 53113, -193389, 407412, -445824, 186624] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 143, -339, 216] [1, -24, 203, -708, 864] [1, -45, 850, -8742, 53113, -193389, 407412, -445824, 186624] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028043

/-! ## A028043.P2306558069324392244

`2*A028044(n)-A028047(n)`
-/

namespace A028043.P2306558069324392244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028044 n - A028047 n

end

end A028043.P2306558069324392244

namespace A028043

/-- `2*A028044(n)-A028047(n)` -/
def P2306558069324392244.Spec : Prop :=
  ∀ n, P2306558069324392244.a n = A028043 n

end A028043

/-!
# A028044: Expansion of 1/((1-3x)(1-4x)(1-8x)(1-10x)).

The programs for A028044, the canonical program `A028044.P3217071603415050511` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028044 has offset 0).

The definition of A028044 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-25x+218x^2-776x^3+960x^4))` (program `A028044.P3217071603415050511`, by `A028044.P3217071603415050511.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028044.P3217071603415050511

`ogf(1/(1-25x+218x^2-776x^3+960x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028044

/-- `ogf(1/(1-25x+218x^2-776x^3+960x^4))` -/
def P3217071603415050511.Spec : Prop :=
  ∀ n, P3217071603415050511.a n = A028044 n

theorem P3217071603415050511.correct : P3217071603415050511.Spec := by
  intro n
  simp only [A028044]

end A028044

/-! ## A028044.P9657594243599804500

`(10^(n+4)-21*8^(n+3)+35*4^(n+3)-8*3^(n+4))/840`
-/

namespace A028044.P9657594243599804500
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 ^ (n + 4) : ℤ) - (21 * 8 ^ (n + 3) : ℤ) + (35 * 4 ^ (n + 3) : ℤ) - (8 * 3 ^ (n + 4) : ℤ) : ℚ) / 840

end

end A028044.P9657594243599804500

namespace A028044

/-- `(10^(n+4)-21*8^(n+3)+35*4^(n+3)-8*3^(n+4))/840` -/
def P9657594243599804500.Spec : Prop :=
  ∀ n, P9657594243599804500.a n = (A028044 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P9657594243599804500.correct : P9657594243599804500.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028044, Nat.add_sub_cancel, A028044.P9657594243599804500.a, A028044.P3217071603415050511.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A028044

/-! ## A028044.P8828582290309710074

`Δ[A021914(n)-A021644(n)]`
-/

namespace A028044.P8828582290309710074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021914 n - A021644 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028044.P8828582290309710074

namespace A028044

/-- `Δ[A021914(n)-A021644(n)]` -/
def P8828582290309710074.Spec : Prop :=
  ∀ n, P8828582290309710074.a n = A028044 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8828582290309710074.correct : P8828582290309710074.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028044, Nat.add_sub_cancel, A028044.P8828582290309710074.f1, A028044.P8828582290309710074.a, A028044.P3217071603415050511.a, A021644, A021644.P16957184910095630328.a, A021914, A021914.P14156928625881319412.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 218, -776, 960] [1, -22, 155, -374, 240] [1, -47, 923, -9821, 61412, -228932, 491344, -545280, 230400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -23, 174, -472, 320] [1, -24, 197, -642, 720] [1, -47, 923, -9821, 61412, -228932, 491344, -545280, 230400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -22, 155, -374, 240] [1, -25, 218, -776, 960] [1, -47, 923, -9821, 61412, -228932, 491344, -545280, 230400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 174, -472, 320] [1, -24, 197, -642, 720] [1, -47, 923, -9821, 61412, -228932, 491344, -545280, 230400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 155, -374, 240] [1, -25, 218, -776, 960] [1, -47, 923, -9821, 61412, -228932, 491344, -545280, 230400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028044

/-! ## A028044.P11589544656564866497

`2*A025977(n)-A025949(n)`
-/

namespace A028044.P11589544656564866497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025977 n - A025949 n

end

end A028044.P11589544656564866497

namespace A028044

/-- `2*A025977(n)-A025949(n)` -/
def P11589544656564866497.Spec : Prop :=
  ∀ n, P11589544656564866497.a n = A028044 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11589544656564866497.correct : P11589544656564866497.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028044, Nat.add_sub_cancel, A028044.P11589544656564866497.a, A028044.P3217071603415050511.a, A025949, A025949.P18230896524775221650.a, A025977, A025977.P4481698759197157128.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 218, -776, 960] [1, -23, 176, -508, 480] [1, -48, 969, -10698, 70356, -281400, 667808, -860160, 460800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 196, -624, 640] [1, -24, 197, -642, 720] [1, -48, 969, -10698, 70356, -281400, 667808, -860160, 460800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 176, -508, 480] [1, -25, 218, -776, 960] [1, -48, 969, -10698, 70356, -281400, 667808, -860160, 460800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028044

/-! ## A028044.P12168794663601817540

`2*A028035(n)-A028033(n)`
-/

namespace A028044.P12168794663601817540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028035 n - A028033 n

end

end A028044.P12168794663601817540

namespace A028044

/-- `2*A028035(n)-A028033(n)` -/
def P12168794663601817540.Spec : Prop :=
  ∀ n, P12168794663601817540.a n = A028044 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12168794663601817540.correct : P12168794663601817540.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028044, Nat.add_sub_cancel, A028044.P12168794663601817540.a, A028044.P3217071603415050511.a, A028033, A028033.P6471244570474442373.a, A028035, A028035.P14179390172017265055.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 218, -776, 960] [1, -21, 158, -504, 576] [1, -46, 901, -9808, 64876, -267040, 668352, -930816, 552960] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 184, -612, 720] [1, -23, 188, -640, 768] [1, -46, 901, -9808, 64876, -267040, 668352, -930816, 552960] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 158, -504, 576] [1, -25, 218, -776, 960] [1, -46, 901, -9808, 64876, -267040, 668352, -930816, 552960] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028044

/-! ## A028044.P10720226333060704692

`2*A028065(n)-A028121(n)`
-/

namespace A028044.P10720226333060704692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028065 n - A028121 n

end

end A028044.P10720226333060704692

namespace A028044

/-- `2*A028065(n)-A028121(n)` -/
def P10720226333060704692.Spec : Prop :=
  ∀ n, P10720226333060704692.a n = A028044 n

end A028044

/-!
# A028045: Expansion of 1/((1-3x)(1-4x)(1-8x)(1-11x)).

The programs for A028045, there is no canonical definition to state claims against.
-/

/-! ## A028045.P14418314250161393696

`2*A028030(n)-A028027(n)`
-/

namespace A028045.P14418314250161393696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028030 n - A028027 n

end

end A028045.P14418314250161393696

/-! ## A028045.P6025224402144509625

`A021394(n)+A021664(n)-A021374(n)`
-/

namespace A028045.P6025224402144509625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021394 n + (A021664 n - A021374 n)

end

end A028045.P6025224402144509625

/-! ## A028045.P4289014234801148355

`A025941(n)+A025969(n)-A025938(n)`
-/

namespace A028045.P4289014234801148355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025941 n + (A025969 n - A025938 n)

end

end A028045.P4289014234801148355

/-! ## A028045.P13610890639071947120

`A028066(n)+A028066(n)-A028122(n)`
-/

namespace A028045.P13610890639071947120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028066 n + (A028066 n - A028122 n)

end

end A028045.P13610890639071947120

/-! ## A028045.P17845009680530296306

`Δ[A021924(n)-A021664(n)]`
-/

namespace A028045.P17845009680530296306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021924 n - A021664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028045.P17845009680530296306

/-! ## A028045.P8164586119208297195

`2*A028066(n)-A028122(n)`
-/

namespace A028045.P8164586119208297195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028066 n - A028122 n

end

end A028045.P8164586119208297195

/-!
# A028046: Expansion of 1/((1-3x)(1-4x)(1-8x)(1-12x)).

The programs for A028046, there is no canonical definition to state claims against.
-/

/-! ## A028046.P16636748845196534421

`A019677(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A028046.P16636748845196534421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019677 n + 3 * a (n - 1)

end

end A028046.P16636748845196534421

/-! ## A028046.P4265040207840576742

`Δ[A021944(n)-A021674(n)]`
-/

namespace A028046.P4265040207840576742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021944 n - A021674 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028046.P4265040207840576742

/-! ## A028046.P3179829745349894646

`(A028051(n)+A028044(n))/2`
-/

namespace A028046.P3179829745349894646
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028051 n + A028044 n : ℚ) / 2

end

end A028046.P3179829745349894646

/-! ## A028046.P8597517184395786465

`2*A028067(n)-A028123(n)`
-/

namespace A028046.P8597517184395786465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028067 n - A028123 n

end

end A028046.P8597517184395786465

/-! ## A028046.P5663126327211357595

`A028065(n)+A028072(n)-A028123(n)`
-/

namespace A028046.P5663126327211357595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028065 n + (A028072 n - A028123 n)

end

end A028046.P5663126327211357595

/-! ## A028046.P11394056283324377713

`2*A028067(n)-(A028128(n)+A028121(n))/2`
-/

namespace A028046.P11394056283324377713
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A028067 n : ℚ) - (A028128 n + A028121 n : ℚ) / 2

end

end A028046.P11394056283324377713

/-! ## A028046.P6479048295200900824

`2*A028067(n)-(A021794(n)+A021944(n)-A021764(n))`
-/

namespace A028046.P6479048295200900824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028067 n - (A021794 n + (A021944 n - A021764 n))

end

end A028046.P6479048295200900824

/-!
# A028047: Expansion of 1/((1-3x)(1-4x)(1-9x)(1-10x)).

The programs for A028047, there is no canonical definition to state claims against.
-/

/-! ## A028047.P15961022584923905111

`A019682(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A028047.P15961022584923905111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019682 n + 3 * a (n - 1)

end

end A028047.P15961022584923905111

/-! ## A028047.P14570020975191154985

`Δ[A021384(n)-A021379(n)]`
-/

namespace A028047.P14570020975191154985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021384 n - A021379 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028047.P14570020975191154985

/-! ## A028047.P9049654690725943000

`2*A025980(n)-A025952(n)`
-/

namespace A028047.P9049654690725943000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025980 n - A025952 n

end

end A028047.P9049654690725943000

/-! ## A028047.P10306234485462535038

`2*A028044(n)-A028043(n)`
-/

namespace A028047.P10306234485462535038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028044 n - A028043 n

end

end A028047.P10306234485462535038

/-! ## A028047.P16929495581737196030

`2*A028068(n)-A028124(n)`
-/

namespace A028047.P16929495581737196030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028068 n - A028124 n

end

end A028047.P16929495581737196030

/-! ## A028047.P17140874237277491528

`A019682(n+1)+A021684(n)-A021684(n+1)`
-/

namespace A028047.P17140874237277491528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019682 (n + 1) + (A021684 n - A021684 (n + 1))

end

end A028047.P17140874237277491528

/-!
# A028048: Expansion of 1/((1-3x)(1-4x)(1-9x)(1-11x)).

The programs for A028048, there is no canonical definition to state claims against.
-/

/-! ## A028048.P13693769281566132290

`A019687(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A028048.P13693769281566132290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019687 n + 3 * a (n - 1)

end

end A028048.P13693769281566132290

/-! ## A028048.P10278917985823772475

`2*A025981(n)-A025953(n)`
-/

namespace A028048.P10278917985823772475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025981 n - A025953 n

end

end A028048.P10278917985823772475

/-! ## A028048.P9273543102464376394

`2*A028041(n)-A028039(n)`
-/

namespace A028048.P9273543102464376394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028041 n - A028039 n

end

end A028048.P9273543102464376394

/-! ## A028048.P5018055569469524429

`(A028050(n)+A028047(n))/2`
-/

namespace A028048.P5018055569469524429
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028050 n + A028047 n : ℚ) / 2

end

end A028048.P5018055569469524429

/-! ## A028048.P14497107124177458605

`(A028140(n)+A028036(n))/2`
-/

namespace A028048.P14497107124177458605
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028140 n + A028036 n : ℚ) / 2

end

end A028048.P14497107124177458605

/-!
# A028049: Expansion of 1/((1-3*x)*(1-4*x)*(1-9*x)*(1-12*x)).

The programs for A028049, there is no canonical definition to state claims against.
-/

/-! ## A028049.P2784924271373537247

`A017161(n)+9*a(n-1)` with `a(0)=1`
-/

namespace A028049.P2784924271373537247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017161 n + 9 * a (n - 1)

end

end A028049.P2784924271373537247

/-! ## A028049.P9723159941117669286

`2*A028037(n)-A028034(n)`
-/

namespace A028049.P9723159941117669286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028037 n - A028034 n

end

end A028049.P9723159941117669286

/-! ## A028049.P9910767184742262752

`2*A028070(n)-A028126(n)`
-/

namespace A028049.P9910767184742262752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028070 n - A028126 n

end

end A028049.P9910767184742262752

/-! ## A028049.P10180171218425499586

`4*a(n-1)+A000244(n)*A016208(n)` with `a(0)=1`
-/

namespace A028049.P10180171218425499586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  4 * a (n - 1) + A000244 n * A016208 n

end

end A028049.P10180171218425499586

/-! ## A028049.P14570032499163813742

`A028058(n)+A028176(n)-A028126(n)`
-/

namespace A028049.P14570032499163813742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028058 n + (A028176 n - A028126 n)

end

end A028049.P14570032499163813742

/-! ## A028049.P15310630211037216076

`Δ[A021974(n)-A021704(n)]`
-/

namespace A028049.P15310630211037216076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021974 n - A021704 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028049.P15310630211037216076

/-!
# A028050: Expansion of 1/((1-3x)(1-4x)(1-10x)(1-11x)).

The programs for A028050, the canonical program `A028050.P6606925558737457130` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028050 has offset 0).

The definition of A028050 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028050.P7305795736568797690

`(3*11^(n+3)-4*10^(n+3)+4^(n+4)-3^(n+4))/168`
-/

namespace A028050.P7305795736568797690
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * 11 ^ (n + 3) : ℤ) - (4 * 10 ^ (n + 3) : ℤ) + (4 ^ (n + 4) : ℤ) - (3 ^ (n + 4) : ℤ) : ℚ) / 168

end

end A028050.P7305795736568797690

namespace A028050

/-- `(3*11^(n+3)-4*10^(n+3)+4^(n+4)-3^(n+4))/168` -/
def P7305795736568797690.Spec : Prop :=
  ∀ n, P7305795736568797690.a n = (A028050 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7305795736568797690.correct : P7305795736568797690.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028050] [A028050.P7305795736568797690.a, A028050.P6606925558737457130.a] [A019742, A019742.P1241657517535043256.a]

end A028050

/-! ## A028050.P6606925558737457130

`A019742(n)+3*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028050

/-- `A019742(n)+3*a(n-1)` -/
def P6606925558737457130.Spec : Prop :=
  ∀ n, P6606925558737457130.a n = A028050 n

theorem P6606925558737457130.correct : P6606925558737457130.Spec := by
  intro n
  simp only [A028050]

end A028050

/-! ## A028050.P12879682540265393846

`2*A025983(n)-A025955(n)`
-/

namespace A028050.P12879682540265393846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025983 n - A025955 n

end

end A028050.P12879682540265393846

namespace A028050

/-- `2*A025983(n)-A025955(n)` -/
def P12879682540265393846.Spec : Prop :=
  ∀ n, P12879682540265393846.a n = A028050 n

end A028050

/-! ## A028050.P2575775979697722104

`2*A028048(n)-A028047(n)`
-/

namespace A028050.P2575775979697722104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028048 n - A028047 n

end

end A028050.P2575775979697722104

namespace A028050

/-- `2*A028048(n)-A028047(n)` -/
def P2575775979697722104.Spec : Prop :=
  ∀ n, P2575775979697722104.a n = A028050 n

end A028050

/-! ## A028050.P15830247651954690004

`2*A028071(n)-A028127(n)`
-/

namespace A028050.P15830247651954690004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028071 n - A028127 n

end

end A028050.P15830247651954690004

namespace A028050

/-- `2*A028071(n)-A028127(n)` -/
def P15830247651954690004.Spec : Prop :=
  ∀ n, P15830247651954690004.a n = A028050 n

end A028050

/-! ## A028050.P1732212196396102616

`A021884(n)+A021984(n)-A021604(n)`
-/

namespace A028050.P1732212196396102616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021884 n + (A021984 n - A021604 n)

end

end A028050.P1732212196396102616

namespace A028050

/-- `A021884(n)+A021984(n)-A021604(n)` -/
def P1732212196396102616.Spec : Prop :=
  ∀ n, P1732212196396102616.a n = A028050 n

end A028050

/-!
# A028051: Expansion of 1/((1-3x)(1-4x)(1-10x)(1-12x)).

The programs for A028051, there is no canonical definition to state claims against.
-/

/-! ## A028051.P7766763341455360555

`2*A028046(n)-A028044(n)`
-/

namespace A028051.P7766763341455360555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028046 n - A028044 n

end

end A028051.P7766763341455360555

/-! ## A028051.P5682421109530815368

`(A028052(n)+A028050(n))/2`
-/

namespace A028051.P5682421109530815368
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028052 n + A028050 n : ℚ) / 2

end

end A028051.P5682421109530815368

/-! ## A028051.P11294921978639305225

`2*A028072(n)-A028128(n)`
-/

namespace A028051.P11294921978639305225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028072 n - A028128 n

end

end A028051.P11294921978639305225

/-! ## A028051.P7947374234411521338

`12*a(n-1)+A016981(n)+A000007(n)` with `a(0)=1`
-/

namespace A028051.P7947374234411521338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  12 * a (n - 1) + (A016981 n + A000007 n)

end

end A028051.P7947374234411521338

/-! ## A028051.P3804363553041137587

`A025929(n)+A025956(n)-A025927(n)`
-/

namespace A028051.P3804363553041137587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025929 n + (A025956 n - A025927 n)

end

end A028051.P3804363553041137587

/-! ## A028051.P11479803086111389445

`A028071(n)+A028073(n)-A028128(n)`
-/

namespace A028051.P11479803086111389445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028071 n + (A028073 n - A028128 n)

end

end A028051.P11479803086111389445

/-!
# A028052: Expansion of 1/((1-3x)(1-4x)(1-11x)(1-12x)).

The programs for A028052, there is no canonical definition to state claims against.
-/

/-! ## A028052.P11605260312551201051

`A019752(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A028052.P11605260312551201051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019752 n + 3 * a (n - 1)

end

end A028052.P11605260312551201051

/-! ## A028052.P6890001972825049131

`A018208(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A028052.P6890001972825049131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A018208 n + 4 * a (n - 1)

end

end A028052.P6890001972825049131

/-! ## A028052.P10116808515889562028

`A017161(n)+11*a(n-1)` with `a(0)=1`
-/

namespace A028052.P10116808515889562028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017161 n + 11 * a (n - 1)

end

end A028052.P10116808515889562028

/-! ## A028052.P5593121897479534240

`Δ[A021404(n)-A021394(n)]`
-/

namespace A028052.P5593121897479534240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021404 n - A021394 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028052.P5593121897479534240

/-! ## A028052.P7769476195150744155

`2*A028051(n)-A028050(n)`
-/

namespace A028052.P7769476195150744155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028051 n - A028050 n

end

end A028052.P7769476195150744155

/-! ## A028052.P1295523382600964754

`(A028154(n)+A028042(n))/2`
-/

namespace A028052.P1295523382600964754
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028154 n + A028042 n : ℚ) / 2

end

end A028052.P1295523382600964754

/-! ## A028052.P16064659355847435930

`2*A028073(n)-A028129(n)`
-/

namespace A028052.P16064659355847435930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028073 n - A028129 n

end

end A028052.P16064659355847435930

/-! ## A028052.P15703629330598748204

`Δ[A022000(n)-A021734(n)]`
-/

namespace A028052.P15703629330598748204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022000 n - A021734 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028052.P15703629330598748204

/-!
# A028053: Expansion of 1/((1-3x)(1-5x)(1-6x)(1-7x)).

The programs for A028053, the canonical program `A028053.P10059606726888186175` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028053 has offset 0).

The definition of A028053 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+161x^2-531x^3+630x^4))` (program `A028053.P10059606726888186175`, by `A028053.P10059606726888186175.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028053.P10059606726888186175

`ogf(1/(1-21x+161x^2-531x^3+630x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028053

/-- `ogf(1/(1-21x+161x^2-531x^3+630x^4))` -/
def P10059606726888186175.Spec : Prop :=
  ∀ n, P10059606726888186175.a n = A028053 n

theorem P10059606726888186175.correct : P10059606726888186175.Spec := by
  intro n
  simp only [A028053]

end A028053

/-! ## A028053.P10191691300794784146

`(3*7^(n+3)-8*6^(n+3)+6*5^(n+3)-3^(n+3))/24`
-/

namespace A028053.P10191691300794784146
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * 7 ^ (n + 3) : ℤ) - (8 * 6 ^ (n + 3) : ℤ) + (6 * 5 ^ (n + 3) : ℤ) - (3 ^ (n + 3) : ℤ) : ℚ) / 24

end

end A028053.P10191691300794784146

namespace A028053

/-- `(3*7^(n+3)-8*6^(n+3)+6*5^(n+3)-3^(n+3))/24` -/
def P10191691300794784146.Spec : Prop :=
  ∀ n, P10191691300794784146.a n = (A028053 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10191691300794784146.correct : P10191691300794784146.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028053, Nat.add_sub_cancel, A028053.P10191691300794784146.a, A028053.P10059606726888186175.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A028053

/-! ## A028053.P9173992491690171843

`3*a(n-1)+A019757(n)` with `a(0)=1`
-/

namespace A028053.P9173992491690171843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + A019757 n

end

end A028053.P9173992491690171843

namespace A028053

/-- `3*a(n-1)+A019757(n)` -/
def P9173992491690171843.Spec : Prop :=
  ∀ n, P9173992491690171843.a n = A028053 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9173992491690171843.correct : P9173992491690171843.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028053] [A028053.P9173992491690171843.a, A028053.P10059606726888186175.a] [A019757, A019757.P6362715439619446998.a]

end A028053

/-! ## A028053.P9063217972475550321

`A017931(n)+5*a(n-1)` with `a(0)=1`
-/

namespace A028053.P9063217972475550321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017931 n + 5 * a (n - 1)

end

end A028053.P9063217972475550321

namespace A028053

/-- `A017931(n)+5*a(n-1)` -/
def P9063217972475550321.Spec : Prop :=
  ∀ n, P9063217972475550321.a n = A028053 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9063217972475550321.correct : P9063217972475550321.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028053] [A028053.P9063217972475550321.a, A028053.P10059606726888186175.a] [A017931, A017931.P12225333675931654244.a]

end A028053

/-! ## A028053.P15439849216929241046

`Δ[A021424(n)-A021414(n)]`
-/

namespace A028053.P15439849216929241046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021424 n - A021414 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028053.P15439849216929241046

namespace A028053

/-- `Δ[A021424(n)-A021414(n)]` -/
def P15439849216929241046.Spec : Prop :=
  ∀ n, P15439849216929241046.a n = A028053 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15439849216929241046.correct : P15439849216929241046.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028053, Nat.add_sub_cancel, A028053.P15439849216929241046.f1, A028053.P15439849216929241046.a, A028053.P10059606726888186175.a, A021414, A021414.P12530873902836268994.a, A021424, A021424.P102650957123181650.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 161, -531, 630] [1, -15, 77, -153, 90] [1, -36, 553, -4716, 24295, -76860, 144243, -144180, 56700] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -16, 86, -176, 105] [1, -20, 147, -468, 540] [1, -36, 553, -4716, 24295, -76860, 144243, -144180, 56700] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -15, 77, -153, 90] [1, -21, 161, -531, 630] [1, -36, 553, -4716, 24295, -76860, 144243, -144180, 56700] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 86, -176, 105] [1, -20, 147, -468, 540] [1, -36, 553, -4716, 24295, -76860, 144243, -144180, 56700] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 77, -153, 90] [1, -21, 161, -531, 630] [1, -36, 553, -4716, 24295, -76860, 144243, -144180, 56700] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028053

/-! ## A028053.P10365492241209684954

`2*A028032(n)-A028026(n)`
-/

namespace A028053.P10365492241209684954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028032 n - A028026 n

end

end A028053.P10365492241209684954

namespace A028053

/-- `2*A028032(n)-A028026(n)` -/
def P10365492241209684954.Spec : Prop :=
  ∀ n, P10365492241209684954.a n = A028053 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10365492241209684954.correct : P10365492241209684954.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028053, Nat.add_sub_cancel, A028053.P10365492241209684954.a, A028053.P10059606726888186175.a, A028026, A028026.P1923192084868938032.a, A028032, A028032.P3713963102112847.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 161, -531, 630] [1, -19, 131, -389, 420] [1, -40, 691, -6730, 40399, -152980, 356709, -468090, 264600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 145, -450, 504] [1, -20, 146, -460, 525] [1, -40, 691, -6730, 40399, -152980, 356709, -468090, 264600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 131, -389, 420] [1, -21, 161, -531, 630] [1, -40, 691, -6730, 40399, -152980, 356709, -468090, 264600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028053

/-! ## A028053.P3513541555338601769

`Δ[A021494(n)-A021424(n)]`
-/

namespace A028053.P3513541555338601769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021494 n - A021424 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028053.P3513541555338601769

namespace A028053

/-- `Δ[A021494(n)-A021424(n)]` -/
def P3513541555338601769.Spec : Prop :=
  ∀ n, P3513541555338601769.a n = A028053 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3513541555338601769.correct : P3513541555338601769.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028053, Nat.add_sub_cancel, A028053.P3513541555338601769.f1, A028053.P3513541555338601769.a, A028053.P10059606726888186175.a, A021424, A021424.P102650957123181650.a, A021494, A021494.P11943266353281723206.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 161, -531, 630] [1, -16, 86, -176, 105] [1, -37, 583, -5089, 26773, -86287, 164541, -166635, 66150] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -17, 97, -207, 126] [1, -20, 146, -460, 525] [1, -37, 583, -5089, 26773, -86287, 164541, -166635, 66150] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -16, 86, -176, 105] [1, -21, 161, -531, 630] [1, -37, 583, -5089, 26773, -86287, 164541, -166635, 66150] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 97, -207, 126] [1, -20, 146, -460, 525] [1, -37, 583, -5089, 26773, -86287, 164541, -166635, 66150] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 86, -176, 105] [1, -21, 161, -531, 630] [1, -37, 583, -5089, 26773, -86287, 164541, -166635, 66150] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028053

/-! ## A028053.P7956628701522723430

`2*A028054(n)-A028059(n)`
-/

namespace A028053.P7956628701522723430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028054 n - A028059 n

end

end A028053.P7956628701522723430

namespace A028053

/-- `2*A028054(n)-A028059(n)` -/
def P7956628701522723430.Spec : Prop :=
  ∀ n, P7956628701522723430.a n = A028053 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7956628701522723430.correct : P7956628701522723430.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028053, Nat.add_sub_cancel, A028053.P7956628701522723430.a, A028053.P10059606726888186175.a, A028054, A028054.P15397680120491841412.a, A028059, A028059.P11467405754852510829.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 161, -531, 630] [1, -22, 175, -594, 720] [1, -43, 798, -8342, 53681, -217539, 541584, -756540, 453600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 191, -673, 840] [1, -20, 147, -468, 540] [1, -43, 798, -8342, 53681, -217539, 541584, -756540, 453600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 175, -594, 720] [1, -21, 161, -531, 630] [1, -43, 798, -8342, 53681, -217539, 541584, -756540, 453600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028053

/-! ## A028053.P16447262886939397126

`2*A028055(n)-A028075(n)`
-/

namespace A028053.P16447262886939397126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028055 n - A028075 n

end

end A028053.P16447262886939397126

namespace A028053

/-- `2*A028055(n)-A028075(n)` -/
def P16447262886939397126.Spec : Prop :=
  ∀ n, P16447262886939397126.a n = A028053 n

end A028053

/-!
# A028054: Expansion of 1/((1-3x)(1-5x)(1-6x)(1-8x)).

The programs for A028054, the canonical program `A028054.P15397680120491841412` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028054 has offset 0).

The definition of A028054 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+175x^2-594x^3+720x^4))` (program `A028054.P15397680120491841412`, by `A028054.P15397680120491841412.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028054.P15397680120491841412

`ogf(1/(1-22x+175x^2-594x^3+720x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028054

/-- `ogf(1/(1-22x+175x^2-594x^3+720x^4))` -/
def P15397680120491841412.Spec : Prop :=
  ∀ n, P15397680120491841412.a n = A028054 n

theorem P15397680120491841412.correct : P15397680120491841412.Spec := by
  intro n
  simp only [A028054]

end A028054

/-! ## A028054.P4347206416303005116

`(8^(n+3)-5*6^(n+3)+5^(n+4)-3^(n+3))/30`
-/

namespace A028054.P4347206416303005116
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((8 ^ (n + 3) : ℤ) - (5 * 6 ^ (n + 3) : ℤ) + (5 ^ (n + 4) : ℤ) - (3 ^ (n + 3) : ℤ) : ℚ) / 30

end

end A028054.P4347206416303005116

namespace A028054

/-- `(8^(n+3)-5*6^(n+3)+5^(n+4)-3^(n+3))/30` -/
def P4347206416303005116.Spec : Prop :=
  ∀ n, P4347206416303005116.a n = (A028054 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4347206416303005116.correct : P4347206416303005116.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028054, Nat.add_sub_cancel, A028054.P4347206416303005116.a, A028054.P15397680120491841412.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A028054

/-! ## A028054.P3305789054763480649

`2*A025938(n)-A025930(n)`
-/

namespace A028054.P3305789054763480649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025938 n - A025930 n

end

end A028054.P3305789054763480649

namespace A028054

/-- `2*A025938(n)-A025930(n)` -/
def P3305789054763480649.Spec : Prop :=
  ∀ n, P3305789054763480649.a n = A028054 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3305789054763480649.correct : P3305789054763480649.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028054, Nat.add_sub_cancel, A028054.P3305789054763480649.a, A028054.P15397680120491841412.a, A025930, A025930.P13601756097548245917.a, A025938, A025938.P1078947030807843564.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 175, -594, 720] [1, -16, 91, -216, 180] [1, -38, 618, -5612, 31081, -107334, 225324, -262440, 129600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 124, -324, 288] [1, -19, 133, -405, 450] [1, -38, 618, -5612, 31081, -107334, 225324, -262440, 129600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 91, -216, 180] [1, -22, 175, -594, 720] [1, -38, 618, -5612, 31081, -107334, 225324, -262440, 129600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028054

/-! ## A028054.P13391970672056014611

`A025937(n)+A025943(n)-A025930(n)`
-/

namespace A028054.P13391970672056014611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025937 n + (A025943 n - A025930 n)

end

end A028054.P13391970672056014611

namespace A028054

/-- `A025937(n)+A025943(n)-A025930(n)` -/
def P13391970672056014611.Spec : Prop :=
  ∀ n, P13391970672056014611.a n = A028054 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13391970672056014611.correct : P13391970672056014611.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028054, Nat.add_sub_cancel, A028054.P13391970672056014611.a, A028054.P15397680120491841412.a, A025930, A025930.P13601756097548245917.a, A025937, A025937.P16511030986786114502.a, A025943, A025943.P2575977716037337469.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 12 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -22, 175, -594, 720] [1, -34, 492, -3950, 19211, -57888, 105480, -106272, 45360] [1, -56, 1415, -21318, 213127, -1488508, 7441481, -26812566, 69059736, -123930000, 147009168, -103459680, 32659200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -20, 137, -370, 336] [1, -36, 558, -4856, 25905, -86580, 176688, -200880, 97200] [1, -56, 1415, -21318, 213127, -1488508, 7441481, -26812566, 69059736, -123930000, 147009168, -103459680, 32659200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -18, 113, -288, 252] [1, -38, 618, -5612, 31081, -107334, 225324, -262440, 129600] [1, -56, 1415, -21318, 213127, -1488508, 7441481, -26812566, 69059736, -123930000, 147009168, -103459680, 32659200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -16, 91, -216, 180] [1, -40, 684, -6518, 37775, -136026, 296532, -357048, 181440] [1, -56, 1415, -21318, 213127, -1488508, 7441481, -26812566, 69059736, -123930000, 147009168, -103459680, 32659200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028054

/-! ## A028054.P7401975764697802486

`Δ[A021503(n)-A021434(n)]`
-/

namespace A028054.P7401975764697802486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021503 n - A021434 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028054.P7401975764697802486

namespace A028054

/-- `Δ[A021503(n)-A021434(n)]` -/
def P7401975764697802486.Spec : Prop :=
  ∀ n, P7401975764697802486.a n = A028054 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7401975764697802486.correct : P7401975764697802486.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028054, Nat.add_sub_cancel, A028054.P7401975764697802486.f1, A028054.P7401975764697802486.a, A028054.P15397680120491841412.a, A021434, A021434.P4015057971242735832.a, A021503, A021503.P17777882166042042487.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 175, -594, 720] [1, -17, 95, -199, 120] [1, -39, 644, -5858, 31941, -106135, 207606, -214560, 86400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -18, 107, -234, 144] [1, -21, 159, -515, 600] [1, -39, 644, -5858, 31941, -106135, 207606, -214560, 86400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -17, 95, -199, 120] [1, -22, 175, -594, 720] [1, -39, 644, -5858, 31941, -106135, 207606, -214560, 86400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 107, -234, 144] [1, -21, 159, -515, 600] [1, -39, 644, -5858, 31941, -106135, 207606, -214560, 86400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 95, -199, 120] [1, -22, 175, -594, 720] [1, -39, 644, -5858, 31941, -106135, 207606, -214560, 86400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028054

/-! ## A028054.P14359832541575516114

`2*A028059(n)-A028074(n)`
-/

namespace A028054.P14359832541575516114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028059 n - A028074 n

end

end A028054.P14359832541575516114

namespace A028054

/-- `2*A028059(n)-A028074(n)` -/
def P14359832541575516114.Spec : Prop :=
  ∀ n, P14359832541575516114.a n = A028054 n

end A028054

/-!
# A028055: Expansion of 1/((1-3x)(1-5x)(1-6x)(1-9x)).

The programs for A028055, the canonical program `A028055.P10607433164331704682` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028055 has offset 0).

The definition of A028055 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+189x^2-657x^3+810x^4))` (program `A028055.P10607433164331704682`, by `A028055.P10607433164331704682.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028055.P10607433164331704682

`ogf(1/(1-23x+189x^2-657x^3+810x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028055

/-- `ogf(1/(1-23x+189x^2-657x^3+810x^4))` -/
def P10607433164331704682.Spec : Prop :=
  ∀ n, P10607433164331704682.a n = A028055 n

theorem P10607433164331704682.correct : P10607433164331704682.Spec := by
  intro n
  simp only [A028055]

end A028055

/-! ## A028055.P14844360270570848733

`(9^(n+3)-8*6^(n+3)+9*5^(n+3)-2*3^(n+3))/72`
-/

namespace A028055.P14844360270570848733
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 ^ (n + 3) : ℤ) - (8 * 6 ^ (n + 3) : ℤ) + (9 * 5 ^ (n + 3) : ℤ) - (2 * 3 ^ (n + 3) : ℤ) : ℚ) / 72

end

end A028055.P14844360270570848733

namespace A028055

/-- `(9^(n+3)-8*6^(n+3)+9*5^(n+3)-2*3^(n+3))/72` -/
def P14844360270570848733.Spec : Prop :=
  ∀ n, P14844360270570848733.a n = (A028055 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14844360270570848733.correct : P14844360270570848733.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028055, Nat.add_sub_cancel, A028055.P14844360270570848733.a, A028055.P10607433164331704682.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A028055

/-! ## A028055.P15266751573391182721

`A017933(n)+5*a(n-1)` with `a(0)=1`
-/

namespace A028055.P15266751573391182721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017933 n + 5 * a (n - 1)

end

end A028055.P15266751573391182721

namespace A028055

/-- `A017933(n)+5*a(n-1)` -/
def P15266751573391182721.Spec : Prop :=
  ∀ n, P15266751573391182721.a n = A028055 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15266751573391182721.correct : P15266751573391182721.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028055] [A028055.P15266751573391182721.a, A028055.P10607433164331704682.a] [A017933, A017933.P12837446611480350974.a]

end A028055

/-! ## A028055.P18248269549238304818

`Δ[A021504(n)-A021454(n)]`
-/

namespace A028055.P18248269549238304818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021504 n - A021454 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028055.P18248269549238304818

namespace A028055

/-- `Δ[A021504(n)-A021454(n)]` -/
def P18248269549238304818.Spec : Prop :=
  ∀ n, P18248269549238304818.a n = A028055 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18248269549238304818.correct : P18248269549238304818.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028055, Nat.add_sub_cancel, A028055.P18248269549238304818.f1, A028055.P18248269549238304818.a, A028055.P10607433164331704682.a, A021454, A021454.P13458891443214044424.a, A021504, A021504.P15521397290571296023.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 189, -657, 810] [1, -18, 104, -222, 135] [1, -41, 707, -6673, 37533, -127971, 255609, -268515, 109350] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -19, 117, -261, 162] [1, -22, 172, -570, 675] [1, -41, 707, -6673, 37533, -127971, 255609, -268515, 109350] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -18, 104, -222, 135] [1, -23, 189, -657, 810] [1, -41, 707, -6673, 37533, -127971, 255609, -268515, 109350] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 117, -261, 162] [1, -22, 172, -570, 675] [1, -41, 707, -6673, 37533, -127971, 255609, -268515, 109350] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 104, -222, 135] [1, -23, 189, -657, 810] [1, -41, 707, -6673, 37533, -127971, 255609, -268515, 109350] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028055

/-! ## A028055.P4267663945465891776

`2*A028034(n)-A028028(n)`
-/

namespace A028055.P4267663945465891776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028034 n - A028028 n

end

end A028055.P4267663945465891776

namespace A028055

/-- `2*A028034(n)-A028028(n)` -/
def P4267663945465891776.Spec : Prop :=
  ∀ n, P4267663945465891776.a n = A028055 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4267663945465891776.correct : P4267663945465891776.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028055, Nat.add_sub_cancel, A028055.P4267663945465891776.a, A028055.P10607433164331704682.a, A028028, A028028.P11765546910853905069.a, A028034, A028034.P2548755882178282930.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 189, -657, 810] [1, -21, 155, -483, 540] [1, -44, 827, -8674, 55551, -222552, 544941, -746010, 437400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 171, -558, 648] [1, -22, 172, -570, 675] [1, -44, 827, -8674, 55551, -222552, 544941, -746010, 437400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 155, -483, 540] [1, -23, 189, -657, 810] [1, -44, 827, -8674, 55551, -222552, 544941, -746010, 437400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028055

/-! ## A028055.P824982524073967130

`2*A028060(n)-A028075(n)`
-/

namespace A028055.P824982524073967130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028060 n - A028075 n

end

end A028055.P824982524073967130

namespace A028055

/-- `2*A028060(n)-A028075(n)` -/
def P824982524073967130.Spec : Prop :=
  ∀ n, P824982524073967130.a n = A028055 n

end A028055

/-! ## A028055.P2178717871718067466

`A028054(n)+A028079(n)-A028064(n)`
-/

namespace A028055.P2178717871718067466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028054 n + (A028079 n - A028064 n)

end

end A028055.P2178717871718067466

namespace A028055

/-- `A028054(n)+A028079(n)-A028064(n)` -/
def P2178717871718067466.Spec : Prop :=
  ∀ n, P2178717871718067466.a n = A028055 n

end A028055

/-! ## A028055.P9655523942660268971

`2*A028058(n)-A028070(n)`
-/

namespace A028055.P9655523942660268971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028058 n - A028070 n

end

end A028055.P9655523942660268971

namespace A028055

/-- `2*A028058(n)-A028070(n)` -/
def P9655523942660268971.Spec : Prop :=
  ∀ n, P9655523942660268971.a n = A028055 n

end A028055

/-!
# A028056: Expansion of 1/((1-3x)(1-5x)(1-6x)(1-10x)).

The programs for A028056, the canonical program `A028056.P5600474672624184947` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028056 has offset 0).

The definition of A028056 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-24x+203x^2-720x^3+900x^4))` (program `A028056.P5600474672624184947`, by `A028056.P5600474672624184947.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028056.P5600474672624184947

`ogf(1/(1-24x+203x^2-720x^3+900x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028056

/-- `ogf(1/(1-24x+203x^2-720x^3+900x^4))` -/
def P5600474672624184947.Spec : Prop :=
  ∀ n, P5600474672624184947.a n = A028056 n

theorem P5600474672624184947.correct : P5600474672624184947.Spec := by
  intro n
  simp only [A028056]

end A028056

/-! ## A028056.P3315434457736523132

`2*A025934(n)-A025930(n)`
-/

namespace A028056.P3315434457736523132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025934 n - A025930 n

end

end A028056.P3315434457736523132

namespace A028056

/-- `2*A025934(n)-A025930(n)` -/
def P3315434457736523132.Spec : Prop :=
  ∀ n, P3315434457736523132.a n = A028056 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3315434457736523132.correct : P3315434457736523132.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028056, Nat.add_sub_cancel, A028056.P3315434457736523132.a, A028056.P5600474672624184947.a, A025930, A025930.P13601756097548245917.a, A025934, A025934.P7806361068706034674.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 203, -720, 900] [1, -16, 91, -216, 180] [1, -40, 678, -6368, 36257, -128088, 273960, -324000, 162000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 131, -340, 300] [1, -20, 147, -468, 540] [1, -40, 678, -6368, 36257, -128088, 273960, -324000, 162000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 91, -216, 180] [1, -24, 203, -720, 900] [1, -40, 678, -6368, 36257, -128088, 273960, -324000, 162000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028056

/-! ## A028056.P4805450277223063938

`A028035(n)+A028035(n)-A028029(n)`
-/

namespace A028056.P4805450277223063938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028035 n + (A028035 n - A028029 n)

end

end A028056.P4805450277223063938

namespace A028056

/-- `A028035(n)+A028035(n)-A028029(n)` -/
def P4805450277223063938.Spec : Prop :=
  ∀ n, P4805450277223063938.a n = A028056 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4805450277223063938.correct : P4805450277223063938.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028056, Nat.add_sub_cancel, A028056.P4805450277223063938.a, A028056.P5600474672624184947.a, A028029, A028029.P8839622255318130593.a, A028035, A028035.P14179390172017265055.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 203, -720, 900] [1, -22, 167, -530, 600] [1, -46, 898, -9724, 63961, -262030, 653700, -909000, 540000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 184, -612, 720] [1, -23, 185, -625, 750] [1, -46, 898, -9724, 63961, -262030, 653700, -909000, 540000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 167, -530, 600] [1, -24, 203, -720, 900] [1, -46, 898, -9724, 63961, -262030, 653700, -909000, 540000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028056

/-! ## A028056.P3370726100954009323

`Δ[A021514(n)-A021464(n)]`
-/

namespace A028056.P3370726100954009323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021514 n - A021464 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028056.P3370726100954009323

namespace A028056

/-- `Δ[A021514(n)-A021464(n)]` -/
def P3370726100954009323.Spec : Prop :=
  ∀ n, P3370726100954009323.a n = A028056 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3370726100954009323.correct : P3370726100954009323.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028056, Nat.add_sub_cancel, A028056.P3370726100954009323.f1, A028056.P3370726100954009323.a, A028056.P5600474672624184947.a, A021464, A021464.P15147923074116986162.a, A021514, A021514.P17346643647973288659.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 203, -720, 900] [1, -19, 113, -245, 150] [1, -43, 772, -7534, 43549, -151795, 308550, -328500, 135000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -20, 127, -288, 180] [1, -23, 185, -625, 750] [1, -43, 772, -7534, 43549, -151795, 308550, -328500, 135000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -19, 113, -245, 150] [1, -24, 203, -720, 900] [1, -43, 772, -7534, 43549, -151795, 308550, -328500, 135000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 127, -288, 180] [1, -23, 185, -625, 750] [1, -43, 772, -7534, 43549, -151795, 308550, -328500, 135000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 113, -245, 150] [1, -24, 203, -720, 900] [1, -43, 772, -7534, 43549, -151795, 308550, -328500, 135000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028056

/-! ## A028056.P5239221259855069855

`2*A028035(n)-A028029(n)`
-/

namespace A028056.P5239221259855069855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028035 n - A028029 n

end

end A028056.P5239221259855069855

namespace A028056

/-- `2*A028035(n)-A028029(n)` -/
def P5239221259855069855.Spec : Prop :=
  ∀ n, P5239221259855069855.a n = A028056 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5239221259855069855.correct : P5239221259855069855.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028056, Nat.add_sub_cancel, A028056.P5239221259855069855.a, A028056.P5600474672624184947.a, A028029, A028029.P8839622255318130593.a, A028035, A028035.P14179390172017265055.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 203, -720, 900] [1, -22, 167, -530, 600] [1, -46, 898, -9724, 63961, -262030, 653700, -909000, 540000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 184, -612, 720] [1, -23, 185, -625, 750] [1, -46, 898, -9724, 63961, -262030, 653700, -909000, 540000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 167, -530, 600] [1, -24, 203, -720, 900] [1, -46, 898, -9724, 63961, -262030, 653700, -909000, 540000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028056

/-! ## A028056.P622537290996649645

`(A028065(n)+A028054(n))/2`
-/

namespace A028056.P622537290996649645
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028065 n + A028054 n : ℚ) / 2

end

end A028056.P622537290996649645

namespace A028056

/-- `(A028065(n)+A028054(n))/2` -/
def P622537290996649645.Spec : Prop :=
  ∀ n, P622537290996649645.a n = (A028056 n : ℚ)

end A028056

/-! ## A028056.P5047843565300042915

`2*A028061(n)-A028076(n)`
-/

namespace A028056.P5047843565300042915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028061 n - A028076 n

end

end A028056.P5047843565300042915

namespace A028056

/-- `2*A028061(n)-A028076(n)` -/
def P5047843565300042915.Spec : Prop :=
  ∀ n, P5047843565300042915.a n = A028056 n

end A028056

/-!
# A028057: Expansion of 1/((1-3x)(1-5x)(1-6x)(1-11x)).

The programs for A028057, the canonical program `A028057.P5197919689534140541` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028057 has offset 0).

The definition of A028057 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-25x+217x^2-783x^3+990x^4))` (program `A028057.P5197919689534140541`, by `A028057.P5197919689534140541.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028057.P5197919689534140541

`ogf(1/(1-25x+217x^2-783x^3+990x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028057

/-- `ogf(1/(1-25x+217x^2-783x^3+990x^4))` -/
def P5197919689534140541.Spec : Prop :=
  ∀ n, P5197919689534140541.a n = A028057 n

theorem P5197919689534140541.correct : P5197919689534140541.Spec := by
  intro n
  simp only [A028057]

end A028057

/-! ## A028057.P8380822359520795287

`(11^(n+3)-16*6^(n+3)+20*5^(n+3)-5*3^(n+3))/240`
-/

namespace A028057.P8380822359520795287
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((11 ^ (n + 3) : ℤ) - (16 * 6 ^ (n + 3) : ℤ) + (20 * 5 ^ (n + 3) : ℤ) - (5 * 3 ^ (n + 3) : ℤ) : ℚ) / 240

end

end A028057.P8380822359520795287

namespace A028057

/-- `(11^(n+3)-16*6^(n+3)+20*5^(n+3)-5*3^(n+3))/240` -/
def P8380822359520795287.Spec : Prop :=
  ∀ n, P8380822359520795287.a n = (A028057 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8380822359520795287.correct : P8380822359520795287.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028057, Nat.add_sub_cancel, A028057.P8380822359520795287.a, A028057.P5197919689534140541.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A028057

/-! ## A028057.P10743766592625692932

`A017917(n)+6*a(n-1)` with `a(0)=1`
-/

namespace A028057.P10743766592625692932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017917 n + 6 * a (n - 1)

end

end A028057.P10743766592625692932

namespace A028057

/-- `A017917(n)+6*a(n-1)` -/
def P10743766592625692932.Spec : Prop :=
  ∀ n, P10743766592625692932.a n = A028057 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10743766592625692932.correct : P10743766592625692932.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028057] [A028057.P10743766592625692932.a, A028057.P5197919689534140541.a] [A017917, A017917.P964929443226726715.a]

end A028057

/-! ## A028057.P4315599482785265461

`2*A021474(n)-A021414(n)`
-/

namespace A028057.P4315599482785265461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021474 n - A021414 n

end

end A028057.P4315599482785265461

namespace A028057

/-- `2*A021474(n)-A021414(n)` -/
def P4315599482785265461.Spec : Prop :=
  ∀ n, P4315599482785265461.a n = A028057 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4315599482785265461.correct : P4315599482785265461.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028057, Nat.add_sub_cancel, A028057.P4315599482785265461.a, A028057.P5197919689534140541.a, A021414, A021414.P12530873902836268994.a, A021474, A021474.P1153325411045422694.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 217, -783, 990] [1, -15, 77, -153, 90] [1, -40, 669, -6116, 33359, -110592, 215559, -221940, 89100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 122, -268, 165] [1, -20, 147, -468, 540] [1, -40, 669, -6116, 33359, -110592, 215559, -221940, 89100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 77, -153, 90] [1, -25, 217, -783, 990] [1, -40, 669, -6116, 33359, -110592, 215559, -221940, 89100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028057

/-! ## A028057.P7105883884125074670

`A028062(n)+A028062(n)-A028077(n)`
-/

namespace A028057.P7105883884125074670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028062 n + (A028062 n - A028077 n)

end

end A028057.P7105883884125074670

namespace A028057

/-- `A028062(n)+A028062(n)-A028077(n)` -/
def P7105883884125074670.Spec : Prop :=
  ∀ n, P7105883884125074670.a n = A028057 n

end A028057

/-! ## A028057.P6673249334713778835

`A028077(n)+A028077(n)-A028168(n)`
-/

namespace A028057.P6673249334713778835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028077 n + (A028077 n - A028168 n)

end

end A028057.P6673249334713778835

namespace A028057

/-- `A028077(n)+A028077(n)-A028168(n)` -/
def P6673249334713778835.Spec : Prop :=
  ∀ n, P6673249334713778835.a n = A028057 n

end A028057

/-! ## A028057.P713981856255509376

`2*A028062(n)-A028077(n)`
-/

namespace A028057.P713981856255509376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028062 n - A028077 n

end

end A028057.P713981856255509376

namespace A028057

/-- `2*A028062(n)-A028077(n)` -/
def P713981856255509376.Spec : Prop :=
  ∀ n, P713981856255509376.a n = A028057 n

end A028057

/-! ## A028057.P14480007595696377721

`2*A028077(n)-A028168(n)`
-/

namespace A028057.P14480007595696377721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028077 n - A028168 n

end

end A028057.P14480007595696377721

namespace A028057

/-- `2*A028077(n)-A028168(n)` -/
def P14480007595696377721.Spec : Prop :=
  ∀ n, P14480007595696377721.a n = A028057 n

end A028057

/-! ## A028057.P2961689313727212650

`A028060(n)+A028069(n)-A028077(n)`
-/

namespace A028057.P2961689313727212650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028060 n + (A028069 n - A028077 n)

end

end A028057.P2961689313727212650

namespace A028057

/-- `A028060(n)+A028069(n)-A028077(n)` -/
def P2961689313727212650.Spec : Prop :=
  ∀ n, P2961689313727212650.a n = A028057 n

end A028057

/-!
# A028058: Expansion of 1/((1-3x)(1-5x)(1-6x)(1-12x)).

The programs for A028058, there is no canonical definition to state claims against.
-/

/-! ## A028058.P11820675321317013539

`A019869(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A028058.P11820675321317013539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019869 n + 3 * a (n - 1)

end

end A028058.P11820675321317013539

/-! ## A028058.P14214635754444375378

`A028037(n)+A028037(n)-A028031(n)`
-/

namespace A028058.P14214635754444375378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028037 n + (A028037 n - A028031 n)

end

end A028058.P14214635754444375378

/-! ## A028058.P2989770868746797532

`Δ[A021534(n)-A021484(n)]`
-/

namespace A028058.P2989770868746797532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021534 n - A021484 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028058.P2989770868746797532

/-! ## A028058.P1740373563586582496

`2*A028037(n)-A028031(n)`
-/

namespace A028058.P1740373563586582496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028037 n - A028031 n

end

end A028058.P1740373563586582496

/-! ## A028058.P643946114025778704

`(A028070(n)+A028055(n))/2`
-/

namespace A028058.P643946114025778704
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028070 n + A028055 n : ℚ) / 2

end

end A028058.P643946114025778704

/-! ## A028058.P852659634555770296

`2*A028063(n)-A028078(n)`
-/

namespace A028058.P852659634555770296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028063 n - A028078 n

end

end A028058.P852659634555770296

/-! ## A028058.P17559637510728169787

`2*A028070(n)-A028176(n)`
-/

namespace A028058.P17559637510728169787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028070 n - A028176 n

end

end A028058.P17559637510728169787

/-! ## A028058.P10211443864072125716

`A028057(n)+A028088(n)-A028073(n)`
-/

namespace A028058.P10211443864072125716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028057 n + (A028088 n - A028073 n)

end

end A028058.P10211443864072125716

/-!
# A028059: Expansion of 1/((1-3x)(1-5x)(1-7x)(1-8x)).

The programs for A028059, the canonical program `A028059.P11467405754852510829` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028059 has offset 0).

The definition of A028059 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+191x^2-673x^3+840x^4))` (program `A028059.P11467405754852510829`, by `A028059.P11467405754852510829.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028059.P11467405754852510829

`ogf(1/(1-23x+191x^2-673x^3+840x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028059

/-- `ogf(1/(1-23x+191x^2-673x^3+840x^4))` -/
def P11467405754852510829.Spec : Prop :=
  ∀ n, P11467405754852510829.a n = A028059 n

theorem P11467405754852510829.correct : P11467405754852510829.Spec := by
  intro n
  simp only [A028059]

end A028059

/-! ## A028059.P1043984379278065322

`(8^(n+4)-15*7^(n+3)+2*5^(n+4)-3^(n+4))/120`
-/

namespace A028059.P1043984379278065322
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((8 ^ (n + 4) : ℤ) - (15 * 7 ^ (n + 3) : ℤ) + (2 * 5 ^ (n + 4) : ℤ) - (3 ^ (n + 4) : ℤ) : ℚ) / 120

end

end A028059.P1043984379278065322

namespace A028059

/-- `(8^(n+4)-15*7^(n+3)+2*5^(n+4)-3^(n+4))/120` -/
def P1043984379278065322.Spec : Prop :=
  ∀ n, P1043984379278065322.a n = (A028059 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1043984379278065322.correct : P1043984379278065322.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028059, Nat.add_sub_cancel, A028059.P1043984379278065322.a, A028059.P11467405754852510829.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A028059

/-! ## A028059.P4605179579183635163

`2*A025943(n)-A025931(n)`
-/

namespace A028059.P4605179579183635163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025943 n - A025931 n

end

end A028059.P4605179579183635163

namespace A028059

/-- `2*A025943(n)-A025931(n)` -/
def P4605179579183635163.Spec : Prop :=
  ∀ n, P4605179579183635163.a n = A028059 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4605179579183635163.correct : P4605179579183635163.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028059, Nat.add_sub_cancel, A028059.P4605179579183635163.a, A028059.P11467405754852510829.a, A025931, A025931.P6192433816313007881.a, A025943, A025943.P2575977716037337469.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 191, -673, 840] [1, -17, 101, -247, 210] [1, -40, 683, -6490, 37463, -134260, 291181, -348810, 176400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 137, -370, 336] [1, -20, 146, -460, 525] [1, -40, 683, -6490, 37463, -134260, 291181, -348810, 176400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 101, -247, 210] [1, -23, 191, -673, 840] [1, -40, 683, -6490, 37463, -134260, 291181, -348810, 176400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028059

/-! ## A028059.P3083762300676304884

`2*A028054(n)-A028053(n)`
-/

namespace A028059.P3083762300676304884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028054 n - A028053 n

end

end A028059.P3083762300676304884

namespace A028059

/-- `2*A028054(n)-A028053(n)` -/
def P3083762300676304884.Spec : Prop :=
  ∀ n, P3083762300676304884.a n = A028059 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3083762300676304884.correct : P3083762300676304884.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028059, Nat.add_sub_cancel, A028059.P3083762300676304884.a, A028059.P11467405754852510829.a, A028053, A028053.P10059606726888186175.a, A028054, A028054.P15397680120491841412.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 191, -673, 840] [1, -21, 161, -531, 630] [1, -44, 835, -8918, 58567, -241904, 612933, -870030, 529200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 175, -594, 720] [1, -22, 176, -602, 735] [1, -44, 835, -8918, 58567, -241904, 612933, -870030, 529200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 161, -531, 630] [1, -23, 191, -673, 840] [1, -44, 835, -8918, 58567, -241904, 612933, -870030, 529200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028059

/-! ## A028059.P16593286560371525015

`A022452(n)+A022452(n)-A021544(n)`
-/

namespace A028059.P16593286560371525015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022452 n + (A022452 n - A021544 n)

end

end A028059.P16593286560371525015

namespace A028059

/-- `A022452(n)+A022452(n)-A021544(n)` -/
def P16593286560371525015.Spec : Prop :=
  ∀ n, P16593286560371525015.a n = A028059 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16593286560371525015.correct : P16593286560371525015.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028059, Nat.add_sub_cancel, A028059.P16593286560371525015.a, A028059.P11467405754852510829.a, A021544, A021544.P1947391946574971869.a, A022452, A022452.P4602929851949619853.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 191, -673, 840] [1, -19, 119, -269, 168] [1, -42, 747, -7308, 42711, -151290, 313085, -339024, 141120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 151, -411, 280] [1, -21, 155, -471, 504] [1, -42, 747, -7308, 42711, -151290, 313085, -339024, 141120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 119, -269, 168] [1, -23, 191, -673, 840] [1, -42, 747, -7308, 42711, -151290, 313085, -339024, 141120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028059

/-! ## A028059.P9018341631916508245

`Δ[A021434(n)-A021424(n)]`
-/

namespace A028059.P9018341631916508245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021434 n - A021424 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028059.P9018341631916508245

namespace A028059

/-- `Δ[A021434(n)-A021424(n)]` -/
def P9018341631916508245.Spec : Prop :=
  ∀ n, P9018341631916508245.a n = A028059 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9018341631916508245.correct : P9018341631916508245.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028059, Nat.add_sub_cancel, A028059.P9018341631916508245.f1, A028059.P9018341631916508245.a, A028059.P11467405754852510829.a, A021424, A021424.P102650957123181650.a, A021434, A021434.P4015057971242735832.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 191, -673, 840] [1, -16, 86, -176, 105] [1, -39, 645, -5883, 32187, -107349, 210743, -218505, 88200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -17, 95, -199, 120] [1, -22, 176, -602, 735] [1, -39, 645, -5883, 32187, -107349, 210743, -218505, 88200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -16, 86, -176, 105] [1, -23, 191, -673, 840] [1, -39, 645, -5883, 32187, -107349, 210743, -218505, 88200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 95, -199, 120] [1, -22, 176, -602, 735] [1, -39, 645, -5883, 32187, -107349, 210743, -218505, 88200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 86, -176, 105] [1, -23, 191, -673, 840] [1, -39, 645, -5883, 32187, -107349, 210743, -218505, 88200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028059

/-! ## A028059.P959128272289266220

`2*A022452(n)-A021544(n)`
-/

namespace A028059.P959128272289266220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022452 n - A021544 n

end

end A028059.P959128272289266220

namespace A028059

/-- `2*A022452(n)-A021544(n)` -/
def P959128272289266220.Spec : Prop :=
  ∀ n, P959128272289266220.a n = A028059 n

/-- Found by the tactic `common_recurrence`. -/
theorem P959128272289266220.correct : P959128272289266220.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028059, Nat.add_sub_cancel, A028059.P959128272289266220.a, A028059.P11467405754852510829.a, A021544, A021544.P1947391946574971869.a, A022452, A022452.P4602929851949619853.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 191, -673, 840] [1, -19, 119, -269, 168] [1, -42, 747, -7308, 42711, -151290, 313085, -339024, 141120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 151, -411, 280] [1, -21, 155, -471, 504] [1, -42, 747, -7308, 42711, -151290, 313085, -339024, 141120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 119, -269, 168] [1, -23, 191, -673, 840] [1, -42, 747, -7308, 42711, -151290, 313085, -339024, 141120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028059

/-! ## A028059.P1232733350992195494

`2*A028060(n)-A028064(n)`
-/

namespace A028059.P1232733350992195494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028060 n - A028064 n

end

end A028059.P1232733350992195494

namespace A028059

/-- `2*A028060(n)-A028064(n)` -/
def P1232733350992195494.Spec : Prop :=
  ∀ n, P1232733350992195494.a n = A028059 n

end A028059

/-! ## A028059.P15108708408471854976

`2*A028064(n)-A028089(n)`
-/

namespace A028059.P15108708408471854976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028064 n - A028089 n

end

end A028059.P15108708408471854976

namespace A028059

/-- `2*A028064(n)-A028089(n)` -/
def P15108708408471854976.Spec : Prop :=
  ∀ n, P15108708408471854976.a n = A028059 n

end A028059

/-! ## A028059.P9900174726709251206

`2*A028062(n)-A028091(n)`
-/

namespace A028059.P9900174726709251206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028062 n - A028091 n

end

end A028059.P9900174726709251206

namespace A028059

/-- `2*A028062(n)-A028091(n)` -/
def P9900174726709251206.Spec : Prop :=
  ∀ n, P9900174726709251206.a n = A028059 n

end A028059

/-!
# A028060: Expansion of 1/((1-3x)(1-5x)(1-7x)(1-9x)).

The programs for A028060, the canonical program `A028060.P4099945086459729093` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028060 has offset 0).

The definition of A028060 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-24x+206x^2-744x^3+945x^4))` (program `A028060.P4099945086459729093`, by `A028060.P4099945086459729093.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028060.P4099945086459729093

`ogf(1/(1-24x+206x^2-744x^3+945x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028060

/-- `ogf(1/(1-24x+206x^2-744x^3+945x^4))` -/
def P4099945086459729093.Spec : Prop :=
  ∀ n, P4099945086459729093.a n = A028060 n

theorem P4099945086459729093.correct : P4099945086459729093.Spec := by
  intro n
  simp only [A028060]

end A028060

/-! ## A028060.P12974437117252257621

`(9^(n+3)-3*7^(n+3)+3*5^(n+3)-3^(n+3))/48`
-/

namespace A028060.P12974437117252257621
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 ^ (n + 3) : ℤ) - (3 * 7 ^ (n + 3) : ℤ) + (3 * 5 ^ (n + 3) : ℤ) - (3 ^ (n + 3) : ℤ) : ℚ) / 48

end

end A028060.P12974437117252257621

namespace A028060

/-- `(9^(n+3)-3*7^(n+3)+3*5^(n+3)-3^(n+3))/48` -/
def P12974437117252257621.Spec : Prop :=
  ∀ n, P12974437117252257621.a n = (A028060 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12974437117252257621.correct : P12974437117252257621.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028060, Nat.add_sub_cancel, A028060.P12974437117252257621.a, A028060.P4099945086459729093.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A028060

/-! ## A028060.P3872341486085962254

`2*A022453(n)-A021594(n)`
-/

namespace A028060.P3872341486085962254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022453 n - A021594 n

end

end A028060.P3872341486085962254

namespace A028060

/-- `2*A022453(n)-A021594(n)` -/
def P3872341486085962254.Spec : Prop :=
  ∀ n, P3872341486085962254.a n = A028060 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3872341486085962254.correct : P3872341486085962254.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028060, Nat.add_sub_cancel, A028060.P3872341486085962254.a, A028060.P4099945086459729093.a, A021594, A021594.P12796524301981661009.a, A022453, A022453.P16160188502226434084.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 206, -744, 945] [1, -20, 130, -300, 189] [1, -44, 816, -8284, 49994, -181956, 384984, -424116, 178605] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 164, -458, 315] [1, -22, 168, -522, 567] [1, -44, 816, -8284, 49994, -181956, 384984, -424116, 178605] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 130, -300, 189] [1, -24, 206, -744, 945] [1, -44, 816, -8284, 49994, -181956, 384984, -424116, 178605] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028060

/-! ## A028060.P8063181738668452162

`A021544(n)+A021634(n)-A021424(n)`
-/

namespace A028060.P8063181738668452162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021544 n + (A021634 n - A021424 n)

end

end A028060.P8063181738668452162

namespace A028060

/-- `A021544(n)+A021634(n)-A021424(n)` -/
def P8063181738668452162.Spec : Prop :=
  ∀ n, P8063181738668452162.a n = A028060 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8063181738668452162.correct : P8063181738668452162.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028060, Nat.add_sub_cancel, A028060.P8063181738668452162.a, A028060.P4099945086459729093.a, A021424, A021424.P102650957123181650.a, A021544, A021544.P1947391946574971869.a, A021634, A021634.P16953132023550520285.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 12 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -24, 206, -744, 945] [1, -35, 509, -3983, 18155, -48761, 74287, -57813, 17640] [1, -59, 1555, -24153, 245586, -1716750, 8428838, -29156722, 70142933, -113681511, 116847927, -67757445, 16669800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -21, 143, -339, 216] [1, -38, 614, -5486, 29480, -96818, 187642, -192570, 77175] [1, -59, 1555, -24153, 245586, -1716750, 8428838, -29156722, 70142933, -113681511, 116847927, -67757445, 16669800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -19, 119, -269, 168] [1, -40, 676, -6280, 34894, -117880, 233844, -244440, 99225] [1, -59, 1555, -24153, 245586, -1716750, 8428838, -29156722, 70142933, -113681511, 116847927, -67757445, 16669800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -16, 86, -176, 105] [1, -43, 781, -7783, 46219, -165937, 347199, -379197, 158760] [1, -59, 1555, -24153, 245586, -1716750, 8428838, -29156722, 70142933, -113681511, 116847927, -67757445, 16669800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028060

/-! ## A028060.P2148708448503517559

`2*A028062(n)-A028069(n)`
-/

namespace A028060.P2148708448503517559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028062 n - A028069 n

end

end A028060.P2148708448503517559

namespace A028060

/-- `2*A028062(n)-A028069(n)` -/
def P2148708448503517559.Spec : Prop :=
  ∀ n, P2148708448503517559.a n = A028060 n

end A028060

/-! ## A028060.P14840650407564689156

`2*A028069(n)-A028185(n)`
-/

namespace A028060.P14840650407564689156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028069 n - A028185 n

end

end A028060.P14840650407564689156

namespace A028060

/-- `2*A028069(n)-A028185(n)` -/
def P14840650407564689156.Spec : Prop :=
  ∀ n, P14840650407564689156.a n = A028060 n

end A028060

/-! ## A028060.P10173598913955714274

`A028059(n)+A028091(n)-A028069(n)`
-/

namespace A028060.P10173598913955714274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028059 n + (A028091 n - A028069 n)

end

end A028060.P10173598913955714274

namespace A028060

/-- `A028059(n)+A028091(n)-A028069(n)` -/
def P10173598913955714274.Spec : Prop :=
  ∀ n, P10173598913955714274.a n = A028060 n

end A028060

/-! ## A028060.P13180520563141572192

`A028064(n)+A028069(n)-A028091(n)`
-/

namespace A028060.P13180520563141572192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028064 n + (A028069 n - A028091 n)

end

end A028060.P13180520563141572192

namespace A028060

/-- `A028064(n)+A028069(n)-A028091(n)` -/
def P13180520563141572192.Spec : Prop :=
  ∀ n, P13180520563141572192.a n = A028060 n

end A028060

/-! ## A028060.P10941301158898295460

`A028062(n)+A028069(n)-A028094(n)`
-/

namespace A028060.P10941301158898295460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028062 n + (A028069 n - A028094 n)

end

end A028060.P10941301158898295460

namespace A028060

/-- `A028062(n)+A028069(n)-A028094(n)` -/
def P10941301158898295460.Spec : Prop :=
  ∀ n, P10941301158898295460.a n = A028060 n

end A028060

/-!
# A028061: Expansion of 1/((1-3x)(1-5x)(1-7x)(1-10x)).

The programs for A028061, the canonical program `A028061.P12946801495120093741` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028061 has offset 0).

The definition of A028061 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A028061.P12946801495120093741

`2*A028029(n)-A028026(n)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028061

/-- `2*A028029(n)-A028026(n)` -/
def P12946801495120093741.Spec : Prop :=
  ∀ n, P12946801495120093741.a n = A028061 n

theorem P12946801495120093741.correct : P12946801495120093741.Spec := by
  intro n
  simp only [A028061]

end A028061

/-! ## A028061.P5979276206641523507

`A022454(n)+A022454(n)-A021604(n)`
-/

namespace A028061.P5979276206641523507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022454 n + (A022454 n - A021604 n)

end

end A028061.P5979276206641523507

namespace A028061

/-- `A022454(n)+A022454(n)-A021604(n)` -/
def P5979276206641523507.Spec : Prop :=
  ∀ n, P5979276206641523507.a n = A028061 n

end A028061

/-! ## A028061.P7237169940869274337

`A025934(n)+A025945(n)-A025931(n)`
-/

namespace A028061.P7237169940869274337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025934 n + (A025945 n - A025931 n)

end

end A028061.P7237169940869274337

namespace A028061

/-- `A025934(n)+A025945(n)-A025931(n)` -/
def P7237169940869274337.Spec : Prop :=
  ∀ n, P7237169940869274337.a n = A028061 n

end A028061

/-! ## A028061.P9595057334211653813

`2*A022454(n)-A021604(n)`
-/

namespace A028061.P9595057334211653813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022454 n - A021604 n

end

end A028061.P9595057334211653813

namespace A028061

/-- `2*A022454(n)-A021604(n)` -/
def P9595057334211653813.Spec : Prop :=
  ∀ n, P9595057334211653813.a n = A028061 n

end A028061

/-! ## A028061.P13950279864154583654

`(A028076(n)+A028056(n))/2`
-/

namespace A028061.P13950279864154583654
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028076 n + A028056 n : ℚ) / 2

end

end A028061.P13950279864154583654

namespace A028061

/-- `(A028076(n)+A028056(n))/2` -/
def P13950279864154583654.Spec : Prop :=
  ∀ n, P13950279864154583654.a n = (A028061 n : ℚ)

end A028061

/-! ## A028061.P3216232258071467938

`2*A028068(n)-A028093(n)`
-/

namespace A028061.P3216232258071467938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028068 n - A028093 n

end

end A028061.P3216232258071467938

namespace A028061

/-- `2*A028068(n)-A028093(n)` -/
def P3216232258071467938.Spec : Prop :=
  ∀ n, P3216232258071467938.a n = A028061 n

end A028061

/-! ## A028061.P15716325271251899062

`Δ[(A021604(n)-A021464(n))/2]`
-/

namespace A028061.P15716325271251899062
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021604 n - A021464 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028061.P15716325271251899062

namespace A028061

/-- `Δ[(A021604(n)-A021464(n))/2]` -/
def P15716325271251899062.Spec : Prop :=
  ∀ n, P15716325271251899062.a n = (A028061 n : ℚ)

end A028061

/-! ## A028061.P11644699442602340247

`(A019958(n+1)-A017999(n+1))/2`
-/

namespace A028061.P11644699442602340247
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A019958 (n + 1) - A017999 (n + 1) : ℚ) / 2

end

end A028061.P11644699442602340247

namespace A028061

/-- `(A019958(n+1)-A017999(n+1))/2` -/
def P11644699442602340247.Spec : Prop :=
  ∀ n, P11644699442602340247.a n = (A028061 n : ℚ)

end A028061

/-!
# A028062: Expansion of 1/((1-3x)(1-5x)(1-7x)(1-11x)).

The programs for A028062, the canonical program `A028062.P13222406792845821253` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028062 has offset 0).

The definition of A028062 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028062.P13222406792845821253

`(11^(n+3)-6*7^(n+3)+8*5^(n+3)-3^(n+4))/192`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028062

/-- `(11^(n+3)-6*7^(n+3)+8*5^(n+3)-3^(n+4))/192` -/
def P13222406792845821253.Spec : Prop :=
  ∀ n, P13222406792845821253.a n = (A028062 n : ℚ)

end A028062

/-! ## A028062.P17695673663606399107

`2*A022455(n)-A021614(n)`
-/

namespace A028062.P17695673663606399107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022455 n - A021614 n

end

end A028062.P17695673663606399107

namespace A028062

/-- `2*A022455(n)-A021614(n)` -/
def P17695673663606399107.Spec : Prop :=
  ∀ n, P17695673663606399107.a n = A028062 n

end A028062

/-! ## A028062.P17484382560208963543

`A021474(n)+A021614(n)-A021424(n)`
-/

namespace A028062.P17484382560208963543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021474 n + (A021614 n - A021424 n)

end

end A028062.P17484382560208963543

namespace A028062

/-- `A021474(n)+A021614(n)-A021424(n)` -/
def P17484382560208963543.Spec : Prop :=
  ∀ n, P17484382560208963543.a n = A028062 n

end A028062

/-! ## A028062.P14420071637797163352

`A028041(n)+(A028041(n)-A028030(n))/2`
-/

namespace A028062.P14420071637797163352
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028041 n : ℚ) + (A028041 n - A028030 n : ℚ) / 2

end

end A028062.P14420071637797163352

namespace A028062

/-- `A028041(n)+(A028041(n)-A028030(n))/2` -/
def P14420071637797163352.Spec : Prop :=
  ∀ n, P14420071637797163352.a n = (A028062 n : ℚ)

end A028062

/-! ## A028062.P16719461652171291929

`2*A028069(n)-A028094(n)`
-/

namespace A028062.P16719461652171291929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028069 n - A028094 n

end

end A028062.P16719461652171291929

namespace A028062

/-- `2*A028069(n)-A028094(n)` -/
def P16719461652171291929.Spec : Prop :=
  ∀ n, P16719461652171291929.a n = A028062 n

end A028062

/-! ## A028062.P920459652087359249

`A028060(n)+A028094(n)-A028069(n)`
-/

namespace A028062.P920459652087359249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028060 n + (A028094 n - A028069 n)

end

end A028062.P920459652087359249

namespace A028062

/-- `A028060(n)+A028094(n)-A028069(n)` -/
def P920459652087359249.Spec : Prop :=
  ∀ n, P920459652087359249.a n = A028062 n

end A028062

/-! ## A028062.P16144131307083628527

`A028064(n)+A028094(n)-A028091(n)`
-/

namespace A028062.P16144131307083628527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028064 n + (A028094 n - A028091 n)

end

end A028062.P16144131307083628527

namespace A028062

/-- `A028064(n)+A028094(n)-A028091(n)` -/
def P16144131307083628527.Spec : Prop :=
  ∀ n, P16144131307083628527.a n = A028062 n

end A028062

/-!
# A028063: Expansion of 1/((1-3*x)*(1-5*x)*(1-7*x)*(1-12*x)).

The programs for A028063, there is no canonical definition to state claims against.
-/

/-! ## A028063.P2670499071703178485

`2*A022456(n)-A021629(n)`
-/

namespace A028063.P2670499071703178485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022456 n - A021629 n

end

end A028063.P2670499071703178485

/-! ## A028063.P2785670904735216028

`2*A025936(n)-A025931(n)`
-/

namespace A028063.P2785670904735216028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025936 n - A025931 n

end

end A028063.P2785670904735216028

/-! ## A028063.P2571097241692938644

`(A028078(n)+A028058(n))/2`
-/

namespace A028063.P2571097241692938644
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028078 n + A028058 n : ℚ) / 2

end

end A028063.P2571097241692938644

/-! ## A028063.P7288807722425976181

`2*A028070(n)-A028095(n)`
-/

namespace A028063.P7288807722425976181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028070 n - A028095 n

end

end A028063.P7288807722425976181

/-! ## A028063.P4572178454686550441

`(A020341(n+1)-A018055(n+1))/2`
-/

namespace A028063.P4572178454686550441
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020341 (n + 1) - A018055 (n + 1) : ℚ) / 2

end

end A028063.P4572178454686550441

/-! ## A028063.P10286521613534255365

`A021629(n)+A022456(n)-A021484(n)`
-/

namespace A028063.P10286521613534255365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021629 n + (A022456 n - A021484 n)

end

end A028063.P10286521613534255365

/-!
# A028064: Expansion of 1/((1-3x)(1-5x)(1-8x)(1-9x)).

The programs for A028064, the canonical program `A028064.P15764219965257336039` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028064 has offset 0).

The definition of A028064 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028064.P11888194564065538857

`(5*9^(n+3)-8^(n+4)+5^(n+4)-2*3^(n+3))/120`
-/

namespace A028064.P11888194564065538857
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 9 ^ (n + 3) : ℤ) - (8 ^ (n + 4) : ℤ) + (5 ^ (n + 4) : ℤ) - (2 * 3 ^ (n + 3) : ℤ) : ℚ) / 120

end

end A028064.P11888194564065538857

namespace A028064

/-- `(5*9^(n+3)-8^(n+4)+5^(n+4)-2*3^(n+3))/120` -/
def P11888194564065538857.Spec : Prop :=
  ∀ n, P11888194564065538857.a n = (A028064 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11888194564065538857.correct : P11888194564065538857.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028064] [A028064.P11888194564065538857.a, A028064.P15764219965257336039.f1, A028064.P15764219965257336039.a] [A021434, A021434.P4015057971242735832.a, A021454, A021454.P13458891443214044424.a]

end A028064

/-! ## A028064.P15764219965257336039

`Δ[A021454(n)-A021434(n)]`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028064

/-- `Δ[A021454(n)-A021434(n)]` -/
def P15764219965257336039.Spec : Prop :=
  ∀ n, P15764219965257336039.a n = A028064 n

theorem P15764219965257336039.correct : P15764219965257336039.Spec := by
  intro n
  simp only [A028064]

end A028064

/-! ## A028064.P10700315539606159032

`2*A025948(n)-A025933(n)`
-/

namespace A028064.P10700315539606159032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025948 n - A025933 n

end

end A028064.P10700315539606159032

namespace A028064

/-- `2*A025948(n)-A025933(n)` -/
def P10700315539606159032.Spec : Prop :=
  ∀ n, P10700315539606159032.a n = A028064 n

end A028064

/-! ## A028064.P4815477738274622494

`2*A028060(n)-A028059(n)`
-/

namespace A028064.P4815477738274622494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028060 n - A028059 n

end

end A028064.P4815477738274622494

namespace A028064

/-- `2*A028060(n)-A028059(n)` -/
def P4815477738274622494.Spec : Prop :=
  ∀ n, P4815477738274622494.a n = A028064 n

end A028064

/-! ## A028064.P6889107575756702931

`A028054(n)+A028079(n)-A028055(n)`
-/

namespace A028064.P6889107575756702931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028054 n + (A028079 n - A028055 n)

end

end A028064.P6889107575756702931

namespace A028064

/-- `A028054(n)+A028079(n)-A028055(n)` -/
def P6889107575756702931.Spec : Prop :=
  ∀ n, P6889107575756702931.a n = A028064 n

end A028064

/-! ## A028064.P11030371426425021035

`2*A028065(n)-A028068(n)`
-/

namespace A028064.P11030371426425021035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028065 n - A028068 n

end

end A028064.P11030371426425021035

namespace A028064

/-- `2*A028065(n)-A028068(n)` -/
def P11030371426425021035.Spec : Prop :=
  ∀ n, P11030371426425021035.a n = A028064 n

end A028064

/-!
# A028065: Expansion of 1/((1-3x)(1-5x)(1-8x)(1-10x)).

The programs for A028065, the canonical program `A028065.P8386349304357331608` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028065 has offset 0).

The definition of A028065 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028065.P8386349304357331608

`(3*10^(n+3)-7*8^(n+3)+7*5^(n+3)-3^(n+4))/210`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028065

/-- `(3*10^(n+3)-7*8^(n+3)+7*5^(n+3)-3^(n+4))/210` -/
def P8386349304357331608.Spec : Prop :=
  ∀ n, P8386349304357331608.a n = (A028065 n : ℚ)

end A028065

/-! ## A028065.P4771496813689950522

`2*A025949(n)-A025934(n)`
-/

namespace A028065.P4771496813689950522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025949 n - A025934 n

end

end A028065.P4771496813689950522

namespace A028065

/-- `2*A025949(n)-A025934(n)` -/
def P4771496813689950522.Spec : Prop :=
  ∀ n, P4771496813689950522.a n = A028065 n

end A028065

/-! ## A028065.P15540475546477320036

`2*A028056(n)-A028054(n)`
-/

namespace A028065.P15540475546477320036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028056 n - A028054 n

end

end A028065.P15540475546477320036

namespace A028065

/-- `2*A028056(n)-A028054(n)` -/
def P15540475546477320036.Spec : Prop :=
  ∀ n, P15540475546477320036.a n = A028065 n

end A028065

/-! ## A028065.P14218216291443400087

`Δ[(A021644(n)-A021434(n))/5]`
-/

namespace A028065.P14218216291443400087
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021644 n - A021434 n : ℚ) / 5

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028065.P14218216291443400087

namespace A028065

/-- `Δ[(A021644(n)-A021434(n))/5]` -/
def P14218216291443400087.Spec : Prop :=
  ∀ n, P14218216291443400087.a n = (A028065 n : ℚ)

end A028065

/-! ## A028065.P4593561877176280987

`A025948(n)+A025952(n)-A025934(n)`
-/

namespace A028065.P4593561877176280987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025948 n + (A025952 n - A025934 n)

end

end A028065.P4593561877176280987

namespace A028065

/-- `A025948(n)+A025952(n)-A025934(n)` -/
def P4593561877176280987.Spec : Prop :=
  ∀ n, P4593561877176280987.a n = A028065 n

end A028065

/-! ## A028065.P12773649450968400576

`A025938(n)+A028080(n)-A025934(n)`
-/

namespace A028065.P12773649450968400576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025938 n + (A028080 n - A025934 n)

end

end A028065.P12773649450968400576

namespace A028065

/-- `A025938(n)+A028080(n)-A025934(n)` -/
def P12773649450968400576.Spec : Prop :=
  ∀ n, P12773649450968400576.a n = A028065 n

end A028065

/-!
# A028066: Expansion of 1/((1-3x)(1-5x)(1-8x)(1-11x)).

The programs for A028066, the canonical program `A028066.P5942038051149849148` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028066 has offset 0).

The definition of A028066 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028066.P5942038051149849148

`(5*11^(n+3)-2*8^(n+4)+4*5^(n+4)-3^(n+5))/720`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028066

/-- `(5*11^(n+3)-2*8^(n+4)+4*5^(n+4)-3^(n+5))/720` -/
def P5942038051149849148.Spec : Prop :=
  ∀ n, P5942038051149849148.a n = (A028066 n : ℚ)

end A028066

/-! ## A028066.P6200860249709504161

`A025935(n)+A025950(n)-A025932(n)`
-/

namespace A028066.P6200860249709504161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025935 n + (A025950 n - A025932 n)

end

end A028066.P6200860249709504161

namespace A028066

/-- `A025935(n)+A025950(n)-A025932(n)` -/
def P6200860249709504161.Spec : Prop :=
  ∀ n, P6200860249709504161.a n = A028066 n

end A028066

/-! ## A028066.P11523978850694208565

`2*A025950(n)-A025935(n)`
-/

namespace A028066.P11523978850694208565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025950 n - A025935 n

end

end A028066.P11523978850694208565

namespace A028066

/-- `2*A025950(n)-A025935(n)` -/
def P11523978850694208565.Spec : Prop :=
  ∀ n, P11523978850694208565.a n = A028066 n

end A028066

/-! ## A028066.P9247475212595337600

`2*A025950(n)-(2*A021154(n)-A021054(n))`
-/

namespace A028066.P9247475212595337600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025950 n - (2 * A021154 n - A021054 n)

end

end A028066.P9247475212595337600

namespace A028066

/-- `2*A025950(n)-(2*A021154(n)-A021054(n))` -/
def P9247475212595337600.Spec : Prop :=
  ∀ n, P9247475212595337600.a n = A028066 n

end A028066

/-! ## A028066.P8965543331930659302

`2*A025950(n)-(2*A025946(n)-A025995(n))`
-/

namespace A028066.P8965543331930659302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025950 n - (2 * A025946 n - A025995 n)

end

end A028066.P8965543331930659302

namespace A028066

/-- `2*A025950(n)-(2*A025946(n)-A025995(n))` -/
def P8965543331930659302.Spec : Prop :=
  ∀ n, P8965543331930659302.a n = A028066 n

end A028066

/-! ## A028066.P14440268006440748974

`2*A025950(n)-(2*A025963(n)-A028030(n))`
-/

namespace A028066.P14440268006440748974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025950 n - (2 * A025963 n - A028030 n)

end

end A028066.P14440268006440748974

namespace A028066

/-- `2*A025950(n)-(2*A025963(n)-A028030(n))` -/
def P14440268006440748974.Spec : Prop :=
  ∀ n, P14440268006440748974.a n = A028066 n

end A028066

/-!
# A028067: Expansion of 1/((1-3x)(1-5x)(1-8x)(1-12x)).

The programs for A028067, there is no canonical definition to state claims against.
-/

/-! ## A028067.P996948762223645778

`A018071(n)+5*a(n-1)` with `a(0)=1`
-/

namespace A028067.P996948762223645778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A018071 n + 5 * a (n - 1)

end

end A028067.P996948762223645778

/-! ## A028067.P13914737032788893554

`A017521(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A028067.P13914737032788893554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017521 n + 12 * a (n - 1)

end

end A028067.P13914737032788893554

/-! ## A028067.P17602460382174160549

`2*A025951(n)-A025936(n)`
-/

namespace A028067.P17602460382174160549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025951 n - A025936 n

end

end A028067.P17602460382174160549

/-! ## A028067.P5085223149391599893

`2*A028031(n)-A028027(n)`
-/

namespace A028067.P5085223149391599893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028031 n - A028027 n

end

end A028067.P5085223149391599893

/-! ## A028067.P14935992534380053180

`(A028072(n)+A028065(n))/2`
-/

namespace A028067.P14935992534380053180
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028072 n + A028065 n : ℚ) / 2

end

end A028067.P14935992534380053180

/-! ## A028067.P10786521400365368851

`(A028123(n)+A028046(n))/2`
-/

namespace A028067.P10786521400365368851
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028123 n + A028046 n : ℚ) / 2

end

end A028067.P10786521400365368851

/-! ## A028067.P18306840151247999848

`A021484(n)+A021674(n)-A021434(n)`
-/

namespace A028067.P18306840151247999848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021484 n + (A021674 n - A021434 n)

end

end A028067.P18306840151247999848

/-! ## A028067.P12804764411614128632

`A025949(n)+A025956(n)-A025936(n)`
-/

namespace A028067.P12804764411614128632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025949 n + (A025956 n - A025936 n)

end

end A028067.P12804764411614128632

/-!
# A028068: Expansion of 1/((1-3x)(1-5x)(1-9x)(1-10x)).

The programs for A028068, there is no canonical definition to state claims against.
-/

/-! ## A028068.P15791685657456276516

`A020494(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A028068.P15791685657456276516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A020494 n + 3 * a (n - 1)

end

end A028068.P15791685657456276516

/-! ## A028068.P5207978065424499480

`Δ[A021464(n)-A021454(n)]`
-/

namespace A028068.P5207978065424499480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021464 n - A021454 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028068.P5207978065424499480

/-! ## A028068.P5233727368238188981

`2*A028065(n)-A028064(n)`
-/

namespace A028068.P5233727368238188981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028065 n - A028064 n

end

end A028068.P5233727368238188981

/-! ## A028068.P1676442686476828272

`(A028093(n)+A028061(n))/2`
-/

namespace A028068.P1676442686476828272
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028093 n + A028061 n : ℚ) / 2

end

end A028068.P1676442686476828272

/-! ## A028068.P10957936105063048935

`A028055(n)+A028083(n)-A028056(n)`
-/

namespace A028068.P10957936105063048935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028055 n + (A028083 n - A028056 n)

end

end A028068.P10957936105063048935

/-! ## A028068.P17176541020915807553

`2*A028069(n)-A028071(n)`
-/

namespace A028068.P17176541020915807553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028069 n - A028071 n

end

end A028068.P17176541020915807553

/-!
# A028069: Expansion of 1/((1-3x)(1-5x)(1-9x)(1-11x)).

The programs for A028069, the canonical program `A028069.P14645588829537545698` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028069 has offset 0).

The definition of A028069 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028069.P14645588829537545698

`(11^(n+3)-2*9^(n+3)+2*5^(n+3)-3^(n+3))/96`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028069

/-- `(11^(n+3)-2*9^(n+3)+2*5^(n+3)-3^(n+3))/96` -/
def P14645588829537545698.Spec : Prop :=
  ∀ n, P14645588829537545698.a n = (A028069 n : ℚ)

end A028069

/-! ## A028069.P5702034615850510347

`2*A021694(n)-A021474(n)`
-/

namespace A028069.P5702034615850510347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021694 n - A021474 n

end

end A028069.P5702034615850510347

namespace A028069

/-- `2*A021694(n)-A021474(n)` -/
def P5702034615850510347.Spec : Prop :=
  ∀ n, P5702034615850510347.a n = A028069 n

end A028069

/-! ## A028069.P6753055359194980577

`2*A028062(n)-A028060(n)`
-/

namespace A028069.P6753055359194980577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028062 n - A028060 n

end

end A028069.P6753055359194980577

namespace A028069

/-- `2*A028062(n)-A028060(n)` -/
def P6753055359194980577.Spec : Prop :=
  ∀ n, P6753055359194980577.a n = A028069 n

end A028069

/-! ## A028069.P5614741466942116669

`A021474(n)+A023540(n)-A021454(n)`
-/

namespace A028069.P5614741466942116669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021474 n + (A023540 n - A021454 n)

end

end A028069.P5614741466942116669

namespace A028069

/-- `A021474(n)+A023540(n)-A021454(n)` -/
def P5614741466942116669.Spec : Prop :=
  ∀ n, P5614741466942116669.a n = A028069 n

end A028069

/-! ## A028069.P5376364540277974146

`A028057(n)+A028077(n)-A028060(n)`
-/

namespace A028069.P5376364540277974146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028057 n + (A028077 n - A028060 n)

end

end A028069.P5376364540277974146

namespace A028069

/-- `A028057(n)+A028077(n)-A028060(n)` -/
def P5376364540277974146.Spec : Prop :=
  ∀ n, P5376364540277974146.a n = A028069 n

end A028069

/-! ## A028069.P10725611500844131190

`A028060(n)+A028091(n)-A028064(n)`
-/

namespace A028069.P10725611500844131190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028060 n + (A028091 n - A028064 n)

end

end A028069.P10725611500844131190

namespace A028069

/-- `A028060(n)+A028091(n)-A028064(n)` -/
def P10725611500844131190.Spec : Prop :=
  ∀ n, P10725611500844131190.a n = A028069 n

end A028069

/-! ## A028069.P9996034376366097647

`A028062(n)+(A028091(n)-A028064(n))/2`
-/

namespace A028069.P9996034376366097647
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028062 n : ℚ) + (A028091 n - A028064 n : ℚ) / 2

end

end A028069.P9996034376366097647

namespace A028069

/-- `A028062(n)+(A028091(n)-A028064(n))/2` -/
def P9996034376366097647.Spec : Prop :=
  ∀ n, P9996034376366097647.a n = (A028069 n : ℚ)

end A028069

/-!
# A028070: Expansion of 1/((1-3x)(1-5x)(1-9x)(1-12x)).

The programs for A028070, there is no canonical definition to state claims against.
-/

/-! ## A028070.P4100162156606549302

`2*A021704(n)-A021484(n)`
-/

namespace A028070.P4100162156606549302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021704 n - A021484 n

end

end A028070.P4100162156606549302

/-! ## A028070.P4179819187292228890

`2*A028058(n)-A028055(n)`
-/

namespace A028070.P4179819187292228890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028058 n - A028055 n

end

end A028070.P4179819187292228890

/-! ## A028070.P1780424474235586796

`(A028176(n)+A028058(n))/2`
-/

namespace A028070.P1780424474235586796
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028176 n + A028058 n : ℚ) / 2

end

end A028070.P1780424474235586796

/-! ## A028070.P7994346821678886684

`A025936(n)+A025954(n)-A025933(n)`
-/

namespace A028070.P7994346821678886684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025936 n + (A025954 n - A025933 n)

end

end A028070.P7994346821678886684

/-! ## A028070.P8280029342019206945

`A028055(n)-(A028058(n)-A028176(n))`
-/

namespace A028070.P8280029342019206945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028055 n - (A028058 n - A028176 n)

end

end A028070.P8280029342019206945

/-!
# A028071: Expansion of 1/((1-3x)(1-5x)(1-10x)(1-11x)).

The programs for A028071, there is no canonical definition to state claims against.
-/

/-! ## A028071.P9886337301991863930

`A017917(n)+10*a(n-1)` with `a(0)=1`
-/

namespace A028071.P9886337301991863930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017917 n + 10 * a (n - 1)

end

end A028071.P9886337301991863930

/-! ## A028071.P12724025797429404277

`Δ[A021474(n)-A021464(n)]`
-/

namespace A028071.P12724025797429404277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021474 n - A021464 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028071.P12724025797429404277

/-! ## A028071.P13481943570424362340

`2*A028069(n)-A028068(n)`
-/

namespace A028071.P13481943570424362340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028069 n - A028068 n

end

end A028071.P13481943570424362340

/-! ## A028071.P2431156139678376328

`(A028127(n)+A028050(n))/2`
-/

namespace A028071.P2431156139678376328
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028127 n + A028050 n : ℚ) / 2

end

end A028071.P2431156139678376328

/-! ## A028071.P13490697866287288167

`A028062(n)+A028094(n)-A028068(n)`
-/

namespace A028071.P13490697866287288167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028062 n + (A028094 n - A028068 n)

end

end A028071.P13490697866287288167

/-! ## A028071.P3829998327940648

`2*A028072(n)-A028073(n)`
-/

namespace A028071.P3829998327940648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028072 n - A028073 n

end

end A028071.P3829998327940648

/-!
# A028072: Expansion of 1/((1-3x)(1-5x)(1-10x)(1-12x)).

The programs for A028072, there is no canonical definition to state claims against.
-/

/-! ## A028072.P14101132989154281377

`A020568(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A028072.P14101132989154281377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A020568 n + 3 * a (n - 1)

end

end A028072.P14101132989154281377

/-! ## A028072.P8552992347455168051

`2*A028067(n)-A028065(n)`
-/

namespace A028072.P8552992347455168051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028067 n - A028065 n

end

end A028072.P8552992347455168051

/-! ## A028072.P2259185122782088361

`(A028073(n)+A028071(n))/2`
-/

namespace A028072.P2259185122782088361
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028073 n + A028071 n : ℚ) / 2

end

end A028072.P2259185122782088361

/-! ## A028072.P1217721174996346078

`(A028128(n)+A028051(n))/2`
-/

namespace A028072.P1217721174996346078
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028128 n + A028051 n : ℚ) / 2

end

end A028072.P1217721174996346078

/-! ## A028072.P8082008643379434973

`A028046(n)+A028123(n)-A028065(n)`
-/

namespace A028072.P8082008643379434973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028046 n + (A028123 n - A028065 n)

end

end A028072.P8082008643379434973

/-! ## A028072.P11198235039027662672

`A028046(n)+(A028128(n)+A028121(n))/2-A028065(n)`
-/

namespace A028072.P11198235039027662672
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028046 n : ℚ) + ((A028128 n + A028121 n : ℚ) / 2 - (A028065 n : ℚ))

end

end A028072.P11198235039027662672

/-! ## A028072.P5450143602807983322

`Δ[(A021724(n)-A021464(n))/7]`
-/

namespace A028072.P5450143602807983322
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021724 n - A021464 n : ℚ) / 7

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028072.P5450143602807983322

/-!
# A028073: Expansion of 1/((1-3x)(1-5x)(1-11x)(1-12x)).

The programs for A028073, there is no canonical definition to state claims against.
-/

/-! ## A028073.P13055256718431792507

`A020569(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A028073.P13055256718431792507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A020569 n + 3 * a (n - 1)

end

end A028073.P13055256718431792507

/-! ## A028073.P462271459630734618

`Δ[A021484(n)-A021474(n)]`
-/

namespace A028073.P462271459630734618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021484 n - A021474 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028073.P462271459630734618

/-! ## A028073.P1407730964542254439

`2*A028072(n)-A028071(n)`
-/

namespace A028073.P1407730964542254439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028072 n - A028071 n

end

end A028073.P1407730964542254439

/-! ## A028073.P16524322883963336554

`A017918(1+n)-A017917(n+1)`
-/

namespace A028073.P16524322883963336554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017918 (1 + n) - A017917 (n + 1)

end

end A028073.P16524322883963336554

/-! ## A028073.P14219248933069801632

`A028057(n)+A028088(n)-A028058(n)`
-/

namespace A028073.P14219248933069801632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028057 n + (A028088 n - A028058 n)

end

end A028073.P14219248933069801632

/-! ## A028073.P14151664666410840906

`A028051(n)+A028128(n)-A028071(n)`
-/

namespace A028073.P14151664666410840906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028051 n + (A028128 n - A028071 n)

end

end A028073.P14151664666410840906

/-!
# A028074: Expansion of 1/((1-3x)(1-6x)(1-7x)(1-8x)).

The programs for A028074, the canonical program `A028074.P14844996470918156288` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028074 has offset 0).

The definition of A028074 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028074.P14642307180855068707

`(6*8^(n+3)-15*7^(n+3)+10*6^(n+3)-3^(n+3))/60`
-/

namespace A028074.P14642307180855068707
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((6 * 8 ^ (n + 3) : ℤ) - (15 * 7 ^ (n + 3) : ℤ) + (10 * 6 ^ (n + 3) : ℤ) - (3 ^ (n + 3) : ℤ) : ℚ) / 60

end

end A028074.P14642307180855068707

namespace A028074

/-- `(6*8^(n+3)-15*7^(n+3)+10*6^(n+3)-3^(n+3))/60` -/
def P14642307180855068707.Spec : Prop :=
  ∀ n, P14642307180855068707.a n = (A028074 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14642307180855068707.correct : P14642307180855068707.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028074] [A028074.P14642307180855068707.a, A028074.P14844996470918156288.f1, A028074.P14844996470918156288.a] [A021494, A021494.P11943266353281723206.a, A021503, A021503.P17777882166042042487.a]

end A028074

/-! ## A028074.P14844996470918156288

`Δ[A021503(n)-A021494(n)]`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028074

/-- `Δ[A021503(n)-A021494(n)]` -/
def P14844996470918156288.Spec : Prop :=
  ∀ n, P14844996470918156288.a n = A028074 n

theorem P14844996470918156288.correct : P14844996470918156288.Spec := by
  intro n
  simp only [A028074]

end A028074

/-! ## A028074.P7812863292299819970

`Δ[A021544(n)-A021503(n)]`
-/

namespace A028074.P7812863292299819970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021544 n - A021503 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028074.P7812863292299819970

namespace A028074

/-- `Δ[A021544(n)-A021503(n)]` -/
def P7812863292299819970.Spec : Prop :=
  ∀ n, P7812863292299819970.a n = A028074 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7812863292299819970.correct : P7812863292299819970.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028074] [A028074.P7812863292299819970.f1, A028074.P7812863292299819970.a, A028074.P14844996470918156288.f1, A028074.P14844996470918156288.a] [A021494, A021494.P11943266353281723206.a, A021503, A021503.P17777882166042042487.a, A021544, A021544.P1947391946574971869.a]

end A028074

/-! ## A028074.P10846929772442682107

`2*A028038(n)-A028032(n)`
-/

namespace A028074.P10846929772442682107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028038 n - A028032 n

end

end A028074.P10846929772442682107

namespace A028074

/-- `2*A028038(n)-A028032(n)` -/
def P10846929772442682107.Spec : Prop :=
  ∀ n, P10846929772442682107.a n = A028074 n

end A028074

/-! ## A028074.P14527444811376074715

`2*A028059(n)-A028054(n)`
-/

namespace A028074.P14527444811376074715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028059 n - A028054 n

end

end A028074.P14527444811376074715

namespace A028074

/-- `2*A028059(n)-A028054(n)` -/
def P14527444811376074715.Spec : Prop :=
  ∀ n, P14527444811376074715.a n = A028074 n

end A028074

/-! ## A028074.P18028980721591686926

`A017932(n+1)-A017931(n+1)`
-/

namespace A028074.P18028980721591686926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017932 (n + 1) - A017931 (n + 1)

end

end A028074.P18028980721591686926

namespace A028074

/-- `A017932(n+1)-A017931(n+1)` -/
def P18028980721591686926.Spec : Prop :=
  ∀ n, P18028980721591686926.a n = A028074 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18028980721591686926.correct : P18028980721591686926.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028074] [A028074.P18028980721591686926.a, A028074.P14844996470918156288.f1, A028074.P14844996470918156288.a] [A017931, A017931.P12225333675931654244.a, A017932, A017932.P18289871446614495736.a, A021494, A021494.P11943266353281723206.a, A021503, A021503.P17777882166042042487.a]

end A028074

/-! ## A028074.P7423948643472639632

`2*A028075(n)-A028079(n)`
-/

namespace A028074.P7423948643472639632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028075 n - A028079 n

end

end A028074.P7423948643472639632

namespace A028074

/-- `2*A028075(n)-A028079(n)` -/
def P7423948643472639632.Spec : Prop :=
  ∀ n, P7423948643472639632.a n = A028074 n

end A028074

/-! ## A028074.P6494308681356558728

`2*A028076(n)-A028090(n)`
-/

namespace A028074.P6494308681356558728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028076 n - A028090 n

end

end A028074.P6494308681356558728

namespace A028074

/-- `2*A028076(n)-A028090(n)` -/
def P6494308681356558728.Spec : Prop :=
  ∀ n, P6494308681356558728.a n = A028074 n

end A028074

/-!
# A028075: Expansion of 1/((1-3x)(1-6x)(1-7x)(1-9x)).

The programs for A028075, the canonical program `A028075.P13545600729028913883` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028075 has offset 0).

The definition of A028075 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028075.P15754860589753895336

`(2*9^(n+3)-9*7^(n+3)+8*6^(n+3)-3^(n+3))/72`
-/

namespace A028075.P15754860589753895336
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * 9 ^ (n + 3) : ℤ) - (9 * 7 ^ (n + 3) : ℤ) + (8 * 6 ^ (n + 3) : ℤ) - (3 ^ (n + 3) : ℤ) : ℚ) / 72

end

end A028075.P15754860589753895336

namespace A028075

/-- `(2*9^(n+3)-9*7^(n+3)+8*6^(n+3)-3^(n+3))/72` -/
def P15754860589753895336.Spec : Prop :=
  ∀ n, P15754860589753895336.a n = (A028075 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15754860589753895336.correct : P15754860589753895336.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028075] [A028075.P15754860589753895336.a, A028075.P13545600729028913883.f1, A028075.P13545600729028913883.a] [A021504, A021504.P15521397290571296023.a, A021594, A021594.P12796524301981661009.a]

end A028075

/-! ## A028075.P13928191517829365707

`2*A028055(n)-A028053(n)`
-/

namespace A028075.P13928191517829365707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028055 n - A028053 n

end

end A028075.P13928191517829365707

namespace A028075

/-- `2*A028055(n)-A028053(n)` -/
def P13928191517829365707.Spec : Prop :=
  ∀ n, P13928191517829365707.a n = A028075 n

end A028075

/-! ## A028075.P4676459881275185735

`2*A028060(n)-A028055(n)`
-/

namespace A028075.P4676459881275185735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028060 n - A028055 n

end

end A028075.P4676459881275185735

namespace A028075

/-- `2*A028060(n)-A028055(n)` -/
def P4676459881275185735.Spec : Prop :=
  ∀ n, P4676459881275185735.a n = A028075 n

end A028075

/-! ## A028075.P13545600729028913883

`Δ[A021594(n)-A021504(n)]`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028075

/-- `Δ[A021594(n)-A021504(n)]` -/
def P13545600729028913883.Spec : Prop :=
  ∀ n, P13545600729028913883.a n = A028075 n

theorem P13545600729028913883.correct : P13545600729028913883.Spec := by
  intro n
  simp only [A028075]

end A028075

/-! ## A028075.P17446141373481559737

`2*A028079(n)-A028089(n)`
-/

namespace A028075.P17446141373481559737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028079 n - A028089 n

end

end A028075.P17446141373481559737

namespace A028075

/-- `2*A028079(n)-A028089(n)` -/
def P17446141373481559737.Spec : Prop :=
  ∀ n, P17446141373481559737.a n = A028075 n

end A028075

/-! ## A028075.P15460198691138189721

`A028074(n)+A028089(n)-A028079(n)`
-/

namespace A028075.P15460198691138189721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028074 n + (A028089 n - A028079 n)

end

end A028075.P15460198691138189721

namespace A028075

/-- `A028074(n)+A028089(n)-A028079(n)` -/
def P15460198691138189721.Spec : Prop :=
  ∀ n, P15460198691138189721.a n = A028075 n

end A028075

/-! ## A028075.P13772810680025505243

`2*A028078(n)-A028095(n)`
-/

namespace A028075.P13772810680025505243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028078 n - A028095 n

end

end A028075.P13772810680025505243

namespace A028075

/-- `2*A028078(n)-A028095(n)` -/
def P13772810680025505243.Spec : Prop :=
  ∀ n, P13772810680025505243.a n = A028075 n

end A028075

/-!
# A028076: Expansion of 1/((1-3x)(1-6x)(1-7x)(1-10x)).

The programs for A028076, the canonical program `A028076.P14631589160093239606` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028076 has offset 0).

The definition of A028076 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028076.P5201439453501136997

`(10^(n+3)-7^(n+4)+7*6^(n+3)-3^(n+3))/84`
-/

namespace A028076.P5201439453501136997
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 ^ (n + 3) : ℤ) - (7 ^ (n + 4) : ℤ) + (7 * 6 ^ (n + 3) : ℤ) - (3 ^ (n + 3) : ℤ) : ℚ) / 84

end

end A028076.P5201439453501136997

namespace A028076

/-- `(10^(n+3)-7^(n+4)+7*6^(n+3)-3^(n+3))/84` -/
def P5201439453501136997.Spec : Prop :=
  ∀ n, P5201439453501136997.a n = (A028076 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5201439453501136997.correct : P5201439453501136997.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028076] [A028076.P5201439453501136997.a, A028076.P14631589160093239606.f1, A028076.P14631589160093239606.a] [A021514, A021514.P17346643647973288659.a, A021604, A021604.P1159854803239867497.a]

end A028076

/-! ## A028076.P14631589160093239606

`Δ[A021604(n)-A021514(n)]`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028076

/-- `Δ[A021604(n)-A021514(n)]` -/
def P14631589160093239606.Spec : Prop :=
  ∀ n, P14631589160093239606.a n = A028076 n

theorem P14631589160093239606.correct : P14631589160093239606.Spec := by
  intro n
  simp only [A028076]

end A028076

/-! ## A028076.P788297291048813807

`2*A025945(n)-A025937(n)`
-/

namespace A028076.P788297291048813807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025945 n - A025937 n

end

end A028076.P788297291048813807

namespace A028076

/-- `2*A025945(n)-A025937(n)` -/
def P788297291048813807.Spec : Prop :=
  ∀ n, P788297291048813807.a n = A028076 n

end A028076

/-! ## A028076.P15741911845590242706

`2*A028035(n)-A028032(n)`
-/

namespace A028076.P15741911845590242706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028035 n - A028032 n

end

end A028076.P15741911845590242706

namespace A028076

/-- `2*A028035(n)-A028032(n)` -/
def P15741911845590242706.Spec : Prop :=
  ∀ n, P15741911845590242706.a n = A028076 n

end A028076

/-! ## A028076.P4642730416614986889

`2*A028080(n)-A028090(n)`
-/

namespace A028076.P4642730416614986889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028080 n - A028090 n

end

end A028076.P4642730416614986889

namespace A028076

/-- `2*A028080(n)-A028090(n)` -/
def P4642730416614986889.Spec : Prop :=
  ∀ n, P4642730416614986889.a n = A028076 n

end A028076

/-! ## A028076.P4120337405432053342

`A000007(n)+(2*A028080(n))%A028090(n)`
-/

namespace A028076.P4120337405432053342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + Int.tmod (2 * A028080 n) (A028090 n)

end

end A028076.P4120337405432053342

namespace A028076

/-- `A000007(n)+(2*A028080(n))%A028090(n)` -/
def P4120337405432053342.Spec : Prop :=
  ∀ n, P4120337405432053342.a n = A028076 n

end A028076

/-! ## A028076.P8598380064792941585

`A028077(n)+A028086(n)-A028096(n)`
-/

namespace A028076.P8598380064792941585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028077 n + (A028086 n - A028096 n)

end

end A028076.P8598380064792941585

namespace A028076

/-- `A028077(n)+A028086(n)-A028096(n)` -/
def P8598380064792941585.Spec : Prop :=
  ∀ n, P8598380064792941585.a n = A028076 n

end A028076

/-!
# A028077: Expansion of 1/((1-3x)(1-6x)(1-7x)(1-11x)).

The programs for A028077, there is no canonical definition to state claims against.
-/

/-! ## A028077.P1864968233790588879

`A020573(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A028077.P1864968233790588879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A020573 n + 3 * a (n - 1)

end

end A028077.P1864968233790588879

/-! ## A028077.P2017916147683117190

`2*A021614(n)-A021494(n)`
-/

namespace A028077.P2017916147683117190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021614 n - A021494 n

end

end A028077.P2017916147683117190

/-! ## A028077.P10367202458368149407

`A025941(n)+A025946(n)-A025937(n)`
-/

namespace A028077.P10367202458368149407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025941 n + (A025946 n - A025937 n)

end

end A028077.P10367202458368149407

/-! ## A028077.P14512834721849709136

`A028062(n)+A028062(n)-A028057(n)`
-/

namespace A028077.P14512834721849709136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028062 n + (A028062 n - A028057 n)

end

end A028077.P14512834721849709136

/-! ## A028077.P4377024617312227957

`A028057(n)-(A028053(n)-A028057(n))/2`
-/

namespace A028077.P4377024617312227957
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028057 n : ℚ) - (A028053 n - A028057 n : ℚ) / 2

end

end A028077.P4377024617312227957

/-! ## A028077.P2938505096044440882

`2*A028062(n)-A028057(n)`
-/

namespace A028077.P2938505096044440882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028062 n - A028057 n

end

end A028077.P2938505096044440882

/-! ## A028077.P8232823735616092114

`(A028084(n)+A028075(n))/2`
-/

namespace A028077.P8232823735616092114
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028084 n + A028075 n : ℚ) / 2

end

end A028077.P8232823735616092114

/-! ## A028077.P6086960609569493358

`2*A028081(n)-A028091(n)`
-/

namespace A028077.P6086960609569493358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028081 n - A028091 n

end

end A028077.P6086960609569493358

/-! ## A028077.P7639732281053103940

`A028060(n)+A028069(n)-A028057(n)`
-/

namespace A028077.P7639732281053103940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028060 n + (A028069 n - A028057 n)

end

end A028077.P7639732281053103940

/-!
# A028078: Expansion of 1/((1-3*x)*(1-6*x)*(1-7*x)*(1-12*x)).

The programs for A028078, there is no canonical definition to state claims against.
-/

/-! ## A028078.P6088677635775258654

`Δ[A021629(n)-A021534(n)]`
-/

namespace A028078.P6088677635775258654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021629 n - A021534 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028078.P6088677635775258654

/-! ## A028078.P5785711259712813549

`2*A025942(n)-A025937(n)`
-/

namespace A028078.P5785711259712813549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025942 n - A025937 n

end

end A028078.P5785711259712813549

/-! ## A028078.P9871397503380398320

`2*A028063(n)-A028058(n)`
-/

namespace A028078.P9871397503380398320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028063 n - A028058 n

end

end A028078.P9871397503380398320

/-! ## A028078.P15952416775542558653

`(A028095(n)+A028075(n))/2`
-/

namespace A028078.P15952416775542558653
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028095 n + A028075 n : ℚ) / 2

end

end A028078.P15952416775542558653

/-! ## A028078.P10019524443630157186

`2*A028082(n)-A028092(n)`
-/

namespace A028078.P10019524443630157186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028082 n - A028092 n

end

end A028078.P10019524443630157186

/-! ## A028078.P2050511878747562025

`A021534(n)+A021629(n)-A021494(n)`
-/

namespace A028078.P2050511878747562025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021534 n + (A021629 n - A021494 n)

end

end A028078.P2050511878747562025

/-! ## A028078.P14787225915758010546

`A028080(n)+A028087(n)-A028092(n)`
-/

namespace A028078.P14787225915758010546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028080 n + (A028087 n - A028092 n)

end

end A028078.P14787225915758010546

/-!
# A028079: Expansion of 1/((1-3x)(1-6x)(1-8x)(1-9x)).

The programs for A028079, the canonical program `A028079.P14784621580717572248` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028079 has offset 0).

The definition of A028079 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028079.P17034925631279124755

`(5*9^(n+3)-9*8^(n+3)+5*6^(n+3)-3^(n+3))/90`
-/

namespace A028079.P17034925631279124755
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 9 ^ (n + 3) : ℤ) - (9 * 8 ^ (n + 3) : ℤ) + (5 * 6 ^ (n + 3) : ℤ) - (3 ^ (n + 3) : ℤ) : ℚ) / 90

end

end A028079.P17034925631279124755

namespace A028079

/-- `(5*9^(n+3)-9*8^(n+3)+5*6^(n+3)-3^(n+3))/90` -/
def P17034925631279124755.Spec : Prop :=
  ∀ n, P17034925631279124755.a n = (A028079 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17034925631279124755.correct : P17034925631279124755.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028079] [A028079.P17034925631279124755.a, A028079.P14784621580717572248.a] [A017933, A017933.P12837446611480350974.a]

end A028079

/-! ## A028079.P920859132693302016

`A020579(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A028079.P920859132693302016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A020579 n + 3 * a (n - 1)

end

end A028079.P920859132693302016

namespace A028079

/-- `A020579(n)+3*a(n-1)` -/
def P920859132693302016.Spec : Prop :=
  ∀ n, P920859132693302016.a n = A028079 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P920859132693302016.correct : P920859132693302016.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028079] [A028079.P920859132693302016.a, A028079.P14784621580717572248.a] [A017933, A017933.P12837446611480350974.a, A020579, A020579.P4202147418402487725.a]

end A028079

/-! ## A028079.P14784621580717572248

`A017933(n)+8*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028079

/-- `A017933(n)+8*a(n-1)` -/
def P14784621580717572248.Spec : Prop :=
  ∀ n, P14784621580717572248.a n = A028079 n

theorem P14784621580717572248.correct : P14784621580717572248.Spec := by
  intro n
  simp only [A028079]

end A028079

/-! ## A028079.P12323282629834043655

`Δ[A021504(n)-A021503(n)]`
-/

namespace A028079.P12323282629834043655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021504 n - A021503 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028079.P12323282629834043655

namespace A028079

/-- `Δ[A021504(n)-A021503(n)]` -/
def P12323282629834043655.Spec : Prop :=
  ∀ n, P12323282629834043655.a n = A028079 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12323282629834043655.correct : P12323282629834043655.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028079] [A028079.P12323282629834043655.f1, A028079.P12323282629834043655.a, A028079.P14784621580717572248.a] [A017933, A017933.P12837446611480350974.a, A021503, A021503.P17777882166042042487.a, A021504, A021504.P15521397290571296023.a]

end A028079

/-! ## A028079.P14148399117830644302

`2*A028043(n)-A028034(n)`
-/

namespace A028079.P14148399117830644302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028043 n - A028034 n

end

end A028079.P14148399117830644302

namespace A028079

/-- `2*A028043(n)-A028034(n)` -/
def P14148399117830644302.Spec : Prop :=
  ∀ n, P14148399117830644302.a n = A028079 n

end A028079

/-! ## A028079.P13528075223811875442

`2*A028075(n)-A028074(n)`
-/

namespace A028079.P13528075223811875442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028075 n - A028074 n

end

end A028079.P13528075223811875442

namespace A028079

/-- `2*A028075(n)-A028074(n)` -/
def P13528075223811875442.Spec : Prop :=
  ∀ n, P13528075223811875442.a n = A028079 n

end A028079

/-! ## A028079.P8728436291100659405

`A028074(n)+A028089(n)-A028075(n)`
-/

namespace A028079.P8728436291100659405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028074 n + (A028089 n - A028075 n)

end

end A028079.P8728436291100659405

namespace A028079

/-- `A028074(n)+A028089(n)-A028075(n)` -/
def P8728436291100659405.Spec : Prop :=
  ∀ n, P8728436291100659405.a n = A028079 n

end A028079

/-! ## A028079.P1689389074302987682

`2*A028080(n)-A028083(n)`
-/

namespace A028079.P1689389074302987682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028080 n - A028083 n

end

end A028079.P1689389074302987682

namespace A028079

/-- `2*A028080(n)-A028083(n)` -/
def P1689389074302987682.Spec : Prop :=
  ∀ n, P1689389074302987682.a n = A028079 n

end A028079

/-!
# A028080: Expansion of 1/((1-3x)(1-6x)(1-8x)(1-10x)).

The programs for A028080, there is no canonical definition to state claims against.
-/

/-! ## A028080.P12064389686919857963

`A018069(n)+6*a(n-1)` with `a(0)=1`
-/

namespace A028080.P12064389686919857963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A018069 n + 6 * a (n - 1)

end

end A028080.P12064389686919857963

/-! ## A028080.P12999883057927110983

`2*A025949(n)-A025938(n)`
-/

namespace A028080.P12999883057927110983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025949 n - A025938 n

end

end A028080.P12999883057927110983

/-! ## A028080.P5729867884746387397

`2*A028044(n)-A028035(n)`
-/

namespace A028080.P5729867884746387397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028044 n - A028035 n

end

end A028080.P5729867884746387397

/-! ## A028080.P12625959792902373595

`(A028083(n)+A028079(n))/2`
-/

namespace A028080.P12625959792902373595
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028083 n + A028079 n : ℚ) / 2

end

end A028080.P12625959792902373595

/-! ## A028080.P11363932505918618135

`(A028090(n)+A028076(n))/2`
-/

namespace A028080.P11363932505918618135
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028090 n + A028076 n : ℚ) / 2

end

end A028080.P11363932505918618135

/-! ## A028080.P12978472773975998636

`(A017952(n+1)-A017932(n+1))/2`
-/

namespace A028080.P12978472773975998636
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A017952 (n + 1) - A017932 (n + 1) : ℚ) / 2

end

end A028080.P12978472773975998636

/-! ## A028080.P2488226460883080168

`A025948(n)+A025952(n)-A025938(n)`
-/

namespace A028080.P2488226460883080168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025948 n + (A025952 n - A025938 n)

end

end A028080.P2488226460883080168

/-! ## A028080.P11354429871632667267

`A028035(n)+A028044(n)-A028033(n)`
-/

namespace A028080.P11354429871632667267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028035 n + (A028044 n - A028033 n)

end

end A028080.P11354429871632667267

/-! ## A028080.P16505924259246485258

`2*A028082(n)-A028087(n)`
-/

namespace A028080.P16505924259246485258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028082 n - A028087 n

end

end A028080.P16505924259246485258

/-!
# A028081: Expansion of 1/((1-3x)(1-6x)(1-8x)(1-11x)).

The programs for A028081, the canonical program `A028081.P11603561400217027443` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028081 has offset 0).

The definition of A028081 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028081.P3928408445716120454

`(11^(n+3)-4*8^(n+3)+4*6^(n+3)-3^(n+3))/120`
-/

namespace A028081.P3928408445716120454
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((11 ^ (n + 3) : ℤ) - (4 * 8 ^ (n + 3) : ℤ) + (4 * 6 ^ (n + 3) : ℤ) - (3 ^ (n + 3) : ℤ) : ℚ) / 120

end

end A028081.P3928408445716120454

namespace A028081

/-- `(11^(n+3)-4*8^(n+3)+4*6^(n+3)-3^(n+3))/120` -/
def P3928408445716120454.Spec : Prop :=
  ∀ n, P3928408445716120454.a n = (A028081 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3928408445716120454.correct : P3928408445716120454.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028081] [A028081.P3928408445716120454.a, A028081.P11603561400217027443.a] [A020593, A020593.P1088088373368363657.a]

end A028081

/-! ## A028081.P11603561400217027443

`A020593(n)+3*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028081

/-- `A020593(n)+3*a(n-1)` -/
def P11603561400217027443.Spec : Prop :=
  ∀ n, P11603561400217027443.a n = A028081 n

theorem P11603561400217027443.correct : P11603561400217027443.Spec := by
  intro n
  simp only [A028081]

end A028081

/-! ## A028081.P7909451864258762331

`2*A021664(n)-A021503(n)`
-/

namespace A028081.P7909451864258762331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021664 n - A021503 n

end

end A028081.P7909451864258762331

namespace A028081

/-- `2*A021664(n)-A021503(n)` -/
def P7909451864258762331.Spec : Prop :=
  ∀ n, P7909451864258762331.a n = A028081 n

end A028081

/-! ## A028081.P8716798378057689481

`2*A028057(n)-A028054(n)`
-/

namespace A028081.P8716798378057689481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028057 n - A028054 n

end

end A028081.P8716798378057689481

namespace A028081

/-- `2*A028057(n)-A028054(n)` -/
def P8716798378057689481.Spec : Prop :=
  ∀ n, P8716798378057689481.a n = A028081 n

end A028081

/-! ## A028081.P4133479501604435008

`A028045(n)+A028045(n)-A028036(n)`
-/

namespace A028081.P4133479501604435008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028045 n + (A028045 n - A028036 n)

end

end A028081.P4133479501604435008

namespace A028081

/-- `A028045(n)+A028045(n)-A028036(n)` -/
def P4133479501604435008.Spec : Prop :=
  ∀ n, P4133479501604435008.a n = A028081 n

end A028081

/-! ## A028081.P4859777672926667789

`2*A028045(n)-A028036(n)`
-/

namespace A028081.P4859777672926667789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028045 n - A028036 n

end

end A028081.P4859777672926667789

namespace A028081

/-- `2*A028045(n)-A028036(n)` -/
def P4859777672926667789.Spec : Prop :=
  ∀ n, P4859777672926667789.a n = A028081 n

end A028081

/-! ## A028081.P7482603479838615276

`A028079(n)+A028100(n)-A028084(n)`
-/

namespace A028081.P7482603479838615276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028079 n + (A028100 n - A028084 n)

end

end A028081.P7482603479838615276

namespace A028081

/-- `A028079(n)+A028100(n)-A028084(n)` -/
def P7482603479838615276.Spec : Prop :=
  ∀ n, P7482603479838615276.a n = A028081 n

end A028081

/-!
# A028082: Expansion of 1/((1-3x)(1-6x)(1-8x)(1-12x)).

The programs for A028082, there is no canonical definition to state claims against.
-/

/-! ## A028082.P8604377668331399685

`A020594(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A028082.P8604377668331399685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A020594 n + 3 * a (n - 1)

end

end A028082.P8604377668331399685

/-! ## A028082.P16451370284708525750

`2*A028037(n)-A028033(n)`
-/

namespace A028082.P16451370284708525750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028037 n - A028033 n

end

end A028082.P16451370284708525750

/-! ## A028082.P2693622988214067959

`2*A028046(n)-A028037(n)`
-/

namespace A028082.P2693622988214067959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028046 n - A028037 n

end

end A028082.P2693622988214067959

/-! ## A028082.P11810895351130296657

`(A028087(n)+A028080(n))/2`
-/

namespace A028082.P11810895351130296657
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028087 n + A028080 n : ℚ) / 2

end

end A028082.P11810895351130296657

/-! ## A028082.P9541426207079599858

`(A028092(n)+A028078(n))/2`
-/

namespace A028082.P9541426207079599858
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028092 n + A028078 n : ℚ) / 2

end

end A028082.P9541426207079599858

/-! ## A028082.P6410908375855320513

`2*A028087(n)-A028103(n)`
-/

namespace A028082.P6410908375855320513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028087 n - A028103 n

end

end A028082.P6410908375855320513

/-! ## A028082.P863097740569996952

`A025942(n)+A025951(n)-A025938(n)`
-/

namespace A028082.P863097740569996952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025942 n + (A025951 n - A025938 n)

end

end A028082.P863097740569996952

/-! ## A028082.P11678760062257426974

`A028086(n)+A028088(n)-A028103(n)`
-/

namespace A028082.P11678760062257426974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028086 n + (A028088 n - A028103 n)

end

end A028082.P11678760062257426974

/-! ## A028082.P14656461301595044525

`A028083(n)+A028103(n)-A028101(n)`
-/

namespace A028082.P14656461301595044525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028083 n + (A028103 n - A028101 n)

end

end A028082.P14656461301595044525

/-! ## A028082.P1888764121012410049

`A028083(n)+A028106(n)-A028103(n)`
-/

namespace A028082.P1888764121012410049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028083 n + (A028106 n - A028103 n)

end

end A028082.P1888764121012410049

/-!
# A028083: Expansion of 1/((1-3x)(1-6x)(1-9x)(1-10x)).

The programs for A028083, there is no canonical definition to state claims against.
-/

/-! ## A028083.P12813269110944904008

`A017933(n)+20*a(n-1)/2` with `a(0)=1`
-/

namespace A028083.P12813269110944904008
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A017933 n : ℚ) + 20 * a (n - 1) / 2

end

end A028083.P12813269110944904008

/-! ## A028083.P13135835815737030377

`Δ[A021514(n)-A021504(n)]`
-/

namespace A028083.P13135835815737030377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021514 n - A021504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028083.P13135835815737030377

/-! ## A028083.P11480013791810636201

`2*A025952(n)-A025939(n)`
-/

namespace A028083.P11480013791810636201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025952 n - A025939 n

end

end A028083.P11480013791810636201

/-! ## A028083.P4039260949549369618

`2*A028080(n)-A028079(n)`
-/

namespace A028083.P4039260949549369618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028080 n - A028079 n

end

end A028083.P4039260949549369618

/-! ## A028083.P8581208312520379546

`(A028099(n)+A028079(n))/2`
-/

namespace A028083.P8581208312520379546
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028099 n + A028079 n : ℚ) / 2

end

end A028083.P8581208312520379546

/-! ## A028083.P11937847376069668952

`Δ[A021514(n)]-A017933(n+1)`
-/

namespace A028083.P11937847376069668952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021514 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A017933 (n + 1)

end

end A028083.P11937847376069668952

/-! ## A028083.P14737330504957536059

`A017952(n+1)-A017933(n+1)`
-/

namespace A028083.P14737330504957536059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017952 (n + 1) - A017933 (n + 1)

end

end A028083.P14737330504957536059

/-! ## A028083.P6206436709972717194

`Δ[A021514(n)-A017933(n)]-A017933(n)`
-/

namespace A028083.P6206436709972717194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021514 n - A017933 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A017933 n

end

end A028083.P6206436709972717194

/-!
# A028084: Expansion of 1/((1-3x)(1-6x)(1-9x)(1-11x)).

The programs for A028084, there is no canonical definition to state claims against.
-/

/-! ## A028084.P7262924826387132803

`A020606(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A028084.P7262924826387132803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A020606 n + 3 * a (n - 1)

end

end A028084.P7262924826387132803

/-! ## A028084.P9535144499633075836

`A018091(n)+6*a(n-1)` with `a(0)=1`
-/

namespace A028084.P9535144499633075836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A018091 n + 6 * a (n - 1)

end

end A028084.P9535144499633075836

/-! ## A028084.P9874268457600393032

`A017953(n)+9*a(n-1)` with `a(0)=1`
-/

namespace A028084.P9874268457600393032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017953 n + 9 * a (n - 1)

end

end A028084.P9874268457600393032

/-! ## A028084.P13049683327577367893

`2*A021694(n)-A021504(n)`
-/

namespace A028084.P13049683327577367893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021694 n - A021504 n

end

end A028084.P13049683327577367893

/-! ## A028084.P10625148425978200160

`2*A028077(n)-A028075(n)`
-/

namespace A028084.P10625148425978200160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028077 n - A028075 n

end

end A028084.P10625148425978200160

/-! ## A028084.P3141228849793731042

`(A028086(n)+A028083(n))/2`
-/

namespace A028084.P3141228849793731042
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028086 n + A028083 n : ℚ) / 2

end

end A028084.P3141228849793731042

/-! ## A028084.P12442413454010217851

`A021684(n)+A021714(n)-A021504(n)`
-/

namespace A028084.P12442413454010217851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021684 n + (A021714 n - A021504 n)

end

end A028084.P12442413454010217851

/-! ## A028084.P16077438078712321564

`A028036(n)+A028048(n)-A028034(n)`
-/

namespace A028084.P16077438078712321564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028036 n + (A028048 n - A028034 n)

end

end A028084.P16077438078712321564

/-!
# A028085: Expansion of 1/((1-3x)(1-6x)(1-9x)(1-12x)).

The programs for A028085, the canonical program `A028085.P11342165686073450700` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028085 has offset 0).

The definition of A028085 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028085.P4564347766142793042

`(12^(n+3)-3*9^(n+3)+3*6^(n+3)-3^(n+3))/162`
-/

namespace A028085.P4564347766142793042
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((12 ^ (n + 3) : ℤ) - (3 * 9 ^ (n + 3) : ℤ) + (3 * 6 ^ (n + 3) : ℤ) - (3 ^ (n + 3) : ℤ) : ℚ) / 162

end

end A028085.P4564347766142793042

namespace A028085

/-- `(12^(n+3)-3*9^(n+3)+3*6^(n+3)-3^(n+3))/162` -/
def P4564347766142793042.Spec : Prop :=
  ∀ n, P4564347766142793042.a n = (A028085 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4564347766142793042.correct : P4564347766142793042.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028085] [A028085.P4564347766142793042.a, A028085.P11342165686073450700.a] [A000453, A000453.P2227300644151805457.a]

end A028085

/-! ## A028085.P9624048099145491607

`3^n*∑[A016269(n)]`
-/

namespace A028085.P9624048099145491607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016269 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A028085.P9624048099145491607

namespace A028085

/-- `3^n*∑[A016269(n)]` -/
def P9624048099145491607.Spec : Prop :=
  ∀ n, P9624048099145491607.a n = A028085 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9624048099145491607.correct : P9624048099145491607.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028085] [A028085.P9624048099145491607.f1, A028085.P9624048099145491607.a, A028085.P11342165686073450700.a] [A000453, A000453.P2227300644151805457.a, A016269, A016269.P629723056826128420.a]

end A028085

/-! ## A028085.P11342165686073450700

`3^n*A000453(n+4)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028085

/-- `3^n*A000453(n+4)` -/
def P11342165686073450700.Spec : Prop :=
  ∀ n, P11342165686073450700.a n = A028085 n

theorem P11342165686073450700.correct : P11342165686073450700.Spec := by
  intro n
  simp only [A028085]

end A028085

/-! ## A028085.P16347772381515354858

`(3/2)^n*A025966(n)`
-/

namespace A028085.P16347772381515354858
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 : ℚ) / 2) ^ n * (A025966 n : ℚ)

end

end A028085.P16347772381515354858

namespace A028085

/-- `(3/2)^n*A025966(n)` -/
def P16347772381515354858.Spec : Prop :=
  ∀ n, P16347772381515354858.a n = (A028085 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16347772381515354858.correct : P16347772381515354858.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028085] [A028085.P16347772381515354858.a, A028085.P11342165686073450700.a] [A000453, A000453.P2227300644151805457.a, A025966, A025966.P8109251221758973105.a]

end A028085

/-! ## A028085.P17151947016469726280

`3^n*∑[∑[A027650(n)]]`
-/

namespace A028085.P17151947016469726280
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027650 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A028085.P17151947016469726280

namespace A028085

/-- `3^n*∑[∑[A027650(n)]]` -/
def P17151947016469726280.Spec : Prop :=
  ∀ n, P17151947016469726280.a n = A028085 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17151947016469726280.correct : P17151947016469726280.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028085] [A028085.P17151947016469726280.f2, A028085.P17151947016469726280.f1, A028085.P17151947016469726280.a, A028085.P11342165686073450700.a] [A000453, A000453.P2227300644151805457.a, A027650, A027650.P18314882017031302540.a]

end A028085

/-! ## A028085.P271709791995073053

`A017933(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A028085.P271709791995073053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017933 n + 12 * a (n - 1)

end

end A028085.P271709791995073053

namespace A028085

/-- `A017933(n)+12*a(n-1)` -/
def P271709791995073053.Spec : Prop :=
  ∀ n, P271709791995073053.a n = A028085 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P271709791995073053.correct : P271709791995073053.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028085] [A028085.P271709791995073053.a, A028085.P11342165686073450700.a] [A000453, A000453.P2227300644151805457.a, A017933, A017933.P12837446611480350974.a]

end A028085

/-! ## A028085.P3127189336474611085

`∑[A016269(n)]*A000244(n)`
-/

namespace A028085.P3127189336474611085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016269 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000244 n

end

end A028085.P3127189336474611085

namespace A028085

/-- `∑[A016269(n)]*A000244(n)` -/
def P3127189336474611085.Spec : Prop :=
  ∀ n, P3127189336474611085.a n = A028085 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3127189336474611085.correct : P3127189336474611085.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028085] [A028085.P3127189336474611085.f1, A028085.P3127189336474611085.a, A028085.P11342165686073450700.a] [A000244, A000244.P17162167222172810417.a, A000453, A000453.P2227300644151805457.a, A016269, A016269.P629723056826128420.a]

end A028085

/-! ## A028085.P12363080201833761899

`∑[∑[A027650(n)]]*A000244(n)`
-/

namespace A028085.P12363080201833761899
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027650 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000244 n

end

end A028085.P12363080201833761899

namespace A028085

/-- `∑[∑[A027650(n)]]*A000244(n)` -/
def P12363080201833761899.Spec : Prop :=
  ∀ n, P12363080201833761899.a n = A028085 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12363080201833761899.correct : P12363080201833761899.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028085] [A028085.P12363080201833761899.f2, A028085.P12363080201833761899.f1, A028085.P12363080201833761899.a, A028085.P11342165686073450700.a] [A000244, A000244.P17162167222172810417.a, A000453, A000453.P2227300644151805457.a, A027650, A027650.P18314882017031302540.a]

end A028085

/-! ## A028085.P10593765666950708860

`A000453(n+4)*A254006(2*n)`
-/

namespace A028085.P10593765666950708860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000453 (n + 4) * A254006 (2 * n)

end

end A028085.P10593765666950708860

namespace A028085

/-- `A000453(n+4)*A254006(2*n)` -/
def P10593765666950708860.Spec : Prop :=
  ∀ n, P10593765666950708860.a n = A028085 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10593765666950708860.correct : P10593765666950708860.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028085] [A028085.P10593765666950708860.a, A028085.P11342165686073450700.a] [A000453, A000453.P2227300644151805457.a, A254006, A254006.P8582869198979241148.a]

end A028085

/-! ## A028085.P5322936163002498422

`∑[A016269(n)]*A166552(2*n+1)`
-/

namespace A028085.P5322936163002498422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016269 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A166552 (2 * n + 1)

end

end A028085.P5322936163002498422

namespace A028085

/-- `∑[A016269(n)]*A166552(2*n+1)` -/
def P5322936163002498422.Spec : Prop :=
  ∀ n, P5322936163002498422.a n = A028085 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5322936163002498422.correct : P5322936163002498422.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028085] [A028085.P5322936163002498422.f1, A028085.P5322936163002498422.a, A028085.P11342165686073450700.a] [A000453, A000453.P2227300644151805457.a, A016269, A016269.P629723056826128420.a, A166552, A166552.P11253070480868410150.a]

end A028085

/-!
# A028086: Expansion of 1/((1-3x)(1-6x)(1-10x)(1-11x)).

The programs for A028086, there is no canonical definition to state claims against.
-/

/-! ## A028086.P7621253873207384410

`Δ[A021524(n)-A021514(n)]`
-/

namespace A028086.P7621253873207384410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021524 n - A021514 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028086.P7621253873207384410

/-! ## A028086.P11999908857325367757

`2*A025955(n)-A025941(n)`
-/

namespace A028086.P11999908857325367757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025955 n - A025941 n

end

end A028086.P11999908857325367757

/-! ## A028086.P4556779848067085344

`2*A028084(n)-A028083(n)`
-/

namespace A028086.P4556779848067085344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028084 n - A028083 n

end

end A028086.P4556779848067085344

/-! ## A028086.P10692792985054412773

`A025955(n)+A028000(n)-A025952(n)`
-/

namespace A028086.P10692792985054412773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025955 n + (A028000 n - A025952 n)

end

end A028086.P10692792985054412773

/-! ## A028086.P14225423478616875555

`A028076(n)+A028096(n)-A028077(n)`
-/

namespace A028086.P14225423478616875555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028076 n + (A028096 n - A028077 n)

end

end A028086.P14225423478616875555

/-! ## A028086.P1882878905251695380

`2*A028087(n)-A028088(n)`
-/

namespace A028086.P1882878905251695380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028087 n - A028088 n

end

end A028086.P1882878905251695380

/-!
# A028087: Expansion of 1/((1-3x)(1-6x)(1-10x)(1-12x)).

The programs for A028087, there is no canonical definition to state claims against.
-/

/-! ## A028087.P2607816036243172110

`2*A025956(n)-A025942(n)`
-/

namespace A028087.P2607816036243172110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025956 n - A025942 n

end

end A028087.P2607816036243172110

/-! ## A028087.P3155642757395490423

`2*A028082(n)-A028080(n)`
-/

namespace A028087.P3155642757395490423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028082 n - A028080 n

end

end A028087.P3155642757395490423

/-! ## A028087.P6879410949569988366

`(A028088(n)+A028086(n))/2`
-/

namespace A028087.P6879410949569988366
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028088 n + A028086 n : ℚ) / 2

end

end A028087.P6879410949569988366

/-! ## A028087.P7497238215381766583

`(A028106(n)+A028083(n))/2`
-/

namespace A028087.P7497238215381766583
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028106 n + A028083 n : ℚ) / 2

end

end A028087.P7497238215381766583

/-! ## A028087.P13705729658278845603

`A025955(n)+A025957(n)-A025942(n)`
-/

namespace A028087.P13705729658278845603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025955 n + (A025957 n - A025942 n)

end

end A028087.P13705729658278845603

/-! ## A028087.P6865827668249286040

`A028078(n)+A028092(n)-A028080(n)`
-/

namespace A028087.P6865827668249286040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028078 n + (A028092 n - A028080 n)

end

end A028087.P6865827668249286040

/-!
# A028088: Expansion of 1/((1-3x)(1-6x)(1-11x)(1-12x)).

The programs for A028088, there is no canonical definition to state claims against.
-/

/-! ## A028088.P10683581913500737291

`A018208(n)+6*a(n-1)` with `a(0)=1`
-/

namespace A028088.P10683581913500737291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A018208 n + 6 * a (n - 1)

end

end A028088.P10683581913500737291

/-! ## A028088.P14031904702227753232

`Δ[A021534(n)-A021524(n)]`
-/

namespace A028088.P14031904702227753232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021534 n - A021524 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028088.P14031904702227753232

/-! ## A028088.P6955469390653953128

`2*A021734(n)-A021534(n)`
-/

namespace A028088.P6955469390653953128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021734 n - A021534 n

end

end A028088.P6955469390653953128

/-! ## A028088.P17356074667134116827

`2*A028087(n)-A028086(n)`
-/

namespace A028088.P17356074667134116827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028087 n - A028086 n

end

end A028088.P17356074667134116827

/-! ## A028088.P11595070155537129048

`A028058(n)+A028073(n)-A028057(n)`
-/

namespace A028088.P11595070155537129048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028058 n + (A028073 n - A028057 n)

end

end A028088.P11595070155537129048

/-! ## A028088.P254977037535938467

`A028077(n)+A028098(n)-A028078(n)`
-/

namespace A028088.P254977037535938467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028077 n + (A028098 n - A028078 n)

end

end A028088.P254977037535938467

/-!
# A028089: Expansion of 1/((1-3x)(1-7x)(1-8x)(1-9x)).

The programs for A028089, the canonical program `A028089.P11621409732478437114` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028089 has offset 0).

The definition of A028089 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028089.P7234174416746759796

`(10*9^(n+3)-24*8^(n+3)+15*7^(n+3)-3^(n+3))/120`
-/

namespace A028089.P7234174416746759796
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 * 9 ^ (n + 3) : ℤ) - (24 * 8 ^ (n + 3) : ℤ) + (15 * 7 ^ (n + 3) : ℤ) - (3 ^ (n + 3) : ℤ) : ℚ) / 120

end

end A028089.P7234174416746759796

namespace A028089

/-- `(10*9^(n+3)-24*8^(n+3)+15*7^(n+3)-3^(n+3))/120` -/
def P7234174416746759796.Spec : Prop :=
  ∀ n, P7234174416746759796.a n = (A028089 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7234174416746759796.correct : P7234174416746759796.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028089] [A028089.P7234174416746759796.a, A028089.P11621409732478437114.f1, A028089.P11621409732478437114.a] [A021544, A021544.P1947391946574971869.a, A021594, A021594.P12796524301981661009.a]

end A028089

/-! ## A028089.P11621409732478437114

`Δ[A021594(n)-A021544(n)]`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028089

/-- `Δ[A021594(n)-A021544(n)]` -/
def P11621409732478437114.Spec : Prop :=
  ∀ n, P11621409732478437114.a n = A028089 n

theorem P11621409732478437114.correct : P11621409732478437114.Spec := by
  intro n
  simp only [A028089]

end A028089

/-! ## A028089.P13256586952648458867

`Δ[A021634(n)-A021594(n)]`
-/

namespace A028089.P13256586952648458867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021634 n - A021594 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028089.P13256586952648458867

namespace A028089

/-- `Δ[A021634(n)-A021594(n)]` -/
def P13256586952648458867.Spec : Prop :=
  ∀ n, P13256586952648458867.a n = A028089 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13256586952648458867.correct : P13256586952648458867.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028089] [A028089.P13256586952648458867.f1, A028089.P13256586952648458867.a, A028089.P11621409732478437114.f1, A028089.P11621409732478437114.a] [A021544, A021544.P1947391946574971869.a, A021594, A021594.P12796524301981661009.a, A021634, A021634.P16953132023550520285.a]

end A028089

/-! ## A028089.P13440220251796482619

`2*A028064(n)-A028059(n)`
-/

namespace A028089.P13440220251796482619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028064 n - A028059 n

end

end A028089.P13440220251796482619

namespace A028089

/-- `2*A028064(n)-A028059(n)` -/
def P13440220251796482619.Spec : Prop :=
  ∀ n, P13440220251796482619.a n = A028089 n

end A028089

/-! ## A028089.P13079299506082932855

`2*A028079(n)-A028075(n)`
-/

namespace A028089.P13079299506082932855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028079 n - A028075 n

end

end A028089.P13079299506082932855

namespace A028089

/-- `2*A028079(n)-A028075(n)` -/
def P13079299506082932855.Spec : Prop :=
  ∀ n, P13079299506082932855.a n = A028089 n

end A028089

/-! ## A028089.P13535362947882814474

`A017998(n+1)-A017997(n+1)`
-/

namespace A028089.P13535362947882814474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017998 (n + 1) - A017997 (n + 1)

end

end A028089.P13535362947882814474

namespace A028089

/-- `A017998(n+1)-A017997(n+1)` -/
def P13535362947882814474.Spec : Prop :=
  ∀ n, P13535362947882814474.a n = A028089 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13535362947882814474.correct : P13535362947882814474.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028089] [A028089.P13535362947882814474.a, A028089.P11621409732478437114.f1, A028089.P11621409732478437114.a] [A017997, A017997.P16156139347493132526.a, A017998, A017998.P16238274345467564117.a, A021544, A021544.P1947391946574971869.a, A021594, A021594.P12796524301981661009.a]

end A028089

/-! ## A028089.P1337910164188460154

`2*A028090(n)-A028093(n)`
-/

namespace A028089.P1337910164188460154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028090 n - A028093 n

end

end A028089.P1337910164188460154

namespace A028089

/-- `2*A028090(n)-A028093(n)` -/
def P1337910164188460154.Spec : Prop :=
  ∀ n, P1337910164188460154.a n = A028089 n

end A028089

/-! ## A028089.P12355237351115228913

`2*A028091(n)-A028100(n)`
-/

namespace A028089.P12355237351115228913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028091 n - A028100 n

end

end A028089.P12355237351115228913

namespace A028089

/-- `2*A028091(n)-A028100(n)` -/
def P12355237351115228913.Spec : Prop :=
  ∀ n, P12355237351115228913.a n = A028089 n

end A028089

/-!
# A028090: Expansion of 1/((1-3x)(1-7x)(1-8x)(1-10x)).

The programs for A028090, the canonical program `A028090.P10896225510037135383` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028090 has offset 0).

The definition of A028090 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028090.P10288038321226916636

`(10^(n+4)-42*8^(n+3)+5*7^(n+4)-3^(n+4))/420`
-/

namespace A028090.P10288038321226916636
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 ^ (n + 4) : ℤ) - (42 * 8 ^ (n + 3) : ℤ) + (5 * 7 ^ (n + 4) : ℤ) - (3 ^ (n + 4) : ℤ) : ℚ) / 420

end

end A028090.P10288038321226916636

namespace A028090

/-- `(10^(n+4)-42*8^(n+3)+5*7^(n+4)-3^(n+4))/420` -/
def P10288038321226916636.Spec : Prop :=
  ∀ n, P10288038321226916636.a n = (A028090 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P10288038321226916636.correct : P10288038321226916636.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A028090] [A028090.P10288038321226916636.a, A028090.P10896225510037135383.f1, A028090.P10896225510037135383.a] [A021604, A021604.P1159854803239867497.a, A021644, A021644.P16957184910095630328.a]

end A028090

/-! ## A028090.P10896225510037135383

`Δ[A021644(n)-A021604(n)]`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028090

/-- `Δ[A021644(n)-A021604(n)]` -/
def P10896225510037135383.Spec : Prop :=
  ∀ n, P10896225510037135383.a n = A028090 n

theorem P10896225510037135383.correct : P10896225510037135383.Spec := by
  intro n
  simp only [A028090]

end A028090

/-! ## A028090.P5120422436272423283

`2*A028076(n)-A028074(n)`
-/

namespace A028090.P5120422436272423283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028076 n - A028074 n

end

end A028090.P5120422436272423283

namespace A028090

/-- `2*A028076(n)-A028074(n)` -/
def P5120422436272423283.Spec : Prop :=
  ∀ n, P5120422436272423283.a n = A028090 n

end A028090

/-! ## A028090.P10412067469016266051

`2*A028080(n)-A028076(n)`
-/

namespace A028090.P10412067469016266051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028080 n - A028076 n

end

end A028090.P10412067469016266051

namespace A028090

/-- `2*A028080(n)-A028076(n)` -/
def P10412067469016266051.Spec : Prop :=
  ∀ n, P10412067469016266051.a n = A028090 n

end A028090

/-! ## A028090.P18265673696572077531

`A028061(n)+A028065(n)-A028059(n)`
-/

namespace A028090.P18265673696572077531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028061 n + (A028065 n - A028059 n)

end

end A028090.P18265673696572077531

namespace A028090

/-- `A028061(n)+A028065(n)-A028059(n)` -/
def P18265673696572077531.Spec : Prop :=
  ∀ n, P18265673696572077531.a n = A028090 n

end A028090

/-! ## A028090.P688777821192330571

`2*A028092(n)-A028097(n)`
-/

namespace A028090.P688777821192330571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028092 n - A028097 n

end

end A028090.P688777821192330571

namespace A028090

/-- `2*A028092(n)-A028097(n)` -/
def P688777821192330571.Spec : Prop :=
  ∀ n, P688777821192330571.a n = A028090 n

end A028090

/-!
# A028091: Expansion of 1/((1-3x)(1-7x)(1-8x)(1-11x)).

The programs for A028091, the canonical program `A028091.P665359494028338284` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028091 has offset 0).

The definition of A028091 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028091.P9287121259074471476

`(5*11^(n+3)-32*8^(n+3)+30*7^(n+3)-3^(n+4))/480`
-/

namespace A028091.P9287121259074471476
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 11 ^ (n + 3) : ℤ) - (32 * 8 ^ (n + 3) : ℤ) + (30 * 7 ^ (n + 3) : ℤ) - (3 ^ (n + 4) : ℤ) : ℚ) / 480

end

end A028091.P9287121259074471476

namespace A028091

/-- `(5*11^(n+3)-32*8^(n+3)+30*7^(n+3)-3^(n+4))/480` -/
def P9287121259074471476.Spec : Prop :=
  ∀ n, P9287121259074471476.a n = (A028091 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P9287121259074471476.correct : P9287121259074471476.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A028091] [A028091.P9287121259074471476.a, A028091.P665359494028338284.f1, A028091.P665359494028338284.a] [A021614, A021614.P2490740901977754450.a, A021664, A021664.P5370980675407048310.a]

end A028091

/-! ## A028091.P665359494028338284

`Δ[A021664(n)-A021614(n)]`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028091

/-- `Δ[A021664(n)-A021614(n)]` -/
def P665359494028338284.Spec : Prop :=
  ∀ n, P665359494028338284.a n = A028091 n

theorem P665359494028338284.correct : P665359494028338284.Spec := by
  intro n
  simp only [A028091]

end A028091

/-! ## A028091.P7886457484841050256

`2*A028081(n)-A028077(n)`
-/

namespace A028091.P7886457484841050256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028081 n - A028077 n

end

end A028091.P7886457484841050256

namespace A028091

/-- `2*A028081(n)-A028077(n)` -/
def P7886457484841050256.Spec : Prop :=
  ∀ n, P7886457484841050256.a n = A028091 n

end A028091

/-! ## A028091.P12201344211538243061

`A028041(n)+A028045(n)-A028038(n)`
-/

namespace A028091.P12201344211538243061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028041 n + (A028045 n - A028038 n)

end

end A028091.P12201344211538243061

namespace A028091

/-- `A028041(n)+A028045(n)-A028038(n)` -/
def P12201344211538243061.Spec : Prop :=
  ∀ n, P12201344211538243061.a n = A028091 n

end A028091

/-! ## A028091.P14177864634525105460

`A028060(n)+A028069(n)-A028059(n)`
-/

namespace A028091.P14177864634525105460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028060 n + (A028069 n - A028059 n)

end

end A028091.P14177864634525105460

namespace A028091

/-- `A028060(n)+A028069(n)-A028059(n)` -/
def P14177864634525105460.Spec : Prop :=
  ∀ n, P14177864634525105460.a n = A028091 n

end A028091

/-! ## A028091.P1220527806316265175

`A028057(n)+A028077(n)-A028059(n)`
-/

namespace A028091.P1220527806316265175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028057 n + (A028077 n - A028059 n)

end

end A028091.P1220527806316265175

namespace A028091

/-- `A028057(n)+A028077(n)-A028059(n)` -/
def P1220527806316265175.Spec : Prop :=
  ∀ n, P1220527806316265175.a n = A028091 n

end A028091

/-! ## A028091.P14570511590743088611

`A028064(n)+A028069(n)-A028060(n)`
-/

namespace A028091.P14570511590743088611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028064 n + (A028069 n - A028060 n)

end

end A028091.P14570511590743088611

namespace A028091

/-- `A028064(n)+A028069(n)-A028060(n)` -/
def P14570511590743088611.Spec : Prop :=
  ∀ n, P14570511590743088611.a n = A028091 n

end A028091

/-!
# A028092: Expansion of 1/((1-3x)(1-7x)(1-8x)(1-12x)).

The programs for A028092, the canonical program `A028092.P13232734287207371419` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028092 has offset 0).

The definition of A028092 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028092.P1923259636261706114

`(12^(n+3)-9*8^(n+3)+9*7^(n+3)-3^(n+3))/180`
-/

namespace A028092.P1923259636261706114
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((12 ^ (n + 3) : ℤ) - (9 * 8 ^ (n + 3) : ℤ) + (9 * 7 ^ (n + 3) : ℤ) - (3 ^ (n + 3) : ℤ) : ℚ) / 180

end

end A028092.P1923259636261706114

namespace A028092

/-- `(12^(n+3)-9*8^(n+3)+9*7^(n+3)-3^(n+3))/180` -/
def P1923259636261706114.Spec : Prop :=
  ∀ n, P1923259636261706114.a n = (A028092 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1923259636261706114.correct : P1923259636261706114.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028092] [A028092.P1923259636261706114.a, A028092.P13232734287207371419.f1, A028092.P13232734287207371419.a] [A021629, A021629.P9160962952772011255.a, A021674, A021674.P12620095654012294151.a]

end A028092

/-! ## A028092.P13232734287207371419

`Δ[A021674(n)-A021629(n)]`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028092

/-- `Δ[A021674(n)-A021629(n)]` -/
def P13232734287207371419.Spec : Prop :=
  ∀ n, P13232734287207371419.a n = A028092 n

theorem P13232734287207371419.correct : P13232734287207371419.Spec := by
  intro n
  simp only [A028092]

end A028092

/-! ## A028092.P16879757885340847939

`2*A025951(n)-A025943(n)`
-/

namespace A028092.P16879757885340847939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025951 n - A025943 n

end

end A028092.P16879757885340847939

namespace A028092

/-- `2*A025951(n)-A025943(n)` -/
def P16879757885340847939.Spec : Prop :=
  ∀ n, P16879757885340847939.a n = A028092 n

end A028092

/-! ## A028092.P1358135697915091990

`2*A028042(n)-A028038(n)`
-/

namespace A028092.P1358135697915091990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028042 n - A028038 n

end

end A028092.P1358135697915091990

namespace A028092

/-- `2*A028042(n)-A028038(n)` -/
def P1358135697915091990.Spec : Prop :=
  ∀ n, P1358135697915091990.a n = A028092 n

end A028092

/-! ## A028092.P4033403707613643373

`2*A028082(n)-A028078(n)`
-/

namespace A028092.P4033403707613643373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028082 n - A028078 n

end

end A028092.P4033403707613643373

namespace A028092

/-- `2*A028082(n)-A028078(n)` -/
def P4033403707613643373.Spec : Prop :=
  ∀ n, P4033403707613643373.a n = A028092 n

end A028092

/-! ## A028092.P4254359633039307627

`A025949(n)+A025956(n)-A025943(n)`
-/

namespace A028092.P4254359633039307627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025949 n + (A025956 n - A025943 n)

end

end A028092.P4254359633039307627

namespace A028092

/-- `A025949(n)+A025956(n)-A025943(n)` -/
def P4254359633039307627.Spec : Prop :=
  ∀ n, P4254359633039307627.a n = A028092 n

end A028092

/-! ## A028092.P5764088945805533895

`A028080(n)+A028087(n)-A028078(n)`
-/

namespace A028092.P5764088945805533895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028080 n + (A028087 n - A028078 n)

end

end A028092.P5764088945805533895

namespace A028092

/-- `A028080(n)+A028087(n)-A028078(n)` -/
def P5764088945805533895.Spec : Prop :=
  ∀ n, P5764088945805533895.a n = A028092 n

end A028092

/-!
# A028093: Expansion of 1/((1-3x)(1-7x)(1-9x)(1-10x)).

The programs for A028093, the canonical program `A028093.P10739712922094135740` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028093 has offset 0).

The definition of A028093 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028093.P9886859239768555841

`(8*10^(n+3)-14*9^(n+3)+7^(n+4)-3^(n+3))/168`
-/

namespace A028093.P9886859239768555841
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((8 * 10 ^ (n + 3) : ℤ) - (14 * 9 ^ (n + 3) : ℤ) + (7 ^ (n + 4) : ℤ) - (3 ^ (n + 3) : ℤ) : ℚ) / 168

end

end A028093.P9886859239768555841

namespace A028093

/-- `(8*10^(n+3)-14*9^(n+3)+7^(n+4)-3^(n+3))/168` -/
def P9886859239768555841.Spec : Prop :=
  ∀ n, P9886859239768555841.a n = (A028093 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9886859239768555841.correct : P9886859239768555841.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028093] [A028093.P9886859239768555841.a, A028093.P10739712922094135740.f1, A028093.P10739712922094135740.a] [A021594, A021594.P12796524301981661009.a, A021604, A021604.P1159854803239867497.a]

end A028093

/-! ## A028093.P10739712922094135740

`Δ[A021604(n)-A021594(n)]`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028093

/-- `Δ[A021604(n)-A021594(n)]` -/
def P10739712922094135740.Spec : Prop :=
  ∀ n, P10739712922094135740.a n = A028093 n

theorem P10739712922094135740.correct : P10739712922094135740.Spec := by
  intro n
  simp only [A028093]

end A028093

/-! ## A028093.P16204154520169621568

`2*A028047(n)-A028039(n)`
-/

namespace A028093.P16204154520169621568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028047 n - A028039 n

end

end A028093.P16204154520169621568

namespace A028093

/-- `2*A028047(n)-A028039(n)` -/
def P16204154520169621568.Spec : Prop :=
  ∀ n, P16204154520169621568.a n = A028093 n

end A028093

/-! ## A028093.P4117858736411015003

`2*A028068(n)-A028061(n)`
-/

namespace A028093.P4117858736411015003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028068 n - A028061 n

end

end A028093.P4117858736411015003

namespace A028093

/-- `2*A028068(n)-A028061(n)` -/
def P4117858736411015003.Spec : Prop :=
  ∀ n, P4117858736411015003.a n = A028093 n

end A028093

/-! ## A028093.P18029921693720627722

`2*A028090(n)-A028089(n)`
-/

namespace A028093.P18029921693720627722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028090 n - A028089 n

end

end A028093.P18029921693720627722

namespace A028093

/-- `2*A028090(n)-A028089(n)` -/
def P18029921693720627722.Spec : Prop :=
  ∀ n, P18029921693720627722.a n = A028093 n

end A028093

/-! ## A028093.P8219687229212351477

`A017999(n+1)-A017998(n+1)`
-/

namespace A028093.P8219687229212351477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017999 (n + 1) - A017998 (n + 1)

end

end A028093.P8219687229212351477

namespace A028093

/-- `A017999(n+1)-A017998(n+1)` -/
def P8219687229212351477.Spec : Prop :=
  ∀ n, P8219687229212351477.a n = A028093 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8219687229212351477.correct : P8219687229212351477.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028093] [A028093.P8219687229212351477.a, A028093.P10739712922094135740.f1, A028093.P10739712922094135740.a] [A017998, A017998.P16238274345467564117.a, A017999, A017999.P16164437141216476151.a, A021594, A021594.P12796524301981661009.a, A021604, A021604.P1159854803239867497.a]

end A028093

/-! ## A028093.P4005091233403148231

`A028076(n)+A028083(n)-A028075(n)`
-/

namespace A028093.P4005091233403148231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028076 n + (A028083 n - A028075 n)

end

end A028093.P4005091233403148231

namespace A028093

/-- `A028076(n)+A028083(n)-A028075(n)` -/
def P4005091233403148231.Spec : Prop :=
  ∀ n, P4005091233403148231.a n = A028093 n

end A028093

/-!
# A028094: Expansion of 1/((1-3x)(1-7x)(1-9x)(1-11x)).

The programs for A028094, the canonical program `A028094.P2023324370129026564` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028094 has offset 0).

The definition of A028094 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028094.P2023324370129026564

`(3*11^(n+3)-8*9^(n+3)+6*7^(n+3)-3^(n+3))/192`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028094

/-- `(3*11^(n+3)-8*9^(n+3)+6*7^(n+3)-3^(n+3))/192` -/
def P2023324370129026564.Spec : Prop :=
  ∀ n, P2023324370129026564.a n = (A028094 n : ℚ)

end A028094

/-! ## A028094.P9538869337006634255

`2*A028069(n)-A028062(n)`
-/

namespace A028094.P9538869337006634255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028069 n - A028062 n

end

end A028094.P9538869337006634255

namespace A028094

/-- `2*A028069(n)-A028062(n)` -/
def P9538869337006634255.Spec : Prop :=
  ∀ n, P9538869337006634255.a n = A028094 n

end A028094

/-! ## A028094.P11042125666448263906

`A028062(n)+A028069(n)-A028060(n)`
-/

namespace A028094.P11042125666448263906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028062 n + (A028069 n - A028060 n)

end

end A028094.P11042125666448263906

namespace A028094

/-- `A028062(n)+A028069(n)-A028060(n)` -/
def P11042125666448263906.Spec : Prop :=
  ∀ n, P11042125666448263906.a n = A028094 n

end A028094

/-! ## A028094.P2671965032823142778

`A028068(n)+A028071(n)-A028062(n)`
-/

namespace A028094.P2671965032823142778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028068 n + (A028071 n - A028062 n)

end

end A028094.P2671965032823142778

namespace A028094

/-- `A028068(n)+A028071(n)-A028062(n)` -/
def P2671965032823142778.Spec : Prop :=
  ∀ n, P2671965032823142778.a n = A028094 n

end A028094

/-! ## A028094.P9252546508629389003

`A028062(n)+A028091(n)-A028064(n)`
-/

namespace A028094.P9252546508629389003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028062 n + (A028091 n - A028064 n)

end

end A028094.P9252546508629389003

namespace A028094

/-- `A028062(n)+A028091(n)-A028064(n)` -/
def P9252546508629389003.Spec : Prop :=
  ∀ n, P9252546508629389003.a n = A028094 n

end A028094

/-!
# A028095: Expansion of 1/((1-3x)(1-7x)(1-9x)(1-12x)).

The programs for A028095, there is no canonical definition to state claims against.
-/

/-! ## A028095.P15640043683532454066

`A020972(n)+a(n-1)+a(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A028095.P15640043683532454066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A020972 n + a (n - 1) + a (n - 1) + a (n - 1)

end

end A028095.P15640043683532454066

/-! ## A028095.P4510826816860017870

`2*A025954(n)-A025944(n)`
-/

namespace A028095.P4510826816860017870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025954 n - A025944 n

end

end A028095.P4510826816860017870

/-! ## A028095.P12682646375466503837

`2*A028070(n)-A028063(n)`
-/

namespace A028095.P12682646375466503837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028070 n - A028063 n

end

end A028095.P12682646375466503837

/-! ## A028095.P6003758419003068957

`2*A028078(n)-A028075(n)`
-/

namespace A028095.P6003758419003068957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028078 n - A028075 n

end

end A028095.P6003758419003068957

/-! ## A028095.P14014010548574242094

`A028042(n)+A028049(n)-A028039(n)`
-/

namespace A028095.P14014010548574242094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028042 n + (A028049 n - A028039 n)

end

end A028095.P14014010548574242094

/-! ## A028095.P14526312670423929465

`A028093(n)+A028106(n)-A028097(n)`
-/

namespace A028095.P14526312670423929465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028093 n + (A028106 n - A028097 n)

end

end A028095.P14526312670423929465

/-! ## A028095.P2776244197956227396

`2*A028098(n)-A028107(n)`
-/

namespace A028095.P2776244197956227396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028098 n - A028107 n

end

end A028095.P2776244197956227396

/-!
# A028096: Expansion of 1/((1-3x)(1-7x)(1-10x)(1-11x)).

The programs for A028096, the canonical program `A028096.P1058404533869296328` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028096 has offset 0).

The definition of A028096 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028096.P11721842921896235933

`(21*11^(n+3)-32*10^(n+3)+2*7^(n+4)-3^(n+4))/672`
-/

namespace A028096.P11721842921896235933
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((21 * 11 ^ (n + 3) : ℤ) - (32 * 10 ^ (n + 3) : ℤ) + (2 * 7 ^ (n + 4) : ℤ) - (3 ^ (n + 4) : ℤ) : ℚ) / 672

end

end A028096.P11721842921896235933

namespace A028096

/-- `(21*11^(n+3)-32*10^(n+3)+2*7^(n+4)-3^(n+4))/672` -/
def P11721842921896235933.Spec : Prop :=
  ∀ n, P11721842921896235933.a n = (A028096 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11721842921896235933.correct : P11721842921896235933.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028096] [A028096.P11721842921896235933.a, A028096.P1058404533869296328.a] [A018206, A018206.P9504858380811336411.a]

end A028096

/-! ## A028096.P1058404533869296328

`A018206(n)+7*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028096

/-- `A018206(n)+7*a(n-1)` -/
def P1058404533869296328.Spec : Prop :=
  ∀ n, P1058404533869296328.a n = A028096 n

theorem P1058404533869296328.correct : P1058404533869296328.Spec := by
  intro n
  simp only [A028096]

end A028096

/-! ## A028096.P2343160962972219017

`Δ[A021614(n)-A021604(n)]`
-/

namespace A028096.P2343160962972219017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021614 n - A021604 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028096.P2343160962972219017

namespace A028096

/-- `Δ[A021614(n)-A021604(n)]` -/
def P2343160962972219017.Spec : Prop :=
  ∀ n, P2343160962972219017.a n = A028096 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2343160962972219017.correct : P2343160962972219017.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028096] [A028096.P2343160962972219017.f1, A028096.P2343160962972219017.a, A028096.P1058404533869296328.a] [A018206, A018206.P9504858380811336411.a, A021604, A021604.P1159854803239867497.a, A021614, A021614.P2490740901977754450.a]

end A028096

/-! ## A028096.P7696984827881993037

`2*A028094(n)-A028093(n)`
-/

namespace A028096.P7696984827881993037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028094 n - A028093 n

end

end A028096.P7696984827881993037

namespace A028096

/-- `2*A028094(n)-A028093(n)` -/
def P7696984827881993037.Spec : Prop :=
  ∀ n, P7696984827881993037.a n = A028096 n

end A028096

/-! ## A028096.P6833918014982855089

`A028077(n)+A028086(n)-A028076(n)`
-/

namespace A028096.P6833918014982855089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028077 n + (A028086 n - A028076 n)

end

end A028096.P6833918014982855089

namespace A028096

/-- `A028077(n)+A028086(n)-A028076(n)` -/
def P6833918014982855089.Spec : Prop :=
  ∀ n, P6833918014982855089.a n = A028096 n

end A028096

/-! ## A028096.P1105254591445820772

`A028091(n)+A028100(n)-A028093(n)`
-/

namespace A028096.P1105254591445820772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028091 n + (A028100 n - A028093 n)

end

end A028096.P1105254591445820772

namespace A028096

/-- `A028091(n)+A028100(n)-A028093(n)` -/
def P1105254591445820772.Spec : Prop :=
  ∀ n, P1105254591445820772.a n = A028096 n

end A028096

/-! ## A028096.P9092251183423886765

`2*A028097(n)-A028098(n)`
-/

namespace A028096.P9092251183423886765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028097 n - A028098 n

end

end A028096.P9092251183423886765

namespace A028096

/-- `2*A028097(n)-A028098(n)` -/
def P9092251183423886765.Spec : Prop :=
  ∀ n, P9092251183423886765.a n = A028096 n

end A028096

/-!
# A028097: Expansion of 1/((1-3x)(1-7x)(1-10x)(1-12x)).

The programs for A028097, there is no canonical definition to state claims against.
-/

/-! ## A028097.P10653646326862645183

`2*A025956(n)-A025945(n)`
-/

namespace A028097.P10653646326862645183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025956 n - A025945 n

end

end A028097.P10653646326862645183

/-! ## A028097.P17548856879616191656

`2*A028092(n)-A028090(n)`
-/

namespace A028097.P17548856879616191656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028092 n - A028090 n

end

end A028097.P17548856879616191656

/-! ## A028097.P17545097378253733250

`(A028098(n)+A028096(n))/2`
-/

namespace A028097.P17545097378253733250
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028098 n + A028096 n : ℚ) / 2

end

end A028097.P17545097378253733250

/-! ## A028097.P2870842233940734297

`A025955(n)+A025957(n)-A025945(n)`
-/

namespace A028097.P2870842233940734297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025955 n + (A025957 n - A025945 n)

end

end A028097.P2870842233940734297

/-! ## A028097.P1960122955192162971

`A028050(n)+A028052(n)-A028042(n)`
-/

namespace A028097.P1960122955192162971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028050 n + (A028052 n - A028042 n)

end

end A028097.P1960122955192162971

/-! ## A028097.P9414945151337475768

`A028063(n)+A028072(n)-A028061(n)`
-/

namespace A028097.P9414945151337475768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028063 n + (A028072 n - A028061 n)

end

end A028097.P9414945151337475768

/-!
# A028098: Expansion of 1/((1-3x)(1-7x)(1-11x)(1-12x)).

The programs for A028098, there is no canonical definition to state claims against.
-/

/-! ## A028098.P17862916261669817786

`Δ[A021629(n)-A021614(n)]`
-/

namespace A028098.P17862916261669817786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021629 n - A021614 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028098.P17862916261669817786

/-! ## A028098.P3285792917389113701

`2*A025957(n)-A025946(n)`
-/

namespace A028098.P3285792917389113701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025957 n - A025946 n

end

end A028098.P3285792917389113701

/-! ## A028098.P2060900765523362780

`2*A028097(n)-A028096(n)`
-/

namespace A028098.P2060900765523362780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028097 n - A028096 n

end

end A028098.P2060900765523362780

/-! ## A028098.P4037469778859556791

`A028078(n)+A028088(n)-A028077(n)`
-/

namespace A028098.P4037469778859556791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028078 n + (A028088 n - A028077 n)

end

end A028098.P4037469778859556791

/-! ## A028098.P4355206346226742193

`A028091(n)+A028104(n)-A028092(n)`
-/

namespace A028098.P4355206346226742193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028091 n + (A028104 n - A028092 n)

end

end A028098.P4355206346226742193

/-!
# A028099: Expansion of 1/((1 - 3*x)*(1 - 8*x)*(1 - 9*x)*(1 - 10*x)).

The programs for A028099, the canonical program `A028099.P13576591729776143246` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028099 has offset 0).

The definition of A028099 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028099.P1391782388765886958

`(15*10^(n+3)-35*9^(n+3)+21*8^(n+3)-3^(n+3))/210`
-/

namespace A028099.P1391782388765886958
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((15 * 10 ^ (n + 3) : ℤ) - (35 * 9 ^ (n + 3) : ℤ) + (21 * 8 ^ (n + 3) : ℤ) - (3 ^ (n + 3) : ℤ) : ℚ) / 210

end

end A028099.P1391782388765886958

namespace A028099

/-- `(15*10^(n+3)-35*9^(n+3)+21*8^(n+3)-3^(n+3))/210` -/
def P1391782388765886958.Spec : Prop :=
  ∀ n, P1391782388765886958.a n = (A028099 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1391782388765886958.correct : P1391782388765886958.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028099] [A028099.P1391782388765886958.a, A028099.P13576591729776143246.a] [A018069, A018069.P13104928307275191755.a]

end A028099

/-! ## A028099.P13576591729776143246

`A018069(n)+9*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028099

/-- `A018069(n)+9*a(n-1)` -/
def P13576591729776143246.Spec : Prop :=
  ∀ n, P13576591729776143246.a n = A028099 n

theorem P13576591729776143246.correct : P13576591729776143246.Spec := by
  intro n
  simp only [A028099]

end A028099

/-! ## A028099.P16433041547869244606

`A018056(n)+10*a(n-1)` with `a(0)=1`
-/

namespace A028099.P16433041547869244606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A018056 n + 10 * a (n - 1)

end

end A028099.P16433041547869244606

namespace A028099

/-- `A018056(n)+10*a(n-1)` -/
def P16433041547869244606.Spec : Prop :=
  ∀ n, P16433041547869244606.a n = A028099 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16433041547869244606.correct : P16433041547869244606.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028099] [A028099.P16433041547869244606.a, A028099.P13576591729776143246.a] [A018056, A018056.P17713825640660678899.a, A018069, A018069.P13104928307275191755.a]

end A028099

/-! ## A028099.P10484376795660419916

`Δ[A021644(n)-A021634(n)]`
-/

namespace A028099.P10484376795660419916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021644 n - A021634 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028099.P10484376795660419916

namespace A028099

/-- `Δ[A021644(n)-A021634(n)]` -/
def P10484376795660419916.Spec : Prop :=
  ∀ n, P10484376795660419916.a n = A028099 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10484376795660419916.correct : P10484376795660419916.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028099] [A028099.P10484376795660419916.f1, A028099.P10484376795660419916.a, A028099.P13576591729776143246.a] [A018069, A018069.P13104928307275191755.a, A021634, A021634.P16953132023550520285.a, A021644, A021644.P16957184910095630328.a]

end A028099

/-! ## A028099.P1363331709213362731

`2*A028083(n)-A028079(n)`
-/

namespace A028099.P1363331709213362731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028083 n - A028079 n

end

end A028099.P1363331709213362731

namespace A028099

/-- `2*A028083(n)-A028079(n)` -/
def P1363331709213362731.Spec : Prop :=
  ∀ n, P1363331709213362731.a n = A028099 n

end A028099

/-! ## A028099.P3326489036844570521

`2*A028093(n)-A028090(n)`
-/

namespace A028099.P3326489036844570521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028093 n - A028090 n

end

end A028099.P3326489036844570521

namespace A028099

/-- `2*A028093(n)-A028090(n)` -/
def P3326489036844570521.Spec : Prop :=
  ∀ n, P3326489036844570521.a n = A028099 n

end A028099

/-! ## A028099.P2212531295770834060

`A018069(n+1)-A018056(n+1)`
-/

namespace A028099.P2212531295770834060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018069 (n + 1) - A018056 (n + 1)

end

end A028099.P2212531295770834060

namespace A028099

/-- `A018069(n+1)-A018056(n+1)` -/
def P2212531295770834060.Spec : Prop :=
  ∀ n, P2212531295770834060.a n = A028099 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2212531295770834060.correct : P2212531295770834060.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028099] [A028099.P2212531295770834060.a, A028099.P13576591729776143246.a] [A018056, A018056.P17713825640660678899.a, A018069, A018069.P13104928307275191755.a]

end A028099

/-! ## A028099.P10200297967751792085

`A028090(n)+A028093(n)-A028089(n)`
-/

namespace A028099.P10200297967751792085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028090 n + (A028093 n - A028089 n)

end

end A028099.P10200297967751792085

namespace A028099

/-- `A028090(n)+A028093(n)-A028089(n)` -/
def P10200297967751792085.Spec : Prop :=
  ∀ n, P10200297967751792085.a n = A028099 n

end A028099

/-! ## A028099.P11096662365768272835

`A018090(n+1)-A018069(n+1)`
-/

namespace A028099.P11096662365768272835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018090 (n + 1) - A018069 (n + 1)

end

end A028099.P11096662365768272835

namespace A028099

/-- `A018090(n+1)-A018069(n+1)` -/
def P11096662365768272835.Spec : Prop :=
  ∀ n, P11096662365768272835.a n = A028099 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11096662365768272835.correct : P11096662365768272835.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028099] [A028099.P11096662365768272835.a, A028099.P13576591729776143246.a] [A018069, A018069.P13104928307275191755.a, A018090, A018090.P11496031157990514494.a]

end A028099

/-! ## A028099.P13697960404720635416

`2*A028101(n)-A028106(n)`
-/

namespace A028099.P13697960404720635416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028101 n - A028106 n

end

end A028099.P13697960404720635416

namespace A028099

/-- `2*A028101(n)-A028106(n)` -/
def P13697960404720635416.Spec : Prop :=
  ∀ n, P13697960404720635416.a n = A028099 n

end A028099

