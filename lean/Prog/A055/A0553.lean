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
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A055300: Matrix inverse of triangle A055290(n+1,k).

The programs for A055300, there is no canonical definition to state claims against.
-/

/-! ## A055300.P3423307871618483660

`Δ[A087116(A325222(n))]`
-/

namespace A055300.P3423307871618483660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087116 (A325222 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A055300.P3423307871618483660

/-! ## A055300.P1946623447783948037

`Δ[A141256(A270880(n+1))]`
-/

namespace A055300.P1946623447783948037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141256 (A270880 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A055300.P1946623447783948037

/-! ## A055300.P4446127292784512277

`Δ[A334028(A114329(abs(1-n)))]`
-/

namespace A055300.P4446127292784512277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334028 (A114329 |1 - (n : ℤ)|.toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A055300.P4446127292784512277

/-! ## A055300.P4503427858422577122

`A082784(A115004(n+1))+A060096(n)`
-/

namespace A055300.P4503427858422577122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082784 (A115004 (n + 1)).toNat + A060096 n

end

end A055300.P4503427858422577122

/-! ## A055300.P13645463524458398731

`A294068(A049297(n+3))+A060096(n)`
-/

namespace A055300.P13645463524458398731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294068 (A049297 (n + 3)).toNat + A060096 n

end

end A055300.P13645463524458398731

/-!
# A055301: Column 2 of triangle A055300.

The programs for A055301, there is no canonical definition to state claims against.
-/

/-! ## A055301.P12784284981113082033

`A055300(∑[n]+2)`
-/

namespace A055301.P12784284981113082033
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055300 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A055301.P12784284981113082033

/-!
# A055302: Triangle of number of labeled rooted trees with n nodes and k leaves, n >= 1, 1 <= k <= n.

The programs for A055302, the canonical program `A055302.P5463381177564820720` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055302 has offset 1).

The definition of A055302 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1725 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A055302.P4401772831014159718

`(row(n)+1)*(((row(n)+1)/(col(n)+1)-1)*T(n-1,k-1)+T(n-1,k))` with `a(0)=1`
-/

namespace A055302.P4401772831014159718
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triRow n + 1 : ℚ) * (((SequenceMachineLib.triRow n + 1 : ℚ) / (SequenceMachineLib.triCol n + 1 : ℚ) - 1) * SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n)

end

end A055302.P4401772831014159718

namespace A055302

/-- `(row(n)+1)*(((row(n)+1)/(col(n)+1)-1)*T(n-1,k-1)+T(n-1,k))` -/
def P4401772831014159718.Spec : Prop :=
  ∀ n, P4401772831014159718.a n = (A055302 (n + 1) : ℚ)

end A055302

/-! ## A055302.P581835493432330690

`A106800(n)*A173333(n+1)`
-/

namespace A055302.P581835493432330690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106800 n * A173333 (n + 1)

end

end A055302.P581835493432330690

namespace A055302

/-- `A106800(n)*A173333(n+1)` -/
def P581835493432330690.Spec : Prop :=
  ∀ n, P581835493432330690.a n = A055302 (n + 1)

end A055302

/-! ## A055302.P14740829921037489216

`A094587(A080036(n))*A106800(n)`
-/

namespace A055302.P14740829921037489216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094587 (A080036 n).toNat * A106800 n

end

end A055302.P14740829921037489216

namespace A055302

/-- `A094587(A080036(n))*A106800(n)` -/
def P14740829921037489216.Spec : Prop :=
  ∀ n, P14740829921037489216.a n = A055302 (n + 1)

end A055302

/-! ## A055302.P5463381177564820720

`A131689(A061579(n))*A135278(n)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A055302

/-- `A131689(A061579(n))*A135278(n)` -/
def P5463381177564820720.Spec : Prop :=
  ∀ n, P5463381177564820720.a n = A055302 (n + 1)

theorem P5463381177564820720.correct : P5463381177564820720.Spec := by
  intro n
  simp only [A055302, Nat.add_sub_cancel]

end A055302

/-! ## A055302.P7439773853686317100

`A094587(A014132(n+1))*A106800(n)`
-/

namespace A055302.P7439773853686317100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094587 (A014132 (n + 1)).toNat * A106800 n

end

end A055302.P7439773853686317100

namespace A055302

/-- `A094587(A014132(n+1))*A106800(n)` -/
def P7439773853686317100.Spec : Prop :=
  ∀ n, P7439773853686317100.a n = A055302 (n + 1)

end A055302

/-! ## A055302.P17607062243688963790

`A048993(A061579(n))*A173333(n+1)`
-/

namespace A055302.P17607062243688963790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048993 (A061579 n).toNat * A173333 (n + 1)

end

end A055302.P17607062243688963790

namespace A055302

/-- `A048993(A061579(n))*A173333(n+1)` -/
def P17607062243688963790.Spec : Prop :=
  ∀ n, P17607062243688963790.a n = A055302 (n + 1)

end A055302

/-! ## A055302.P8122067230377672286

`A106800(n)*A181511(A038722(n+1))`
-/

namespace A055302.P8122067230377672286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106800 n * A181511 (A038722 (n + 1)).toNat

end

end A055302.P8122067230377672286

namespace A055302

/-- `A106800(n)*A181511(A038722(n+1))` -/
def P8122067230377672286.Spec : Prop :=
  ∀ n, P8122067230377672286.a n = A055302 (n + 1)

end A055302

/-! ## A055302.P13916834724498202301

`A007318(A014132(n+1))*A131689(A061579(n))`
-/

namespace A055302.P13916834724498202301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (A014132 (n + 1)).toNat * A131689 (A061579 n).toNat

end

end A055302.P13916834724498202301

namespace A055302

/-- `A007318(A014132(n+1))*A131689(A061579(n))` -/
def P13916834724498202301.Spec : Prop :=
  ∀ n, P13916834724498202301.a n = A055302 (n + 1)

end A055302

/-! ## A055302.P15581668742365011392

`A048993(A061579(n))*A181511(A038722(n+1))`
-/

namespace A055302.P15581668742365011392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048993 (A061579 n).toNat * A181511 (A038722 (n + 1)).toNat

end

end A055302.P15581668742365011392

namespace A055302

/-- `A048993(A061579(n))*A181511(A038722(n+1))` -/
def P15581668742365011392.Spec : Prop :=
  ∀ n, P15581668742365011392.a n = A055302 (n + 1)

end A055302

/-!
# A055303: Number of labeled rooted trees with n nodes and 2 leaves.

The programs for A055303, the canonical program `A055303.P11658278093285741313` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055303 has offset 3).

The definition of A055303 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055303.P11658278093285741313

`3*A001754(n+3)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A055303

/-- `3*A001754(n+3)` -/
def P11658278093285741313.Spec : Prop :=
  ∀ n, P11658278093285741313.a n = A055303 (n + 3)

theorem P11658278093285741313.correct : P11658278093285741313.Spec := by
  intro n
  simp only [A055303, Nat.add_sub_cancel]

end A055303

/-! ## A055303.P10490346399691080742

`(n+3)!*(n+1)*(n+2)/4`
-/

namespace A055303.P10490346399691080742
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 3) * (n + 1) * (n + 2) : ℚ) / 4

end

end A055303.P10490346399691080742

namespace A055303

/-- `(n+3)!*(n+1)*(n+2)/4` -/
def P10490346399691080742.Spec : Prop :=
  ∀ n, P10490346399691080742.a n = (A055303 (n + 3) : ℚ)

end A055303

/-! ## A055303.P11643672551975985616

`∑[1+n]*∏[n+3]`
-/

namespace A055303.P11643672551975985616
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (∏ j ∈ Finset.range (n + 1), f2 j)

end

end A055303.P11643672551975985616

namespace A055303

/-- `∑[1+n]*∏[n+3]` -/
def P11643672551975985616.Spec : Prop :=
  ∀ n, (P11643672551975985616.a n : ℤ) = A055303 (n + 3)

end A055303

/-! ## A055303.P11420400996859770207

`(n+3)!*∑[n+1]/2`
-/

namespace A055303.P11420400996859770207
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.factorial (n + 3) * (∑ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℚ) / 2

end

end A055303.P11420400996859770207

namespace A055303

/-- `(n+3)!*∑[n+1]/2` -/
def P11420400996859770207.Spec : Prop :=
  ∀ n, P11420400996859770207.a n = (A055303 (n + 3) : ℚ)

end A055303

/-! ## A055303.P9062597222313909590

`abs((n+3)!/Δ[4/(n+1)])`
-/

namespace A055303.P9062597222313909590
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(Nat.factorial (n + 3) : ℚ) / (f1 (n + 1) - f1 n)|

end

end A055303.P9062597222313909590

namespace A055303

/-- `abs((n+3)!/Δ[4/(n+1)])` -/
def P9062597222313909590.Spec : Prop :=
  ∀ n, P9062597222313909590.a n = (A055303 (n + 3) : ℚ)

end A055303

/-! ## A055303.P5168147111344485859

`(n+3)!/Δ[-(4/(n+1))]`
-/

namespace A055303.P5168147111344485859
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -(4 / (n + 1 : ℚ))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 3) : ℚ) / (f1 (n + 1) - f1 n)

end

end A055303.P5168147111344485859

namespace A055303

/-- `(n+3)!/Δ[-(4/(n+1))]` -/
def P5168147111344485859.Spec : Prop :=
  ∀ n, P5168147111344485859.a n = (A055303 (n + 3) : ℚ)

end A055303

/-! ## A055303.P8564595807096829760

`lcm(n+2, n+1)*∏[n+3]/2`
-/

namespace A055303.P8564595807096829760
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.lcm (n + 2) (n + 1) * (∏ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℚ) / 2

end

end A055303.P8564595807096829760

namespace A055303

/-- `lcm(n+2, n+1)*∏[n+3]/2` -/
def P8564595807096829760.Spec : Prop :=
  ∀ n, P8564595807096829760.a n = (A055303 (n + 3) : ℚ)

end A055303

/-! ## A055303.P12625355215700704336

`A200978(n+3)/2`
-/

namespace A055303.P12625355215700704336
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A200978 (n + 3) : ℚ) / 2

end

end A055303.P12625355215700704336

namespace A055303

/-- `A200978(n+3)/2` -/
def P12625355215700704336.Spec : Prop :=
  ∀ n, P12625355215700704336.a n = (A055303 (n + 3) : ℚ)

end A055303

/-! ## A055303.P3359150211765548469

`record[(n+1)*A185105(n+2)]`
-/

namespace A055303.P3359150211765548469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A185105 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055303.P3359150211765548469

namespace A055303

/-- `record[(n+1)*A185105(n+2)]` -/
def P3359150211765548469.Spec : Prop :=
  ∀ n, P3359150211765548469.a n = A055303 (n + 3)

end A055303

/-! ## A055303.P15872321759926161532

`A281881(A034856(n+2))`
-/

namespace A055303.P15872321759926161532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281881 (A034856 (n + 2)).toNat

end

end A055303.P15872321759926161532

namespace A055303

/-- `A281881(A034856(n+2))` -/
def P15872321759926161532.Spec : Prop :=
  ∀ n, P15872321759926161532.a n = A055303 (n + 3)

end A055303

/-!
# A055304: Number of labeled rooted trees with n nodes and 3 leaves.

The programs for A055304, the canonical program `A055304.P4115793359580215564` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055304 has offset 4).

The definition of A055304 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055304.P4115793359580215564

`(n+4)!*(n+1)*(n+2)*(n+3)*(3*(n+4)-8)/144`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055304

/-- `(n+4)!*(n+1)*(n+2)*(n+3)*(3*(n+4)-8)/144` -/
def P4115793359580215564.Spec : Prop :=
  ∀ n, P4115793359580215564.a n = (A055304 (n + 4) : ℚ)

end A055304

/-! ## A055304.P6764154430002904970

`∑[C(n+2, 2)*(n+1)]*∏[n+4]`
-/

namespace A055304.P6764154430002904970
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 2) 2 * (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (∏ j ∈ Finset.range (n + 1), f2 j)

end

end A055304.P6764154430002904970

namespace A055304

/-- `∑[C(n+2, 2)*(n+1)]*∏[n+4]` -/
def P6764154430002904970.Spec : Prop :=
  ∀ n, (P6764154430002904970.a n : ℤ) = A055304 (n + 4)

end A055304

/-! ## A055304.P10345197824705671241

`∏[4+n]*A001296(n+1)`
-/

namespace A055304.P10345197824705671241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A001296 (n + 1)

end

end A055304.P10345197824705671241

namespace A055304

/-- `∏[4+n]*A001296(n+1)` -/
def P10345197824705671241.Spec : Prop :=
  ∀ n, P10345197824705671241.a n = A055304 (n + 4)

end A055304

/-! ## A055304.P17833428951589726582

`(3*n+4)*A001755(n+4)`
-/

namespace A055304.P17833428951589726582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n + 4 : ℤ) * A001755 (n + 4)

end

end A055304.P17833428951589726582

namespace A055304

/-- `(3*n+4)*A001755(n+4)` -/
def P17833428951589726582.Spec : Prop :=
  ∀ n, P17833428951589726582.a n = A055304 (n + 4)

end A055304

/-! ## A055304.P2630049008579697036

`A055302(eq[3, col(n)])`
-/

namespace A055304.P2630049008579697036
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055302 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A055304.P2630049008579697036

namespace A055304

/-- `A055302(eq[3, col(n)])` -/
def P2630049008579697036.Spec : Prop :=
  ∀ n, P2630049008579697036.a n = A055304 (n + 4)

end A055304

/-!
# A055305: Number of labeled rooted trees with n nodes and 4 leaves.

The programs for A055305, there is no canonical definition to state claims against.
-/

/-! ## A055305.P17254724709924539833

`∏[n+5]*A001297(n+1)`
-/

namespace A055305.P17254724709924539833
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A001297 (n + 1)

end

end A055305.P17254724709924539833

/-! ## A055305.P14489436899786461043

`A055302(eq[4, col(n)])`
-/

namespace A055305.P14489436899786461043
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055302 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A055305.P14489436899786461043

/-!
# A055306: Number of labeled rooted trees with n nodes and 5 leaves.

The programs for A055306, there is no canonical definition to state claims against.
-/

/-! ## A055306.P18377568328296674343

`A055302(eq[4, col(n)-1])`
-/

namespace A055306.P18377568328296674343
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055302 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A055306.P18377568328296674343

/-!
# A055307: Number of labeled rooted trees with n nodes and 6 leaves.

The programs for A055307, there is no canonical definition to state claims against.
-/

/-! ## A055307.P7855089162926114759

`A055302(eq[6, col(n)])`
-/

namespace A055307.P7855089162926114759
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055302 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A055307.P7855089162926114759

/-!
# A055308: Number of labeled rooted trees with n nodes and 7 leaves.

The programs for A055308, there is no canonical definition to state claims against.
-/

/-! ## A055308.P14316060946808879794

`A055302(eq[7, A002262(n)])`
-/

namespace A055308.P14316060946808879794
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055302 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A055308.P14316060946808879794

/-!
# A055309: Number of labeled rooted trees with n nodes and 8 leaves.

The programs for A055309, there is no canonical definition to state claims against.
-/

/-! ## A055309.P139886095185119449

`A055302(eq[8, A002262(n)])`
-/

namespace A055309.P139886095185119449
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055302 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A055309.P139886095185119449

/-!
# A055310: Number of labeled rooted trees with n nodes and 9 leaves.

The programs for A055310, there is no canonical definition to state claims against.
-/

/-! ## A055310.P10613517097136769248

`A055302(eq[9, A002262(n)])`
-/

namespace A055310.P10613517097136769248
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055302 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A055310.P10613517097136769248

/-!
# A055314: Triangle T(n,k) read by rows: number of labeled trees with n nodes and k leaves, n >= 2, 2 <= k <= n.

The programs for A055314, the canonical program `A055314.P8455317680285198122` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055314 has offset 2).

The definition of A055314 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1672 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A055314.P5651705541213793730

`A106800(n)*A162995(n+1)`
-/

namespace A055314.P5651705541213793730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106800 n * A162995 (n + 1)

end

end A055314.P5651705541213793730

namespace A055314

/-- `A106800(n)*A162995(n+1)` -/
def P5651705541213793730.Spec : Prop :=
  ∀ n, P5651705541213793730.a n = A055314 (n + 2)

end A055314

/-! ## A055314.P8455317680285198122

`A048993(A061579(n))*A162995(n+1)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A055314

/-- `A048993(A061579(n))*A162995(n+1)` -/
def P8455317680285198122.Spec : Prop :=
  ∀ n, P8455317680285198122.a n = A055314 (n + 2)

theorem P8455317680285198122.correct : P8455317680285198122.Spec := by
  intro n
  simp only [A055314, Nat.add_sub_cancel]

end A055314

/-! ## A055314.P1721811858732417088

`A104712(2+n)*A131689(A061579(n))`
-/

namespace A055314.P1721811858732417088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104712 (2 + n) * A131689 (A061579 n).toNat

end

end A055314.P1721811858732417088

namespace A055314

/-- `A104712(2+n)*A131689(A061579(n))` -/
def P1721811858732417088.Spec : Prop :=
  ∀ n, P1721811858732417088.a n = A055314 (n + 2)

end A055314

/-! ## A055314.P8532178657809038904

`A055302(n+1)/A173333(n+1)*A162995(n+1)`
-/

namespace A055314.P8532178657809038904
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055302 (n + 1) : ℚ) / (A173333 (n + 1) : ℚ) * (A162995 (n + 1) : ℚ)

end

end A055314.P8532178657809038904

namespace A055314

/-- `A055302(n+1)/A173333(n+1)*A162995(n+1)` -/
def P8532178657809038904.Spec : Prop :=
  ∀ n, P8532178657809038904.a n = (A055314 (n + 2) : ℚ)

end A055314

/-! ## A055314.P51850963882410374

`A131689(A061579(n))*A135278(A014132(n+1))`
-/

namespace A055314.P51850963882410374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131689 (A061579 n).toNat * A135278 (A014132 (n + 1)).toNat

end

end A055314.P51850963882410374

namespace A055314

/-- `A131689(A061579(n))*A135278(A014132(n+1))` -/
def P51850963882410374.Spec : Prop :=
  ∀ n, P51850963882410374.a n = A055314 (n + 2)

end A055314

/-!
# A055315: Number of labeled trees with n nodes and 3 leaves.

The programs for A055315, the canonical program `A055315.P6419722245387254941` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055315 has offset 4).

The definition of A055315 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055315.P6419722245387254941

`(n+4)!*(n+1)*(n+2)/12`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055315

/-- `(n+4)!*(n+1)*(n+2)/12` -/
def P6419722245387254941.Spec : Prop :=
  ∀ n, P6419722245387254941.a n = (A055315 (n + 4) : ℚ)

end A055315

/-! ## A055315.P637825755416016397

`∑[1+n]*∏[n+4]`
-/

namespace A055315.P637825755416016397
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (∏ j ∈ Finset.range (n + 1), f2 j)

end

end A055315.P637825755416016397

namespace A055315

/-- `∑[1+n]*∏[n+4]` -/
def P637825755416016397.Spec : Prop :=
  ∀ n, (P637825755416016397.a n : ℤ) = A055315 (n + 4)

end A055315

/-! ## A055315.P15412803634369964729

`(n+4)!*∑[n+1]/6`
-/

namespace A055315.P15412803634369964729
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.factorial (n + 4) * (∑ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℚ) / 6

end

end A055315.P15412803634369964729

namespace A055315

/-- `(n+4)!*∑[n+1]/6` -/
def P15412803634369964729.Spec : Prop :=
  ∀ n, P15412803634369964729.a n = (A055315 (n + 4) : ℚ)

end A055315

/-! ## A055315.P14481542112812442095

`2^(log2(A216119(n+4))+1)`
-/

namespace A055315.P14481542112812442095
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 : ℝ) ^ (Real.logb 2 (A216119 (n + 4) : ℝ) + 1)

end

end A055315.P14481542112812442095

namespace A055315

/-- `2^(log2(A216119(n+4))+1)` -/
def P14481542112812442095.Spec : Prop :=
  ∀ n, P14481542112812442095.a n = (A055315 (n + 4) : ℝ)

end A055315

/-! ## A055315.P4783466457886980142

`4*(A005461(n+1)+1)-4`
-/

namespace A055315.P4783466457886980142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A005461 (n + 1) + 1) - 4

end

end A055315.P4783466457886980142

namespace A055315

/-- `4*(A005461(n+1)+1)-4` -/
def P4783466457886980142.Spec : Prop :=
  ∀ n, P4783466457886980142.a n = A055315 (n + 4)

end A055315

/-! ## A055315.P15748867882782306549

`record[A062137(A254047(n+1))*A254047(n+1)]`
-/

namespace A055315.P15748867882782306549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062137 (A254047 (n + 1)).toNat * A254047 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055315.P15748867882782306549

namespace A055315

/-- `record[A062137(A254047(n+1))*A254047(n+1)]` -/
def P15748867882782306549.Spec : Prop :=
  ∀ n, P15748867882782306549.a n = A055315 (n + 4)

end A055315

/-! ## A055315.P15717225227135679269

`A200979(n+4)/(2*(n+3))`
-/

namespace A055315.P15717225227135679269
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A200979 (n + 4) : ℚ) / (2 * (n + 3) : ℚ)

end

end A055315.P15717225227135679269

namespace A055315

/-- `A200979(n+4)/(2*(n+3))` -/
def P15717225227135679269.Spec : Prop :=
  ∀ n, P15717225227135679269.a n = (A055315 (n + 4) : ℚ)

end A055315

/-! ## A055315.P17700918909299800379

`A000537(n+1)*A001715(n+4)/A000217(n+1)`
-/

namespace A055315.P17700918909299800379
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000537 (n + 1) * A001715 (n + 4) : ℚ) / (A000217 (n + 1) : ℚ)

end

end A055315.P17700918909299800379

namespace A055315

/-- `A000537(n+1)*A001715(n+4)/A000217(n+1)` -/
def P17700918909299800379.Spec : Prop :=
  ∀ n, P17700918909299800379.a n = (A055315 (n + 4) : ℚ)

end A055315

/-! ## A055315.P18415508937652022081

`A055314(∑[n+2]+4)`
-/

namespace A055315.P18415508937652022081
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055314 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A055315.P18415508937652022081

namespace A055315

/-- `A055314(∑[n+2]+4)` -/
def P18415508937652022081.Spec : Prop :=
  ∀ n, P18415508937652022081.a n = A055315 (n + 4)

end A055315

/-!
# A055316: Number of labeled trees with n nodes and 4 leaves.

The programs for A055316, the canonical program `A055316.P13366547866585846828` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055316 has offset 5).

The definition of A055316 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055316.P13366547866585846828

`(n+5)!*(n+1)*(n+2)*(n+3)*(3*(n+5)-11)/576`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055316

/-- `(n+5)!*(n+1)*(n+2)*(n+3)*(3*(n+5)-11)/576` -/
def P13366547866585846828.Spec : Prop :=
  ∀ n, P13366547866585846828.a n = (A055316 (n + 5) : ℚ)

end A055316

/-! ## A055316.P5847290733948182787

`∏[n+5]*A001296(n+1)`
-/

namespace A055316.P5847290733948182787
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A001296 (n + 1)

end

end A055316.P5847290733948182787

namespace A055316

/-- `∏[n+5]*A001296(n+1)` -/
def P5847290733948182787.Spec : Prop :=
  ∀ n, P5847290733948182787.a n = A055316 (n + 5)

end A055316

/-! ## A055316.P17356754747482053065

`A055314(7+∑[n+3])`
-/

namespace A055316.P17356754747482053065
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055314 (7 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A055316.P17356754747482053065

namespace A055316

/-- `A055314(7+∑[n+3])` -/
def P17356754747482053065.Spec : Prop :=
  ∀ n, P17356754747482053065.a n = A055316 (n + 5)

end A055316

/-! ## A055316.P3267628960762763300

`A281944(Δ[A264443(n)])`
-/

namespace A055316.P3267628960762763300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281944 (f1 (n + 1) - f1 n).toNat

end

end A055316.P3267628960762763300

namespace A055316

/-- `A281944(Δ[A264443(n)])` -/
def P3267628960762763300.Spec : Prop :=
  ∀ n, P3267628960762763300.a n = A055316 (n + 5)

end A055316

/-!
# A055317: Number of labeled trees with n nodes and 5 leaves.

The programs for A055317, there is no canonical definition to state claims against.
-/

/-! ## A055317.P5694227422535674278

`∏[n+6]*A001297(n+1)`
-/

namespace A055317.P5694227422535674278
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A001297 (n + 1)

end

end A055317.P5694227422535674278

/-! ## A055317.P1991398933746637727

`6*∑[1+n]*A062194(n)`
-/

namespace A055317.P1991398933746637727
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A062194 n)

end

end A055317.P1991398933746637727

/-! ## A055317.P5210009511191246015

`C(n+6, 5)*∑[n+1]*A061206(n+1)`
-/

namespace A055317.P5210009511191246015
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.choose (n + 6) 5 * (∑ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℤ) * A061206 (n + 1)

end

end A055317.P5210009511191246015

/-! ## A055317.P10360075971144377023

`A055314(A155212(n)+13)`
-/

namespace A055317.P10360075971144377023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055314 (A155212 n + 13).toNat

end

end A055317.P10360075971144377023

/-!
# A055318: Number of labeled trees with n nodes and 6 leaves.

The programs for A055318, there is no canonical definition to state claims against.
-/

/-! ## A055318.P7536847265854397198

`A055314(A166136(n+4))`
-/

namespace A055318.P7536847265854397198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055314 (A166136 (n + 4)).toNat

end

end A055318.P7536847265854397198

/-!
# A055319: Number of labeled trees with n nodes and 7 leaves.

The programs for A055319, there is no canonical definition to state claims against.
-/

/-! ## A055319.P700527402093745315

`A055314(A167487(n+5))`
-/

namespace A055319.P700527402093745315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055314 (A167487 (n + 5)).toNat

end

end A055319.P700527402093745315

/-!
# A055320: Number of labeled trees with n nodes and 8 leaves.

The programs for A055320, there is no canonical definition to state claims against.
-/

/-! ## A055320.P2006739867858793979

`A055314(eq[13, A066657(n)])`
-/

namespace A055320.P2006739867858793979
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055314 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A055320.P2006739867858793979

/-!
# A055321: Number of labeled trees with n nodes and 9 leaves.

The programs for A055321, the canonical program `A055321.P773618571713243295` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055321 has offset 10).

The definition of A055321 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A055314, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A055321.P773618571713243295

`A055314(C(n+9, 2)+9)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A055321

/-- `A055314(C(n+9, 2)+9)` -/
def P773618571713243295.Spec : Prop :=
  ∀ n, P773618571713243295.a n = A055321 (n + 10)

theorem P773618571713243295.correct : P773618571713243295.Spec := by
  intro n
  simp only [A055321, Nat.add_sub_cancel]

end A055321

/-!
# A055322: Number of labeled trees with n nodes and 10 leaves.

The programs for A055322, there is no canonical definition to state claims against.
-/

/-! ## A055322.P11830042325650720404

`A055314(eq[11, A131818(n+1)])`
-/

namespace A055322.P11830042325650720404
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131818 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055314 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A055322.P11830042325650720404

/-!
# A055325: Matrix inverse of Euler's triangle A008292.

The programs for A055325, there is no canonical definition to state claims against.
-/

/-! ## A055325.P3504693084738117802

`(and(2, comp[∑[n]]+n)-1)*A162498(n+1)`
-/

namespace A055325.P3504693084738117802
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.land 2 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n) : ℤ) - 1) * A162498 (n + 1)

end

end A055325.P3504693084738117802

/-! ## A055325.P13317103491506625230

`A097807(n)*A162498(n+1)`
-/

namespace A055325.P13317103491506625230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097807 n * A162498 (n + 1)

end

end A055325.P13317103491506625230

/-! ## A055325.P12607207570484878584

`A033999(A025581(n))*A162498(n+1)`
-/

namespace A055325.P12607207570484878584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A025581 n).toNat * A162498 (n + 1)

end

end A055325.P12607207570484878584

/-! ## A055325.P4195812117767143295

`A033999(A051162(n))*A162498(n+1)`
-/

namespace A055325.P4195812117767143295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A051162 n).toNat * A162498 (n + 1)

end

end A055325.P4195812117767143295

/-! ## A055325.P14476924885994735468

`A004718(A130321(n))*A162498(n+1)`
-/

namespace A055325.P14476924885994735468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004718 (A130321 n).toNat * A162498 (n + 1)

end

end A055325.P14476924885994735468

/-!
# A055326: Column 1 of triangle A055325.

The programs for A055326, there is no canonical definition to state claims against.
-/

/-! ## A055326.P10598193786882906309

`A055325(∑[n]+1)`
-/

namespace A055326.P10598193786882906309
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055325 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A055326.P10598193786882906309

/-!
# A055327: Triangle of rooted identity trees with n nodes and k leaves.

The programs for A055327, there is no canonical definition to state claims against.
-/

/-! ## A055327.P15147958748454014563

`A301342(lt[0, A301342(n+1)]+1)`
-/

namespace A055327.P15147958748454014563
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301342 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301342 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1)

end

end A055327.P15147958748454014563

/-!
# A055328: Number of rooted identity trees with n nodes and 3 leaves.

The programs for A055328, the canonical program `A055328.P1637738930996698047` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055328 has offset 6).

The definition of A055328 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055328.P1637738930996698047

`ogf((1+2x)/(1-3x+2x^2+x^3-x^5-2x^6+3x^7-x^8))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055328

/-- `ogf((1+2x)/(1-3x+2x^2+x^3-x^5-2x^6+3x^7-x^8))` -/
def P1637738930996698047.Spec : Prop :=
  ∀ n, P1637738930996698047.a n = A055328 (n + 6)

theorem P1637738930996698047.correct : P1637738930996698047.Spec := by
  intro n
  simp only [A055328, Nat.add_sub_cancel]

end A055328

/-! ## A055328.P15199851487277721670

`∑[∑[∑[a(n-2)+(n+1)%3]]]` with `a(0)=1, a(1)=2`
-/

namespace A055328.P15199851487277721670
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f3 =>
  f3 (n - 2) + (n + 1) % 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055328.P15199851487277721670

namespace A055328

/-- `∑[∑[∑[a(n-2)+(n+1)%3]]]` -/
def P15199851487277721670.Spec : Prop :=
  ∀ n, (P15199851487277721670.a n : ℤ) = A055328 (n + 6)

end A055328

/-! ## A055328.P6331150479659809013

`A055364(n+5)+∑[∑[ceil(n/3)]]`
-/

namespace A055328.P6331150479659809013
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 3⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055364 (n + 5) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055328.P6331150479659809013

namespace A055328

/-- `A055364(n+5)+∑[∑[ceil(n/3)]]` -/
def P6331150479659809013.Spec : Prop :=
  ∀ n, P6331150479659809013.a n = A055328 (n + 6)

end A055328

/-! ## A055328.P12090893908663298879

`A032091(n+6)-A266769(n)`
-/

namespace A055328.P12090893908663298879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032091 (n + 6) - A266769 n

end

end A055328.P12090893908663298879

namespace A055328

/-- `A032091(n+6)-A266769(n)` -/
def P12090893908663298879.Spec : Prop :=
  ∀ n, P12090893908663298879.a n = A055328 (n + 6)

end A055328

/-! ## A055328.P11042988153340374513

`A001752(n+1)-A014125(n+1)`
-/

namespace A055328.P11042988153340374513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001752 (n + 1) - A014125 (n + 1)

end

end A055328.P11042988153340374513

namespace A055328

/-- `A001752(n+1)-A014125(n+1)` -/
def P11042988153340374513.Spec : Prop :=
  ∀ n, P11042988153340374513.a n = A055328 (n + 6)

end A055328

/-! ## A055328.P16374517556047432496

`A001752(n+1)-(A000601(n+1)+A000601(n))`
-/

namespace A055328.P16374517556047432496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001752 (n + 1) - (A000601 (n + 1) + A000601 n)

end

end A055328.P16374517556047432496

namespace A055328

/-- `A001752(n+1)-(A000601(n+1)+A000601(n))` -/
def P16374517556047432496.Spec : Prop :=
  ∀ n, P16374517556047432496.a n = A055328 (n + 6)

/-- Found by the tactic `common_recurrence`. -/
theorem P16374517556047432496.correct : P16374517556047432496.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055328, Nat.add_sub_cancel, A055328.P16374517556047432496.a, A055328.P1637738930996698047.a, A000601, A000601.P3823143030787112736.a, A001752, A001752.P12470666414723939498.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 2] [1, -3, 2, 1, 0, -1, -2, 3, -1] [1] [1, -3, 2, 1, 0, -1, -2, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -4, 5, 0, -5, 4, -1] [1, 1, 1] [1, -3, 2, 1, 0, -1, -2, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -2, 0, 1, 1, 0, -2, 1] [1, -1] [1, -3, 2, 1, 0, -1, -2, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -2, 0, 1, 1, 0, -2, 1] [1, -1] [1, -3, 2, 1, 0, -1, -2, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A055328

/-! ## A055328.P4071977102876960589

`∑[∑[∑[A105637(n+1)]]]`
-/

namespace A055328.P4071977102876960589
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105637 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055328.P4071977102876960589

namespace A055328

/-- `∑[∑[∑[A105637(n+1)]]]` -/
def P4071977102876960589.Spec : Prop :=
  ∀ n, P4071977102876960589.a n = A055328 (n + 6)

end A055328

/-! ## A055328.P17348274245488979117

`∑[∑[∑[A130481(n+1)-a(n-1)]]]` with `a(0)=1`
-/

namespace A055328.P17348274245488979117
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f3 =>
  A130481 (n + 1) - f3 (n - 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055328.P17348274245488979117

namespace A055328

/-- `∑[∑[∑[A130481(n+1)-a(n-1)]]]` -/
def P17348274245488979117.Spec : Prop :=
  ∀ n, P17348274245488979117.a n = A055328 (n + 6)

end A055328

/-! ## A055328.P8732158150079648580

`A181120(n+2)+A001752(n)`
-/

namespace A055328.P8732158150079648580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181120 (n + 2) + A001752 n

end

end A055328.P8732158150079648580

namespace A055328

/-- `A181120(n+2)+A001752(n)` -/
def P8732158150079648580.Spec : Prop :=
  ∀ n, P8732158150079648580.a n = A055328 (n + 6)

end A055328

/-! ## A055328.P6513083890698808760

`∑[∑[A108579(n+5)]]`
-/

namespace A055328.P6513083890698808760
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108579 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055328.P6513083890698808760

namespace A055328

/-- `∑[∑[A108579(n+5)]]` -/
def P6513083890698808760.Spec : Prop :=
  ∀ n, P6513083890698808760.a n = A055328 (n + 6)

end A055328

/-! ## A055328.P6155041252637045217

`∑[∑[A001399(2*n+1)-A069905(n+1)]]`
-/

namespace A055328.P6155041252637045217
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001399 (2 * n + 1) - A069905 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055328.P6155041252637045217

namespace A055328

/-- `∑[∑[A001399(2*n+1)-A069905(n+1)]]` -/
def P6155041252637045217.Spec : Prop :=
  ∀ n, P6155041252637045217.a n = A055328 (n + 6)

end A055328

/-! ## A055328.P14735831582287928312

`∑[∑[A001399(2*n+1)]-A181120(n+1)]`
-/

namespace A055328.P14735831582287928312
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001399 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A181120 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055328.P14735831582287928312

namespace A055328

/-- `∑[∑[A001399(2*n+1)]-A181120(n+1)]` -/
def P14735831582287928312.Spec : Prop :=
  ∀ n, P14735831582287928312.a n = A055328 (n + 6)

end A055328

/-! ## A055328.P236231939589199657

`∑[∑[A154958(2*n)+A002620(n+1)]]`
-/

namespace A055328.P236231939589199657
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154958 (2 * n) + A002620 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055328.P236231939589199657

namespace A055328

/-- `∑[∑[A154958(2*n)+A002620(n+1)]]` -/
def P236231939589199657.Spec : Prop :=
  ∀ n, P236231939589199657.a n = A055328 (n + 6)

end A055328

/-! ## A055328.P18062819852096025195

`∑[record[A254707(n)]]`
-/

namespace A055328.P18062819852096025195
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254707 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055328.P18062819852096025195

namespace A055328

/-- `∑[record[A254707(n)]]` -/
def P18062819852096025195.Spec : Prop :=
  ∀ n, P18062819852096025195.a n = A055328 (n + 6)

end A055328

/-! ## A055328.P7684798580818596130

`∑[A254707(2*n)]`
-/

namespace A055328.P7684798580818596130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254707 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055328.P7684798580818596130

namespace A055328

/-- `∑[A254707(2*n)]` -/
def P7684798580818596130.Spec : Prop :=
  ∀ n, P7684798580818596130.a n = A055328 (n + 6)

end A055328

/-! ## A055328.P17345512191665940057

`A254707(n+n)+a(n-1)` with `a(0)=1`
-/

namespace A055328.P17345512191665940057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A254707 (n + n) + a (n - 1)

end

end A055328.P17345512191665940057

namespace A055328

/-- `A254707(n+n)+a(n-1)` -/
def P17345512191665940057.Spec : Prop :=
  ∀ n, P17345512191665940057.a n = A055328 (n + 6)

end A055328

/-! ## A055328.P13904578166733836564

`∑[record[A254708(n)-A266755(n)]]`
-/

namespace A055328.P13904578166733836564
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254708 n - A266755 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055328.P13904578166733836564

namespace A055328

/-- `∑[record[A254708(n)-A266755(n)]]` -/
def P13904578166733836564.Spec : Prop :=
  ∀ n, P13904578166733836564.a n = A055328 (n + 6)

end A055328

/-! ## A055328.P1244215339136527586

`A254594(2*n+1)+A001752(n)`
-/

namespace A055328.P1244215339136527586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254594 (2 * n + 1) + A001752 n

end

end A055328.P1244215339136527586

namespace A055328

/-- `A254594(2*n+1)+A001752(n)` -/
def P1244215339136527586.Spec : Prop :=
  ∀ n, P1244215339136527586.a n = A055328 (n + 6)

end A055328

/-! ## A055328.P12162285715322096529

`A028291(2*n+1)-A028291(n)`
-/

namespace A055328.P12162285715322096529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028291 (2 * n + 1) - A028291 n

end

end A055328.P12162285715322096529

namespace A055328

/-- `A028291(2*n+1)-A028291(n)` -/
def P12162285715322096529.Spec : Prop :=
  ∀ n, P12162285715322096529.a n = A055328 (n + 6)

end A055328

/-! ## A055328.P6343048056925705408

`∑[A254708(2*n)-A266755(2*n)]`
-/

namespace A055328.P6343048056925705408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254708 (2 * n) - A266755 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055328.P6343048056925705408

namespace A055328

/-- `∑[A254708(2*n)-A266755(2*n)]` -/
def P6343048056925705408.Spec : Prop :=
  ∀ n, P6343048056925705408.a n = A055328 (n + 6)

end A055328

/-!
# A055329: Number of rooted identity trees with n nodes and 4 leaves.

The programs for A055329, the canonical program `A055329.P4317661680679463364` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055329 has offset 8).

The definition of A055329 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055329.P4317661680679463364

`ogf((2+5x+9x^2+8x^3+5x^4+x^6)/(1-3x+x^2+4x^3-3x^4+x^5-3x^6+3x^8-x^9+3x^10-4x^11-x^12+3x^13-x^14))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055329

/-- `ogf((2+5x+9x^2+8x^3+5x^4+x^6)/(1-3x+x^2+4x^3-3x^4+x^5-3x^6+3x^8-x^9+3x^10-4x^11-x^12+3x^13-x^14))` -/
def P4317661680679463364.Spec : Prop :=
  ∀ n, P4317661680679463364.a n = A055329 (n + 8)

theorem P4317661680679463364.correct : P4317661680679463364.Spec := by
  intro n
  simp only [A055329, Nat.add_sub_cancel]

end A055329

/-! ## A055329.P7018072863830668313

`A055327(A002620(n+7)+5)`
-/

namespace A055329.P7018072863830668313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055327 (A002620 (n + 7) + 5).toNat

end

end A055329.P7018072863830668313

namespace A055329

/-- `A055327(A002620(n+7)+5)` -/
def P7018072863830668313.Spec : Prop :=
  ∀ n, P7018072863830668313.a n = A055329 (n + 8)

end A055329

/-!
# A055330: Number of rooted identity trees with n nodes and 5 leaves.

The programs for A055330, there is no canonical definition to state claims against.
-/

/-! ## A055330.P5345909578705982364

`A055327(A002620(n+9)+6)`
-/

namespace A055330.P5345909578705982364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055327 (A002620 (n + 9) + 6).toNat

end

end A055330.P5345909578705982364

/-!
# A055331: Number of rooted identity trees with n nodes and 6 leaves.

The programs for A055331, there is no canonical definition to state claims against.
-/

/-! ## A055331.P5833363539904165362

`A055327(A002620(n+11)+7)`
-/

namespace A055331.P5833363539904165362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055327 (A002620 (n + 11) + 7).toNat

end

end A055331.P5833363539904165362

/-!
# A055332: Number of rooted identity trees with n nodes and 7 leaves.

The programs for A055332, there is no canonical definition to state claims against.
-/

/-! ## A055332.P4126125287175849181

`A055327(A002620(n+13)+8)`
-/

namespace A055332.P4126125287175849181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055327 (A002620 (n + 13) + 8).toNat

end

end A055332.P4126125287175849181

/-!
# A055333: Number of rooted identity trees with n nodes and 8 leaves.

The programs for A055333, there is no canonical definition to state claims against.
-/

/-! ## A055333.P11359672064437283812

`A055327(A002620(n+15)+9)`
-/

namespace A055333.P11359672064437283812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055327 (A002620 (n + 15) + 9).toNat

end

end A055333.P11359672064437283812

/-!
# A055334: Number of asymmetric (identity) trees with n nodes and k leaves.

The programs for A055334, there is no canonical definition to state claims against.
-/

/-! ## A055334.P8430099388387044657

`A326625(A008284(3*(n+1))*A369286(n))`
-/

namespace A055334.P8430099388387044657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326625 (A008284 (3 * (n + 1)) * A369286 n).toNat

end

end A055334.P8430099388387044657

/-! ## A055334.P1774553871424712837

`and(A000120(A172126(n+1)), A008622(n))`
-/

namespace A055334.P1774553871424712837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000120 (A172126 (n + 1)).toNat) (A008622 n)

end

end A055334.P1774553871424712837

/-! ## A055334.P13971443964010608722

`val(A131934(A038040(n+1)), A020481(n+2))`
-/

namespace A055334.P13971443964010608722
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A131934 (A038040 (n + 1)).toNat).toNat (A020481 (n + 2)).toNat

end

end A055334.P13971443964010608722

/-! ## A055334.P14457440378689948043

`and(A096841(n+1), A237053(A096841(n+1)))`
-/

namespace A055334.P14457440378689948043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A096841 (n + 1)) (A237053 (A096841 (n + 1)).toNat)

end

end A055334.P14457440378689948043

/-! ## A055334.P14783334659963313669

`A141097(2*n+1)+A010051(A316855(n+1))`
-/

namespace A055334.P14783334659963313669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141097 (2 * n + 1) + A010051 (A316855 (n + 1)).toNat

end

end A055334.P14783334659963313669

/-!
# A055335: Number of asymmetric (identity) trees with n nodes and 4 leaves.

The programs for A055335, the canonical program `A055335.P14511292252081625025` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055335 has offset 9).

The definition of A055335 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055335.P14511292252081625025

`ogf((1+x+2x^2-x^3)/(1-2x+x^3+2x^5-2x^6-x^8+2x^10-x^11))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055335

/-- `ogf((1+x+2x^2-x^3)/(1-2x+x^3+2x^5-2x^6-x^8+2x^10-x^11))` -/
def P14511292252081625025.Spec : Prop :=
  ∀ n, P14511292252081625025.a n = A055335 (n + 9)

theorem P14511292252081625025.correct : P14511292252081625025.Spec := by
  intro n
  simp only [A055335, Nat.add_sub_cancel]

end A055335

/-! ## A055335.P2295020288565395583

`∑[∑[A112689(n)+A008733(n)]]`
-/

namespace A055335.P2295020288565395583
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112689 n + A008733 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055335.P2295020288565395583

namespace A055335

/-- `∑[∑[A112689(n)+A008733(n)]]` -/
def P2295020288565395583.Spec : Prop :=
  ∀ n, P2295020288565395583.a n = A055335 (n + 9)

end A055335

/-! ## A055335.P9939896194801436419

`∑[A008804(n)+A005044(n+1)]`
-/

namespace A055335.P9939896194801436419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008804 n + A005044 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055335.P9939896194801436419

namespace A055335

/-- `∑[A008804(n)+A005044(n+1)]` -/
def P9939896194801436419.Spec : Prop :=
  ∀ n, P9939896194801436419.a n = A055335 (n + 9)

end A055335

/-! ## A055335.P7862727576503439057

`∑[A005044(n+1)+∑[A008642(n)]]`
-/

namespace A055335.P7862727576503439057
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008642 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005044 (n + 1) + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055335.P7862727576503439057

namespace A055335

/-- `∑[A005044(n+1)+∑[A008642(n)]]` -/
def P7862727576503439057.Spec : Prop :=
  ∀ n, P7862727576503439057.a n = A055335 (n + 9)

end A055335

/-! ## A055335.P15286977779573218502

`A026810(n+2)+∑[A008804(n)]`
-/

namespace A055335.P15286977779573218502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026810 (n + 2) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055335.P15286977779573218502

namespace A055335

/-- `A026810(n+2)+∑[A008804(n)]` -/
def P15286977779573218502.Spec : Prop :=
  ∀ n, P15286977779573218502.a n = A055335 (n + 9)

end A055335

/-! ## A055335.P9964951596892502274

`A029253(A016789(n))+∑[A008804(n)]`
-/

namespace A055335.P9964951596892502274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029253 (A016789 n).toNat + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055335.P9964951596892502274

namespace A055335

/-- `A029253(A016789(n))+∑[A008804(n)]` -/
def P9964951596892502274.Spec : Prop :=
  ∀ n, P9964951596892502274.a n = A055335 (n + 9)

end A055335

/-!
# A055336: Number of asymmetric (identity) trees with n nodes and 5 leaves.

The programs for A055336, there is no canonical definition to state claims against.
-/

/-! ## A055336.P3845199780813591390

`∑[A342752(A301150(n))]`
-/

namespace A055336.P3845199780813591390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342752 (A301150 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055336.P3845199780813591390

/-! ## A055336.P17915664578177880136

`A153977(n+1)+A113063(A132853(n))`
-/

namespace A055336.P17915664578177880136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153977 (n + 1) + A113063 (A132853 n).toNat

end

end A055336.P17915664578177880136

/-!
# A055337: Number of asymmetric (identity) trees with n nodes and 6 leaves.

The programs for A055337, there is no canonical definition to state claims against.
-/

/-! ## A055337.P12125088582953813558

`A055334(A002620(n+12)+2)`
-/

namespace A055337.P12125088582953813558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055334 (A002620 (n + 12) + 2).toNat

end

end A055337.P12125088582953813558

/-!
# A055340: Triangle read by rows: number of mobiles (circular rooted trees) with n nodes and k leaves.

The programs for A055340, there is no canonical definition to state claims against.
-/

/-! ## A055340.P8820634159136473049

`A301422(n+1)+A001842(A135138(A348710(n)))`
-/

namespace A055340.P8820634159136473049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301422 (n + 1) + A001842 (A135138 (A348710 n).toNat).toNat

end

end A055340.P8820634159136473049

/-!
# A055341: Number of mobiles (circular rooted trees) with n nodes and 3 leaves.

The programs for A055341, the canonical program `A055341.P11210922079578428670` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055341 has offset 4).

The definition of A055341 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055341.P11210922079578428670

`ogf((1+x^2+2x^3-x^4)/(1-3x+2x^2+x^3-x^5-2x^6+3x^7-x^8))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055341

/-- `ogf((1+x^2+2x^3-x^4)/(1-3x+2x^2+x^3-x^5-2x^6+3x^7-x^8))` -/
def P11210922079578428670.Spec : Prop :=
  ∀ n, P11210922079578428670.a n = A055341 (n + 4)

theorem P11210922079578428670.correct : P11210922079578428670.Spec := by
  intro n
  simp only [A055341, Nat.add_sub_cancel]

end A055341

/-! ## A055341.P7549878301276682191

`A055364(n+5)-∑[ceil(n/3)]`
-/

namespace A055341.P7549878301276682191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 3⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055364 (n + 5) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055341.P7549878301276682191

namespace A055341

/-- `A055364(n+5)-∑[ceil(n/3)]` -/
def P7549878301276682191.Spec : Prop :=
  ∀ n, P7549878301276682191.a n = A055341 (n + 4)

end A055341

/-! ## A055341.P9705933212925184688

`A181120(n)+A055278(n+4)`
-/

namespace A055341.P9705933212925184688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181120 n + A055278 (n + 4)

end

end A055341.P9705933212925184688

namespace A055341

/-- `A181120(n)+A055278(n+4)` -/
def P9705933212925184688.Spec : Prop :=
  ∀ n, P9705933212925184688.a n = A055341 (n + 4)

end A055341

/-! ## A055341.P13760666107867664914

`∑[∑[A117573(n)]-A008615(n)]`
-/

namespace A055341.P13760666107867664914
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117573 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A008615 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055341.P13760666107867664914

namespace A055341

/-- `∑[∑[A117573(n)]-A008615(n)]` -/
def P13760666107867664914.Spec : Prop :=
  ∀ n, P13760666107867664914.a n = A055341 (n + 4)

end A055341

/-! ## A055341.P15033471029397547221

`A055278(n+4)+∑[A069905(n)]`
-/

namespace A055341.P15033471029397547221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069905 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055278 (n + 4) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055341.P15033471029397547221

namespace A055341

/-- `A055278(n+4)+∑[A069905(n)]` -/
def P15033471029397547221.Spec : Prop :=
  ∀ n, P15033471029397547221.a n = A055341 (n + 4)

end A055341

/-! ## A055341.P6520101074243486019

`∑[∑[A008611(n)+A002620(n+1)]]`
-/

namespace A055341.P6520101074243486019
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 n + A002620 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055341.P6520101074243486019

namespace A055341

/-- `∑[∑[A008611(n)+A002620(n+1)]]` -/
def P6520101074243486019.Spec : Prop :=
  ∀ n, P6520101074243486019.a n = A055341 (n + 4)

end A055341

/-!
# A055342: Number of mobiles (circular rooted trees) with n nodes and 4 leaves.

The programs for A055342, the canonical program `A055342.P6430639280353227745` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055342 has offset 5).

The definition of A055342 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A055342.P6430639280353227745

`ogf((1+x+5x^2+6x^3+9x^4+5x^5+2x^6+2x^7-x^9)/(1-3x+x^2+4x^3-3x^4+x^5-3x^6+3x^8-x^9+3x^10-4x^11-x^12+3x^13-x^14))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055342

/-- `ogf((1+x+5x^2+6x^3+9x^4+5x^5+2x^6+2x^7-x^9)/(1-3x+x^2+4x^3-3x^4+x^5-3x^6+3x^8-x^9+3x^10-4x^11-x^12+3x^13-x^14))` -/
def P6430639280353227745.Spec : Prop :=
  ∀ n, P6430639280353227745.a n = A055342 (n + 5)

theorem P6430639280353227745.correct : P6430639280353227745.Spec := by
  intro n
  simp only [A055342, Nat.add_sub_cancel]

end A055342

/-! ## A055342.P5743518779024542974

`A055340(A056000(n)+14)`
-/

namespace A055342.P5743518779024542974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055340 (A056000 n + 14).toNat

end

end A055342.P5743518779024542974

namespace A055342

/-- `A055340(A056000(n)+14)` -/
def P5743518779024542974.Spec : Prop :=
  ∀ n, P5743518779024542974.a n = A055342 (n + 5)

end A055342

/-! ## A055342.P2959116572114894695

`record[A055340(A000217(n)+4)]`
-/

namespace A055342.P2959116572114894695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055340 (A000217 n + 4).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055342.P2959116572114894695

namespace A055342

/-- `record[A055340(A000217(n)+4)]` -/
def P2959116572114894695.Spec : Prop :=
  ∀ n, P2959116572114894695.a n = A055342 (n + 5)

end A055342

/-! ## A055342.P1599808465262770879

`record[A055340(A077169(n)-n)]`
-/

namespace A055342.P1599808465262770879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055340 (A077169 n - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055342.P1599808465262770879

namespace A055342

/-- `record[A055340(A077169(n)-n)]` -/
def P1599808465262770879.Spec : Prop :=
  ∀ n, P1599808465262770879.a n = A055342 (n + 5)

end A055342

/-!
# A055343: Number of mobiles (circular rooted trees) with n nodes and 5 leaves.

The programs for A055343, there is no canonical definition to state claims against.
-/

/-! ## A055343.P2600978765392594929

`record[A055340(A077169(n))]`
-/

namespace A055343.P2600978765392594929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055340 (A077169 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055343.P2600978765392594929

/-! ## A055343.P17371273755660955889

`A055340(A077169(n+6))`
-/

namespace A055343.P17371273755660955889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055340 (A077169 (n + 6)).toNat

end

end A055343.P17371273755660955889

/-!
# A055344: Number of mobiles (circular rooted trees) with n nodes and 6 leaves.

The programs for A055344, there is no canonical definition to state claims against.
-/

/-! ## A055344.P15043996377322770025

`A055340(A166136(n+5))`
-/

namespace A055344.P15043996377322770025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055340 (A166136 (n + 5)).toNat

end

end A055344.P15043996377322770025

/-! ## A055344.P14802176196303482522

`record[A055340(A060577(n)+10)]`
-/

namespace A055344.P14802176196303482522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055340 (A060577 n + 10).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055344.P14802176196303482522

/-!
# A055346: Number of mobiles (circular rooted trees) with n nodes and 8 leaves.

The programs for A055346, there is no canonical definition to state claims against.
-/

/-! ## A055346.P18141513115514762485

`A055340(A319159(n+10))`
-/

namespace A055346.P18141513115514762485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055340 (A319159 (n + 10)).toNat

end

end A055346.P18141513115514762485

/-!
# A055347: Matrix inverse of triangle A055340(n+1,k).

The programs for A055347, there is no canonical definition to state claims against.
-/

/-! ## A055347.P16516482555589425337

`A055288(n+1)-A185284(2*n+7)`
-/

namespace A055347.P16516482555589425337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055288 (n + 1) - A185284 (2 * n + 7)

end

end A055347.P16516482555589425337

/-! ## A055347.P11926620983191764941

`A055288(n+1)-A151755(A159287(n))`
-/

namespace A055347.P11926620983191764941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055288 (n + 1) - A151755 (A159287 n).toNat

end

end A055347.P11926620983191764941

/-! ## A055347.P4871494799735430837

`xor(A055288(n+1), A185284(A002125(n)))`
-/

namespace A055347.P4871494799735430837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A055288 (n + 1)) (A185284 (A002125 n).toNat)

end

end A055347.P4871494799735430837

/-! ## A055347.P14844529167751348341

`xor(A055288(n+1), A185284(A282504(n)))`
-/

namespace A055347.P14844529167751348341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A055288 (n + 1)) (A185284 (A282504 n).toNat)

end

end A055347.P14844529167751348341

/-! ## A055347.P14419871935063432536

`A055288(n+1)-A025443(A005179(n+1))`
-/

namespace A055347.P14419871935063432536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055288 (n + 1) - A025443 (A005179 (n + 1)).toNat

end

end A055347.P14419871935063432536

/-!
# A055348: Column 1 of triangle A055347.

The programs for A055348, there is no canonical definition to state claims against.
-/

/-! ## A055348.P2122229746616996865

`A055347(∑[n]+1)`
-/

namespace A055348.P2122229746616996865
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055347 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A055348.P2122229746616996865

/-!
# A055349: Triangle of labeled mobiles (circular rooted trees) with n nodes and k leaves.

The programs for A055349, the canonical program `A055349.P13330940911539192569` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055349 has offset 1).

The definition of A055349 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055349.P13330940911539192569

`(row(n)+1)*T(n-1,k)+(row(n)+1)*(row(n)-1)*T(n-1,k-1)/(col(n)+1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055349

/-- `(row(n)+1)*T(n-1,k)+(row(n)+1)*(row(n)-1)*T(n-1,k-1)/(col(n)+1)` -/
def P13330940911539192569.Spec : Prop :=
  ∀ n, P13330940911539192569.a n = (A055349 (n + 1) : ℚ)

end A055349

/-! ## A055349.P11964218025350148967

`abs(A054654(n)*A173333(n+1))`
-/

namespace A055349.P11964218025350148967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A054654 n * A173333 (n + 1)|

end

end A055349.P11964218025350148967

namespace A055349

/-- `abs(A054654(n)*A173333(n+1))` -/
def P11964218025350148967.Spec : Prop :=
  ∀ n, P11964218025350148967.a n = A055349 (n + 1)

end A055349

/-! ## A055349.P6762047722231290638

`A135278(n)*A225479(A061579(n))`
-/

namespace A055349.P6762047722231290638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135278 n * A225479 (A061579 n).toNat

end

end A055349.P6762047722231290638

namespace A055349

/-- `A135278(n)*A225479(A061579(n))` -/
def P6762047722231290638.Spec : Prop :=
  ∀ n, P6762047722231290638.a n = A055349 (n + 1)

end A055349

/-! ## A055349.P11022842752538512728

`A132393(A061579(n))*A173333(n+1)`
-/

namespace A055349.P11022842752538512728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132393 (A061579 n).toNat * A173333 (n + 1)

end

end A055349.P11022842752538512728

namespace A055349

/-- `A132393(A061579(n))*A173333(n+1)` -/
def P11022842752538512728.Spec : Prop :=
  ∀ n, P11022842752538512728.a n = A055349 (n + 1)

end A055349

/-! ## A055349.P7357172137923883270

`A094587(A080036(n))*A132393(A061579(n))`
-/

namespace A055349.P7357172137923883270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094587 (A080036 n).toNat * A132393 (A061579 n).toNat

end

end A055349.P7357172137923883270

namespace A055349

/-- `A094587(A080036(n))*A132393(A061579(n))` -/
def P7357172137923883270.Spec : Prop :=
  ∀ n, P7357172137923883270.a n = A055349 (n + 1)

end A055349

/-! ## A055349.P12810760645662572227

`A007318(A014132(n+1))*A225479(A061579(n))`
-/

namespace A055349.P12810760645662572227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (A014132 (n + 1)).toNat * A225479 (A061579 n).toNat

end

end A055349.P12810760645662572227

namespace A055349

/-- `A007318(A014132(n+1))*A225479(A061579(n))` -/
def P12810760645662572227.Spec : Prop :=
  ∀ n, P12810760645662572227.a n = A055349 (n + 1)

end A055349

/-!
# A055350: Number of labeled mobiles (circular rooted trees) with n nodes and 3 leaves.

The programs for A055350, the canonical program `A055350.P15027541098574469087` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055350 has offset 4).

The definition of A055350 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055350.P15027541098574469087

`(n+4)!*(n+3)*(n+2)*(n+1)*(3*(n+4)-4)/144`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055350

/-- `(n+4)!*(n+3)*(n+2)*(n+1)*(3*(n+4)-4)/144` -/
def P15027541098574469087.Spec : Prop :=
  ∀ n, P15027541098574469087.a n = (A055350 (n + 4) : ℚ)

end A055350

/-! ## A055350.P6760551067340136432

`(3*n+8)*A001755(n+4)`
-/

namespace A055350.P6760551067340136432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n + 8 : ℤ) * A001755 (n + 4)

end

end A055350.P6760551067340136432

namespace A055350

/-- `(3*n+8)*A001755(n+4)` -/
def P6760551067340136432.Spec : Prop :=
  ∀ n, P6760551067340136432.a n = A055350 (n + 4)

end A055350

/-! ## A055350.P3212359968388742333

`A001715(n+4)*A130534(A055998(n+1))`
-/

namespace A055350.P3212359968388742333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001715 (n + 4) * A130534 (A055998 (n + 1)).toNat

end

end A055350.P3212359968388742333

namespace A055350

/-- `A001715(n+4)*A130534(A055998(n+1))` -/
def P3212359968388742333.Spec : Prop :=
  ∀ n, P3212359968388742333.a n = A055350 (n + 4)

end A055350

/-! ## A055350.P16500098703166807110

`A001715(n+4)*A048994(A055998(n+2))`
-/

namespace A055350.P16500098703166807110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001715 (n + 4) * A048994 (A055998 (n + 2)).toNat

end

end A055350.P16500098703166807110

namespace A055350

/-- `A001715(n+4)*A048994(A055998(n+2))` -/
def P16500098703166807110.Spec : Prop :=
  ∀ n, P16500098703166807110.a n = A055350 (n + 4)

end A055350

/-! ## A055350.P1745770942368289331

`A055349(A167614(n+2))`
-/

namespace A055350.P1745770942368289331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055349 (A167614 (n + 2)).toNat

end

end A055350.P1745770942368289331

namespace A055350

/-- `A055349(A167614(n+2))` -/
def P1745770942368289331.Spec : Prop :=
  ∀ n, P1745770942368289331.a n = A055350 (n + 4)

end A055350

/-!
# A055351: Number of labeled mobiles (circular rooted trees) with n nodes and 4 leaves.

The programs for A055351, there is no canonical definition to state claims against.
-/

/-! ## A055351.P12271968258935875466

`A055349(A145018(n+5))`
-/

namespace A055351.P12271968258935875466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055349 (A145018 (n + 5)).toNat

end

end A055351.P12271968258935875466

/-!
# A055352: Number of labeled mobiles (circular rooted trees) with n nodes and 5 leaves.

The programs for A055352, there is no canonical definition to state claims against.
-/

/-! ## A055352.P4044038574440865429

`A055349(A167499(n+4))`
-/

namespace A055352.P4044038574440865429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055349 (A167499 (n + 4)).toNat

end

end A055352.P4044038574440865429

/-!
# A055353: Number of labeled mobiles (circular rooted trees) with n nodes and 6 leaves.

The programs for A055353, there is no canonical definition to state claims against.
-/

/-! ## A055353.P2649226883436875560

`A055349(eq[7, col(n)+1])`
-/

namespace A055353.P2649226883436875560
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055349 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A055353.P2649226883436875560

/-!
# A055354: Number of labeled mobiles (circular rooted trees) with n nodes and 7 leaves.

The programs for A055354, there is no canonical definition to state claims against.
-/

/-! ## A055354.P14768129933133468831

`A055349(A167487(n+6))`
-/

namespace A055354.P14768129933133468831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055349 (A167487 (n + 6)).toNat

end

end A055354.P14768129933133468831

/-!
# A055355: Number of labeled mobiles (circular rooted trees) with n nodes and 8 leaves.

The programs for A055355, there is no canonical definition to state claims against.
-/

/-! ## A055355.P3322518012900160800

`A055349(eq[8, A002262(n)])`
-/

namespace A055355.P3322518012900160800
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055349 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A055355.P3322518012900160800

/-!
# A055356: Triangle of increasing mobiles (circular rooted trees) with n nodes and k leaves.

The programs for A055356, the canonical program `A055356.P16470312364177252982` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055356 has offset 1).

The definition of A055356 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055356.P16470312364177252982

`(row(n)-1)*T(n-1,k-1)+(col(n)+1)*T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055356

/-- `(row(n)-1)*T(n-1,k-1)+(col(n)+1)*T(n-1,k)` -/
def P16470312364177252982.Spec : Prop :=
  ∀ n, P16470312364177252982.a n = A055356 (n + 1)

theorem P16470312364177252982.correct : P16470312364177252982.Spec := by
  intro n
  simp only [A055356, Nat.add_sub_cancel]

end A055356

/-! ## A055356.P2876032074724710596

`A321728(A048993(n))+A173018(n)`
-/

namespace A055356.P2876032074724710596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321728 (A048993 n).toNat + A173018 n

end

end A055356.P2876032074724710596

namespace A055356

/-- `A321728(A048993(n))+A173018(n)` -/
def P2876032074724710596.Spec : Prop :=
  ∀ n, P2876032074724710596.a n = A055356 (n + 1)

end A055356

/-! ## A055356.P16704459629749318213

`A343858(A245111(n))+A173018(n)`
-/

namespace A055356.P16704459629749318213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343858 (A245111 n).toNat + A173018 n

end

end A055356.P16704459629749318213

namespace A055356

/-- `A343858(A245111(n))+A173018(n)` -/
def P16704459629749318213.Spec : Prop :=
  ∀ n, P16704459629749318213.a n = A055356 (n + 1)

end A055356

/-! ## A055356.P12700015016753269293

`∑{d}[A294188(n), A003179(#)]`
-/

namespace A055356.P12700015016753269293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294188 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A003179 d

end

end A055356.P12700015016753269293

namespace A055356

/-- `∑{d}[A294188(n), A003179(#)]` -/
def P12700015016753269293.Spec : Prop :=
  ∀ n, P12700015016753269293.a n = A055356 (n + 1)

end A055356

/-! ## A055356.P11706484454917737220

`∑{d}[A294188(n), A322299(#)]`
-/

namespace A055356.P11706484454917737220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294188 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A322299 d

end

end A055356.P11706484454917737220

namespace A055356

/-- `∑{d}[A294188(n), A322299(#)]` -/
def P11706484454917737220.Spec : Prop :=
  ∀ n, P11706484454917737220.a n = A055356 (n + 1)

end A055356

/-!
# A055357: Number of increasing mobiles (circular rooted trees) with n nodes and 3 leaves.

The programs for A055357, the canonical program `A055357.P433229911096835163` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055357 has offset 4).

The definition of A055357 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055357.P10899896412637599792

`5*3^(n+3)/4-2^(n+4)*(n+5)/2+(n+4)²/2+1/4`
-/

namespace A055357.P10899896412637599792
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 * 3 ^ (n + 3) : ℚ) / 4 - (2 ^ (n + 4) * (n + 5) : ℚ) / 2 + ((n + 4) ^ 2 : ℚ) / 2 + (1 : ℚ) / 4

end

end A055357.P10899896412637599792

namespace A055357

/-- `5*3^(n+3)/4-2^(n+4)*(n+5)/2+(n+4)²/2+1/4` -/
def P10899896412637599792.Spec : Prop :=
  ∀ n, P10899896412637599792.a n = (A055357 (n + 4) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10899896412637599792.correct : P10899896412637599792.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055357, Nat.add_sub_cancel, A055357.P10899896412637599792.a, A055357.P433229911096835163.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A055357

/-! ## A055357.P433229911096835163

`ogf((2-2x-2x^2)/(1-10x+40x^2-82x^3+91x^4-52x^5+12x^6))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055357

/-- `ogf((2-2x-2x^2)/(1-10x+40x^2-82x^3+91x^4-52x^5+12x^6))` -/
def P433229911096835163.Spec : Prop :=
  ∀ n, P433229911096835163.a n = A055357 (n + 4)

theorem P433229911096835163.correct : P433229911096835163.Spec := by
  intro n
  simp only [A055357, Nat.add_sub_cancel]

end A055357

/-! ## A055357.P1394010946187195209

`A055356(A167614(n+2))`
-/

namespace A055357.P1394010946187195209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055356 (A167614 (n + 2)).toNat

end

end A055357.P1394010946187195209

namespace A055357

/-- `A055356(A167614(n+2))` -/
def P1394010946187195209.Spec : Prop :=
  ∀ n, P1394010946187195209.a n = A055357 (n + 4)

end A055357

/-!
# A055358: Number of increasing mobiles (circular rooted trees) with n nodes and 4 leaves.

The programs for A055358, there is no canonical definition to state claims against.
-/

/-! ## A055358.P14448811095445916695

`A055356(A155212(n)+12)`
-/

namespace A055358.P14448811095445916695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055356 (A155212 n + 12).toNat

end

end A055358.P14448811095445916695

/-!
# A055359: Number of increasing mobiles (circular rooted trees) with n nodes and 5 leaves.

The programs for A055359, there is no canonical definition to state claims against.
-/

/-! ## A055359.P6184293056057176684

`A055356(A167499(n+4))`
-/

namespace A055359.P6184293056057176684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055356 (A167499 (n + 4)).toNat

end

end A055359.P6184293056057176684

/-!
# A055360: Number of increasing mobiles (circular rooted trees) with n nodes and 6 leaves.

The programs for A055360, there is no canonical definition to state claims against.
-/

/-! ## A055360.P796486388264172077

`A055356(eq[6, A002262(n)])`
-/

namespace A055360.P796486388264172077
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055356 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A055360.P796486388264172077

/-!
# A055361: Number of increasing mobiles (circular rooted trees) with n nodes and 7 leaves.

The programs for A055361, there is no canonical definition to state claims against.
-/

/-! ## A055361.P5602668904607079789

`A055356(eq[7, A002262(n)])`
-/

namespace A055361.P5602668904607079789
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055356 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A055361.P5602668904607079789

/-!
# A055362: Number of increasing mobiles (circular rooted trees) with n nodes and 8 leaves.

The programs for A055362, there is no canonical definition to state claims against.
-/

/-! ## A055362.P15082472293713608789

`A055356(eq[8, A002262(n)])`
-/

namespace A055362.P15082472293713608789
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055356 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A055362.P15082472293713608789

/-!
# A055363: Triangle of asymmetric mobiles (circular rooted trees) with n nodes and k leaves.

The programs for A055363, there is no canonical definition to state claims against.
-/

/-! ## A055363.P210168486725811348

`A316771(A298221(n+2))`
-/

namespace A055363.P210168486725811348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316771 (A298221 (n + 2)).toNat

end

end A055363.P210168486725811348

/-! ## A055363.P1926782725932272457

`A274183(A309993(n+1))`
-/

namespace A055363.P1926782725932272457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274183 (A309993 (n + 1)).toNat

end

end A055363.P1926782725932272457

/-!
# A055364: Number of asymmetric mobiles (circular rooted trees) with n nodes and 3 leaves.

The programs for A055364, the canonical program `A055364.P2692979528995070623` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055364 has offset 5).

The definition of A055364 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055364.P2692979528995070623

`ogf((1+x+x^3)/(1-3x+2x^2+x^3-x^5-2x^6+3x^7-x^8))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055364

/-- `ogf((1+x+x^3)/(1-3x+2x^2+x^3-x^5-2x^6+3x^7-x^8))` -/
def P2692979528995070623.Spec : Prop :=
  ∀ n, P2692979528995070623.a n = A055364 (n + 5)

theorem P2692979528995070623.correct : P2692979528995070623.Spec := by
  intro n
  simp only [A055364, Nat.add_sub_cancel]

end A055364

/-! ## A055364.P9946798728147241076

`∑[∑[∑[floor((gcd(3, n)+n)/2)]]]`
-/

namespace A055364.P9946798728147241076
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.gcd 3 n + n : ℚ) / 2⌋

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055364.P9946798728147241076

namespace A055364

/-- `∑[∑[∑[floor((gcd(3, n)+n)/2)]]]` -/
def P9946798728147241076.Spec : Prop :=
  ∀ n, P9946798728147241076.a n = A055364 (n + 5)

end A055364

/-! ## A055364.P5298943217704686067

`∑[A181120(n)+A014125(n)]`
-/

namespace A055364.P5298943217704686067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181120 n + A014125 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055364.P5298943217704686067

namespace A055364

/-- `∑[A181120(n)+A014125(n)]` -/
def P5298943217704686067.Spec : Prop :=
  ∀ n, P5298943217704686067.a n = A055364 (n + 5)

end A055364

/-! ## A055364.P17742542375804889171

`A254874(n)+∑[A173196(n)]`
-/

namespace A055364.P17742542375804889171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173196 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254874 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055364.P17742542375804889171

namespace A055364

/-- `A254874(n)+∑[A173196(n)]` -/
def P17742542375804889171.Spec : Prop :=
  ∀ n, P17742542375804889171.a n = A055364 (n + 5)

end A055364

/-! ## A055364.P10359424408048674430

`A055341(n+4)+A001840(n)`
-/

namespace A055364.P10359424408048674430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055341 (n + 4) + A001840 n

end

end A055364.P10359424408048674430

namespace A055364

/-- `A055341(n+4)+A001840(n)` -/
def P10359424408048674430.Spec : Prop :=
  ∀ n, P10359424408048674430.a n = A055364 (n + 5)

/-- Found by the tactic `common_recurrence`. -/
theorem P10359424408048674430.correct : P10359424408048674430.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055364, Nat.add_sub_cancel, A055364.P10359424408048674430.a, A055364.P2692979528995070623.a, A001840, A001840.P3786168868741047916.a, A055341, A055341.P11210922079578428670.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 1, 0, 1] [1, -3, 2, 1, 0, -1, -2, 3, -1] [1] [1, -3, 2, 1, 0, -1, -2, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 4 - 4 = m by omega, show m + 5 - 4 = m + 1 by omega, show m + 6 - 4 = m + 2 by omega, show m + 7 - 4 = m + 3 by omega, show m + 8 - 4 = m + 4 by omega, show m + 9 - 4 = m + 5 by omega, show m + 10 - 4 = m + 6 by omega, show m + 11 - 4 = m + 7 by omega, show m + 12 - 4 = m + 8 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 0, 1, 2, -1] [1, -3, 2, 1, 0, -1, -2, 3, -1] [1] [1, -3, 2, 1, 0, -1, -2, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 1] [1, -2, 1, -1, 2, -1] [1, -1, -1, 1] [1, -3, 2, 1, 0, -1, -2, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A055364

/-! ## A055364.P7196271598440169276

`∑[∑[A211519(n+2)]]`
-/

namespace A055364.P7196271598440169276
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211519 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055364.P7196271598440169276

namespace A055364

/-- `∑[∑[A211519(n+2)]]` -/
def P7196271598440169276.Spec : Prop :=
  ∀ n, P7196271598440169276.a n = A055364 (n + 5)

end A055364

/-! ## A055364.P7085994305500711434

`A001752(n)-A181120(n+1)`
-/

namespace A055364.P7085994305500711434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001752 n - A181120 (n + 1)

end

end A055364.P7085994305500711434

namespace A055364

/-- `A001752(n)-A181120(n+1)` -/
def P7085994305500711434.Spec : Prop :=
  ∀ n, P7085994305500711434.a n = A055364 (n + 5)

end A055364

/-! ## A055364.P6634674391762523241

`∑[A001840(n+1)+∑[A002620(n+1)]]`
-/

namespace A055364.P6634674391762523241
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001840 (n + 1) + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055364.P6634674391762523241

namespace A055364

/-- `∑[A001840(n+1)+∑[A002620(n+1)]]` -/
def P6634674391762523241.Spec : Prop :=
  ∀ n, P6634674391762523241.a n = A055364 (n + 5)

end A055364

/-! ## A055364.P2945384189758564918

`A087811(n+2)+A001752(n)-A000601(n+1)`
-/

namespace A055364.P2945384189758564918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087811 (n + 2) + A001752 n - A000601 (n + 1)

end

end A055364.P2945384189758564918

namespace A055364

/-- `A087811(n+2)+A001752(n)-A000601(n+1)` -/
def P2945384189758564918.Spec : Prop :=
  ∀ n, P2945384189758564918.a n = A055364 (n + 5)

end A055364

/-! ## A055364.P7291187363051065924

`A181120(n+2)+A055278(n+4)`
-/

namespace A055364.P7291187363051065924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181120 (n + 2) + A055278 (n + 4)

end

end A055364.P7291187363051065924

namespace A055364

/-- `A181120(n+2)+A055278(n+4)` -/
def P7291187363051065924.Spec : Prop :=
  ∀ n, P7291187363051065924.a n = A055364 (n + 5)

end A055364

/-! ## A055364.P14661400736541057261

`∑[∑[A001399(2*n)-A069905(n+1)]]`
-/

namespace A055364.P14661400736541057261
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001399 (2 * n) - A069905 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055364.P14661400736541057261

namespace A055364

/-- `∑[∑[A001399(2*n)-A069905(n+1)]]` -/
def P14661400736541057261.Spec : Prop :=
  ∀ n, P14661400736541057261.a n = A055364 (n + 5)

end A055364

/-! ## A055364.P11593667919537790239

`∑[∑[A001399(2*n)]-A181120(n+1)]`
-/

namespace A055364.P11593667919537790239
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001399 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A181120 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055364.P11593667919537790239

namespace A055364

/-- `∑[∑[A001399(2*n)]-A181120(n+1)]` -/
def P11593667919537790239.Spec : Prop :=
  ∀ n, P11593667919537790239.a n = A055364 (n + 5)

end A055364

/-! ## A055364.P12681441216455939754

`∑[∑[A103221(2*n)+A002620(n+1)]]`
-/

namespace A055364.P12681441216455939754
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103221 (2 * n) + A002620 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055364.P12681441216455939754

namespace A055364

/-- `∑[∑[A103221(2*n)+A002620(n+1)]]` -/
def P12681441216455939754.Spec : Prop :=
  ∀ n, P12681441216455939754.a n = A055364 (n + 5)

end A055364

/-! ## A055364.P16105392011815766105

`∑[A266769(2*n)-∑[A069905(n+1)]]`
-/

namespace A055364.P16105392011815766105
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069905 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266769 (2 * n) - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055364.P16105392011815766105

namespace A055364

/-- `∑[A266769(2*n)-∑[A069905(n+1)]]` -/
def P16105392011815766105.Spec : Prop :=
  ∀ n, P16105392011815766105.a n = A055364 (n + 5)

end A055364

/-! ## A055364.P13188889355743719860

`∑[∑[A154958(2*n+1)+A002620(n+1)]]`
-/

namespace A055364.P13188889355743719860
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154958 (2 * n + 1) + A002620 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055364.P13188889355743719860

namespace A055364

/-- `∑[∑[A154958(2*n+1)+A002620(n+1)]]` -/
def P13188889355743719860.Spec : Prop :=
  ∀ n, P13188889355743719860.a n = A055364 (n + 5)

end A055364

/-! ## A055364.P953250462487505387

`∑[A008731(2*n)+∑[A008733(2*n+1)]]`
-/

namespace A055364.P953250462487505387
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008733 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008731 (2 * n) + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055364.P953250462487505387

namespace A055364

/-- `∑[A008731(2*n)+∑[A008733(2*n+1)]]` -/
def P953250462487505387.Spec : Prop :=
  ∀ n, P953250462487505387.a n = A055364 (n + 5)

end A055364

/-!
# A055365: Number of asymmetric mobiles (circular rooted trees) with n nodes and 4 leaves.

The programs for A055365, the canonical program `A055365.P10102616438933721210` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055365 has offset 6).

The definition of A055365 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055365.P10102616438933721210

`ogf((1+2x+5x^2+5x^3+7x^4+5x^5+3x^6+x^7+x^8)/(1-3x+x^2+4x^3-3x^4+x^5-3x^6+3x^8-x^9+3x^10-4x^11-x^12+3x^13-x^14))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055365

/-- `ogf((1+2x+5x^2+5x^3+7x^4+5x^5+3x^6+x^7+x^8)/(1-3x+x^2+4x^3-3x^4+x^5-3x^6+3x^8-x^9+3x^10-4x^11-x^12+3x^13-x^14))` -/
def P10102616438933721210.Spec : Prop :=
  ∀ n, P10102616438933721210.a n = A055365 (n + 6)

theorem P10102616438933721210.correct : P10102616438933721210.Spec := by
  intro n
  simp only [A055365, Nat.add_sub_cancel]

end A055365

/-! ## A055365.P8663703472111277518

`A055363(A145018(n+6))`
-/

namespace A055365.P8663703472111277518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055363 (A145018 (n + 6)).toNat

end

end A055365.P8663703472111277518

namespace A055365

/-- `A055363(A145018(n+6))` -/
def P8663703472111277518.Spec : Prop :=
  ∀ n, P8663703472111277518.a n = A055365 (n + 6)

end A055365

/-! ## A055365.P16618126957610758265

`record[A055363(A000124(n)+3)]`
-/

namespace A055365.P16618126957610758265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055363 (A000124 n + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055365.P16618126957610758265

namespace A055365

/-- `record[A055363(A000124(n)+3)]` -/
def P16618126957610758265.Spec : Prop :=
  ∀ n, P16618126957610758265.a n = A055365 (n + 6)

end A055365

/-! ## A055365.P9153777226721051098

`record[A055363(A027693(n)/2)]`
-/

namespace A055365.P9153777226721051098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055363 (SequenceMachineLib.roundAway ((A027693 n : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055365.P9153777226721051098

namespace A055365

/-- `record[A055363(A027693(n)/2)]` -/
def P9153777226721051098.Spec : Prop :=
  ∀ n, P9153777226721051098.a n = A055365 (n + 6)

end A055365

/-! ## A055365.P13718507737127354697

`record[A055363(A077169(n)-n)]`
-/

namespace A055365.P13718507737127354697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055363 (A077169 n - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055365.P13718507737127354697

namespace A055365

/-- `record[A055363(A077169(n)-n)]` -/
def P13718507737127354697.Spec : Prop :=
  ∀ n, P13718507737127354697.a n = A055365 (n + 6)

end A055365

/-!
# A055366: Number of asymmetric mobiles (circular rooted trees) with n nodes and 5 leaves.

The programs for A055366, there is no canonical definition to state claims against.
-/

/-! ## A055366.P15325539670078345283

`record[A055363(A077169(n))]`
-/

namespace A055366.P15325539670078345283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055363 (A077169 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055366.P15325539670078345283

/-! ## A055366.P2897592795073682147

`A055363(A167499(n+5))`
-/

namespace A055366.P2897592795073682147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055363 (A167499 (n + 5)).toNat

end

end A055366.P2897592795073682147

/-! ## A055366.P17259356283579749300

`record[A055363(A167499(A028310(n)))]`
-/

namespace A055366.P17259356283579749300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055363 (A167499 (A028310 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055366.P17259356283579749300

/-! ## A055366.P13702332031208295002

`record[A055363(A167499(A052938(n)))]`
-/

namespace A055366.P13702332031208295002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055363 (A167499 (A052938 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055366.P13702332031208295002

/-! ## A055366.P7547900520199224971

`record[A055363(A167499(A057979(n)))]`
-/

namespace A055366.P7547900520199224971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055363 (A167499 (A057979 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055366.P7547900520199224971

/-!
# A055367: Number of asymmetric mobiles (circular rooted trees) with n nodes and 6 leaves.

The programs for A055367, there is no canonical definition to state claims against.
-/

/-! ## A055367.P10187858388169667937

`A055363(A000124(n+7)+5)`
-/

namespace A055367.P10187858388169667937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055363 (A000124 (n + 7) + 5).toNat

end

end A055367.P10187858388169667937

/-! ## A055367.P4209110128046666211

`record[A055363(A167499(n+3)+1)]`
-/

namespace A055367.P4209110128046666211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055363 (A167499 (n + 3) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055367.P4209110128046666211

/-!
# A055368: Number of asymmetric mobiles (circular rooted trees) with n nodes and 7 leaves.

The programs for A055368, there is no canonical definition to state claims against.
-/

/-! ## A055368.P12679562990201042214

`A055363(A167614(n+7)+4)`
-/

namespace A055368.P12679562990201042214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055363 (A167614 (n + 7) + 4).toNat

end

end A055368.P12679562990201042214

/-!
# A055369: Number of asymmetric mobiles (circular rooted trees) with n nodes and 8 leaves.

The programs for A055369, there is no canonical definition to state claims against.
-/

/-! ## A055369.P17222833132289066345

`A055363(eq[9, A128227(n)])`
-/

namespace A055369.P17222833132289066345
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128227 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055363 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A055369.P17222833132289066345

/-! ## A055369.P12280196110699770945

`record[A055363(∑[A160755(n+1)+1])]`
-/

namespace A055369.P12280196110699770945
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160755 (n + 1) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055363 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055369.P12280196110699770945

/-!
# A055370: Matrix inverse of triangle A055363(n+2,k).

The programs for A055370, there is no canonical definition to state claims against.
-/

/-! ## A055370.P6444765280369496808

`A158454(n)-A294936(A316219(n+3))`
-/

namespace A055370.P6444765280369496808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158454 n - A294936 (A316219 (n + 3)).toNat

end

end A055370.P6444765280369496808

/-!
# A055371: Column 1 of triangle A055370.

The programs for A055371, there is no canonical definition to state claims against.
-/

/-! ## A055371.P17178408989171417760

`A055370(∑[n]+1)`
-/

namespace A055371.P17178408989171417760
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055370 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A055371.P17178408989171417760

/-!
# A055372: Invert transform of Pascal's triangle A007318.

The programs for A055372, the canonical program `A055372.P3710115892001001327` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055372 has offset 0).

The definition of A055372 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A055372.P6380166296369458747

`2*(T(n-1,k)+T(n-1,k-1))` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A055372.P6380166296369458747
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  2 * (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A055372.P6380166296369458747

namespace A055372

/-- `2*(T(n-1,k)+T(n-1,k-1))` -/
def P6380166296369458747.Spec : Prop :=
  ∀ n, (P6380166296369458747.a n : ℤ) = A055372 n

end A055372

/-! ## A055372.P10999186879759878709

`2*(T(n-1,k)-floor(-T(n-1,k-1)))` with `a(0)=1, a(1)=1, a(2)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A055372.P10999186879759878709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  2 * (SequenceMachineLib.triUp a n - (-SequenceMachineLib.triUpLeft a n))

end

end A055372.P10999186879759878709

namespace A055372

/-- `2*(T(n-1,k)-floor(-T(n-1,k-1)))` -/
def P10999186879759878709.Spec : Prop :=
  ∀ n, P10999186879759878709.a n = A055372 n

end A055372

/-! ## A055372.P10532539581856830637

`abs(Δ[2*(T(n-1,k)-T(n-1,k-1))])` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A055372.P10532539581856830637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1] fun n f1 =>
  2 * (SequenceMachineLib.triUp f1 n - SequenceMachineLib.triUpLeft f1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A055372.P10532539581856830637

namespace A055372

/-- `abs(Δ[2*(T(n-1,k)-T(n-1,k-1))])` -/
def P10532539581856830637.Spec : Prop :=
  ∀ n, P10532539581856830637.a n = A055372 n

end A055372

/-! ## A055372.P13777664306716109247

`T(n-1,k)+T(n-1,k-1)+T(n-1,k)+T(n-1,k-1)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A055372.P13777664306716109247
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A055372.P13777664306716109247

namespace A055372

/-- `T(n-1,k)+T(n-1,k-1)+T(n-1,k)+T(n-1,k-1)` -/
def P13777664306716109247.Spec : Prop :=
  ∀ n, (P13777664306716109247.a n : ℤ) = A055372 n

end A055372

/-! ## A055372.P6983887053414491489

`2*(T(n-1,k-1)-(T(n-1,k)-2*T(n-1,k)))` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A055372.P6983887053414491489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  2 * (SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triUp a n - 2 * SequenceMachineLib.triUp a n))

end

end A055372.P6983887053414491489

namespace A055372

/-- `2*(T(n-1,k-1)-(T(n-1,k)-2*T(n-1,k)))` -/
def P6983887053414491489.Spec : Prop :=
  ∀ n, P6983887053414491489.a n = A055372 n

end A055372

/-! ## A055372.P1154001031597328979

`2*(T(row(n)-1, col(n))+T(n-1,k-1))` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A055372.P1154001031597328979
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  2 * (SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 1) (SequenceMachineLib.triCol n : ℤ) + SequenceMachineLib.triUpLeft a n)

end

end A055372.P1154001031597328979

namespace A055372

/-- `2*(T(row(n)-1, col(n))+T(n-1,k-1))` -/
def P1154001031597328979.Spec : Prop :=
  ∀ n, (P1154001031597328979.a n : ℤ) = A055372 n

end A055372

/-! ## A055372.P3710115892001001327

`ceil(A038208(n)/2)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A055372

/-- `ceil(A038208(n)/2)` -/
def P3710115892001001327.Spec : Prop :=
  ∀ n, P3710115892001001327.a n = A055372 n

theorem P3710115892001001327.correct : P3710115892001001327.Spec := by
  intro n
  simp only [A055372]

end A055372

/-! ## A055372.P14846529012242167011

`(T(n-1,k)+T(n-1,k-1))*A046698(n)` with `a(0)=1`
-/

namespace A055372.P14846529012242167011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n) * A046698 n

end

end A055372.P14846529012242167011

namespace A055372

/-- `(T(n-1,k)+T(n-1,k-1))*A046698(n)` -/
def P14846529012242167011.Spec : Prop :=
  ∀ n, P14846529012242167011.a n = A055372 n

end A055372

/-! ## A055372.P3038418059053416860

`A038208(A028310(n))/2`
-/

namespace A055372.P3038418059053416860
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038208 (A028310 n).toNat : ℚ) / 2

end

end A055372.P3038418059053416860

namespace A055372

/-- `A038208(A028310(n))/2` -/
def P3038418059053416860.Spec : Prop :=
  ∀ n, P3038418059053416860.a n = (A055372 n : ℚ)

end A055372

/-! ## A055372.P14573736649231038382

`A038208(n)/A040000(n)`
-/

namespace A055372.P14573736649231038382
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038208 n : ℚ) / (A040000 n : ℚ)

end

end A055372.P14573736649231038382

namespace A055372

/-- `A038208(n)/A040000(n)` -/
def P14573736649231038382.Spec : Prop :=
  ∀ n, P14573736649231038382.a n = (A055372 n : ℚ)

end A055372

/-! ## A055372.P17562910637402450008

`A038208(A000007(n)+n)/2`
-/

namespace A055372.P17562910637402450008
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038208 (A000007 n + (n : ℤ)).toNat : ℚ) / 2

end

end A055372.P17562910637402450008

namespace A055372

/-- `A038208(A000007(n)+n)/2` -/
def P17562910637402450008.Spec : Prop :=
  ∀ n, P17562910637402450008.a n = (A055372 n : ℚ)

end A055372

/-! ## A055372.P4593445054807423407

`A038208(A000038(n)+n)/2`
-/

namespace A055372.P4593445054807423407
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038208 (A000038 n + (n : ℤ)).toNat : ℚ) / 2

end

end A055372.P4593445054807423407

namespace A055372

/-- `A038208(A000038(n)+n)/2` -/
def P4593445054807423407.Spec : Prop :=
  ∀ n, P4593445054807423407.a n = (A055372 n : ℚ)

end A055372

/-! ## A055372.P10885919276272419024

`A007318(n)*A011782(A003056(n))`
-/

namespace A055372.P10885919276272419024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A011782 (A003056 n).toNat

end

end A055372.P10885919276272419024

namespace A055372

/-- `A007318(n)*A011782(A003056(n))` -/
def P10885919276272419024.Spec : Prop :=
  ∀ n, P10885919276272419024.a n = A055372 n

end A055372

/-! ## A055372.P9615070957633577398

`A038208(n)/A014963(A001316(n))`
-/

namespace A055372.P9615070957633577398
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038208 n : ℚ) / (A014963 (A001316 n).toNat : ℚ)

end

end A055372.P9615070957633577398

namespace A055372

/-- `A038208(n)/A014963(A001316(n))` -/
def P9615070957633577398.Spec : Prop :=
  ∀ n, P9615070957633577398.a n = (A055372 n : ℚ)

end A055372

/-! ## A055372.P4642035723624479634

`A038208(n)/A020639(A008574(n))`
-/

namespace A055372.P4642035723624479634
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038208 n : ℚ) / (A020639 (A008574 n).toNat : ℚ)

end

end A055372.P4642035723624479634

namespace A055372

/-- `A038208(n)/A020639(A008574(n))` -/
def P4642035723624479634.Spec : Prop :=
  ∀ n, P4642035723624479634.a n = (A055372 n : ℚ)

end A055372

/-! ## A055372.P7035048626223336592

`A038208(n)/A020639(A234275(n))`
-/

namespace A055372.P7035048626223336592
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038208 n : ℚ) / (A020639 (A234275 n).toNat : ℚ)

end

end A055372.P7035048626223336592

namespace A055372

/-- `A038208(n)/A020639(A234275(n))` -/
def P7035048626223336592.Spec : Prop :=
  ∀ n, P7035048626223336592.a n = (A055372 n : ℚ)

end A055372

/-! ## A055372.P13681503293518987852

`A038208(n)/A341345(A008458(n))`
-/

namespace A055372.P13681503293518987852
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038208 n : ℚ) / (A341345 (A008458 n).toNat : ℚ)

end

end A055372.P13681503293518987852

namespace A055372

/-- `A038208(n)/A341345(A008458(n))` -/
def P13681503293518987852.Spec : Prop :=
  ∀ n, P13681503293518987852.a n = (A055372 n : ℚ)

end A055372

/-! ## A055372.P766779493744972714

`A007318(n)*A166444(A002024(n+1))`
-/

namespace A055372.P766779493744972714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A166444 (A002024 (n + 1)).toNat

end

end A055372.P766779493744972714

namespace A055372

/-- `A007318(n)*A166444(A002024(n+1))` -/
def P766779493744972714.Spec : Prop :=
  ∀ n, P766779493744972714.a n = A055372 n

end A055372

/-! ## A055372.P15411577277073985561

`A038208(n)/A020639(A002202(n+1))`
-/

namespace A055372.P15411577277073985561
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038208 n : ℚ) / (A020639 (A002202 (n + 1)).toNat : ℚ)

end

end A055372.P15411577277073985561

namespace A055372

/-- `A038208(n)/A020639(A002202(n+1))` -/
def P15411577277073985561.Spec : Prop :=
  ∀ n, P15411577277073985561.a n = (A055372 n : ℚ)

end A055372

/-! ## A055372.P4361718560714504545

`A097805(C(row(n)+2, 2)+col(n)+1)*A011782(row(n))`
-/

namespace A055372.P4361718560714504545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097805 (Nat.choose (SequenceMachineLib.triRow n + 2) 2 + (SequenceMachineLib.triCol n + 1)) * A011782 (SequenceMachineLib.triRow n)

end

end A055372.P4361718560714504545

namespace A055372

/-- `A097805(C(row(n)+2, 2)+col(n)+1)*A011782(row(n))` -/
def P4361718560714504545.Spec : Prop :=
  ∀ n, P4361718560714504545.a n = A055372 n

end A055372

/-!
# A055373: Invert transform applied twice to Pascal's triangle A007318.

The programs for A055373, the canonical program `A055373.P16770464216453307596` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055373 has offset 0).

The definition of A055373 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8580 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A055373.P6642809660580657354

`3*(T(n-1,k)+T(n-1,k-1))` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A055373.P6642809660580657354
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  3 * (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A055373.P6642809660580657354

namespace A055373

/-- `3*(T(n-1,k)+T(n-1,k-1))` -/
def P6642809660580657354.Spec : Prop :=
  ∀ n, (P6642809660580657354.a n : ℤ) = A055373 n

end A055373

/-! ## A055373.P12759549962174702441

`3*(2*T(n-1,k-1)-(T(n-1,k-1)-T(n-1,k)))` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A055373.P12759549962174702441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  3 * (2 * SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n))

end

end A055373.P12759549962174702441

namespace A055373

/-- `3*(2*T(n-1,k-1)-(T(n-1,k-1)-T(n-1,k)))` -/
def P12759549962174702441.Spec : Prop :=
  ∀ n, P12759549962174702441.a n = A055373 n

end A055373

/-! ## A055373.P17901018932080235289

`A007318(n)*A133494(row(n))`
-/

namespace A055373.P17901018932080235289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A133494 (SequenceMachineLib.triRow n)

end

end A055373.P17901018932080235289

namespace A055373

/-- `A007318(n)*A133494(row(n))` -/
def P17901018932080235289.Spec : Prop :=
  ∀ n, P17901018932080235289.a n = A055373 n

end A055373

/-! ## A055373.P16770464216453307596

`ceil(A038221(n)/3)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A055373

/-- `ceil(A038221(n)/3)` -/
def P16770464216453307596.Spec : Prop :=
  ∀ n, P16770464216453307596.a n = A055373 n

theorem P16770464216453307596.correct : P16770464216453307596.Spec := by
  intro n
  simp only [A055373]

end A055373

/-! ## A055373.P14209279769809667740

`A038221(A028310(n))/3`
-/

namespace A055373.P14209279769809667740
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038221 (A028310 n).toNat : ℚ) / 3

end

end A055373.P14209279769809667740

namespace A055373

/-- `A038221(A028310(n))/3` -/
def P14209279769809667740.Spec : Prop :=
  ∀ n, P14209279769809667740.a n = (A055373 n : ℚ)

end A055373

/-! ## A055373.P12927364212478851104

`A038221(n)/A122553(n)`
-/

namespace A055373.P12927364212478851104
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038221 n : ℚ) / (A122553 n : ℚ)

end

end A055373.P12927364212478851104

namespace A055373

/-- `A038221(n)/A122553(n)` -/
def P12927364212478851104.Spec : Prop :=
  ∀ n, P12927364212478851104.a n = (A055373 n : ℚ)

end A055373

/-! ## A055373.P16562302166176081687

`round(A000007(n)+A038221(n)/3)`
-/

namespace A055373.P16562302166176081687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A000007 n : ℚ) + (A038221 n : ℚ) / 3)

end

end A055373.P16562302166176081687

namespace A055373

/-- `round(A000007(n)+A038221(n)/3)` -/
def P16562302166176081687.Spec : Prop :=
  ∀ n, P16562302166176081687.a n = A055373 n

end A055373

/-! ## A055373.P1561733300829280594

`A038221(n)/A000032(A000032(C(2, n+2)))`
-/

namespace A055373.P1561733300829280594
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038221 n : ℚ) / (A000032 (A000032 (Nat.choose 2 (n + 2))).toNat : ℚ)

end

end A055373.P1561733300829280594

namespace A055373

/-- `A038221(n)/A000032(A000032(C(2, n+2)))` -/
def P1561733300829280594.Spec : Prop :=
  ∀ n, P1561733300829280594.a n = (A055373 n : ℚ)

end A055373

/-! ## A055373.P15227163139756711067

`A038221(n)/A014963(A048883(n))`
-/

namespace A055373.P15227163139756711067
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038221 n : ℚ) / (A014963 (A048883 n).toNat : ℚ)

end

end A055373.P15227163139756711067

namespace A055373

/-- `A038221(n)/A014963(A048883(n))` -/
def P15227163139756711067.Spec : Prop :=
  ∀ n, P15227163139756711067.a n = (A055373 n : ℚ)

end A055373

/-!
# A055374: Invert transform applied three times to Pascal's triangle A007318.

The programs for A055374, the canonical program `A055374.P14899419224268872403` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055374 has offset 0).

The definition of A055374 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6492 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A055374.P12063369101515617445

`4*(T(n-1,k)+T(n-1,k-1))` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A055374.P12063369101515617445
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  4 * (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A055374.P12063369101515617445

namespace A055374

/-- `4*(T(n-1,k)+T(n-1,k-1))` -/
def P12063369101515617445.Spec : Prop :=
  ∀ n, (P12063369101515617445.a n : ℤ) = A055374 n

end A055374

/-! ## A055374.P14899419224268872403

`round(A055372(n)/2*A137688(n))`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A055374

/-- `round(A055372(n)/2*A137688(n))` -/
def P14899419224268872403.Spec : Prop :=
  ∀ n, P14899419224268872403.a n = A055374 n

theorem P14899419224268872403.correct : P14899419224268872403.Spec := by
  intro n
  simp only [A055374]

end A055374

/-! ## A055374.P15451020090575360011

`A055372(n)*A137688(round(n-sqrt(2*n)))`
-/

namespace A055374.P15451020090575360011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055372 n * A137688 (SequenceMachineLib.roundAway ((n : ℝ) - Real.sqrt (2 * n : ℝ))).toNat

end

end A055374.P15451020090575360011

namespace A055374

/-- `A055372(n)*A137688(round(n-sqrt(2*n)))` -/
def P15451020090575360011.Spec : Prop :=
  ∀ n, P15451020090575360011.a n = A055374 n

end A055374

/-! ## A055374.P13170975127406794645

`A011782(A003056(n))*A055372(n)`
-/

namespace A055374.P13170975127406794645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A003056 n).toNat * A055372 n

end

end A055374.P13170975127406794645

namespace A055374

/-- `A011782(A003056(n))*A055372(n)` -/
def P13170975127406794645.Spec : Prop :=
  ∀ n, P13170975127406794645.a n = A055374 n

end A055374

/-! ## A055374.P7792442802371344556

`A011782(A003056(n))²*A007318(n)`
-/

namespace A055374.P7792442802371344556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A003056 n).toNat ^ 2 * A007318 n

end

end A055374.P7792442802371344556

namespace A055374

/-- `A011782(A003056(n))²*A007318(n)` -/
def P7792442802371344556.Spec : Prop :=
  ∀ n, P7792442802371344556.a n = A055374 n

end A055374

/-! ## A055374.P15650422549174583643

`A055372(n)/A007318(n)*A055372(n)`
-/

namespace A055374.P15650422549174583643
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055372 n : ℚ) / (A007318 n : ℚ) * (A055372 n : ℚ)

end

end A055374.P15650422549174583643

namespace A055374

/-- `A055372(n)/A007318(n)*A055372(n)` -/
def P15650422549174583643.Spec : Prop :=
  ∀ n, P15650422549174583643.a n = (A055374 n : ℚ)

end A055374

/-! ## A055374.P3394323310107521330

`A166444(A002024(n+1))²*A007318(n)`
-/

namespace A055374.P3394323310107521330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166444 (A002024 (n + 1)).toNat ^ 2 * A007318 n

end

end A055374.P3394323310107521330

namespace A055374

/-- `A166444(A002024(n+1))²*A007318(n)` -/
def P3394323310107521330.Spec : Prop :=
  ∀ n, P3394323310107521330.a n = A055374 n

end A055374

/-! ## A055374.P8438243995445581479

`A055372(n)/Δ[A102363(n)]*A055372(n)`
-/

namespace A055374.P8438243995445581479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055372 n : ℚ) / (f1 (n + 1) - f1 n : ℚ) * (A055372 n : ℚ)

end

end A055374.P8438243995445581479

namespace A055374

/-- `A055372(n)/Δ[A102363(n)]*A055372(n)` -/
def P8438243995445581479.Spec : Prop :=
  ∀ n, P8438243995445581479.a n = (A055374 n : ℚ)

end A055374

/-! ## A055374.P1680016422106669907

`ceil(A038234(n)/4)`
-/

namespace A055374.P1680016422106669907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A038234 n : ℚ) / 4⌉

end

end A055374.P1680016422106669907

namespace A055374

/-- `ceil(A038234(n)/4)` -/
def P1680016422106669907.Spec : Prop :=
  ∀ n, P1680016422106669907.a n = A055374 n

end A055374

/-! ## A055374.P18351990345753513655

`A038234(n)/A123932(n)`
-/

namespace A055374.P18351990345753513655
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038234 n : ℚ) / (A123932 n : ℚ)

end

end A055374.P18351990345753513655

namespace A055374

/-- `A038234(n)/A123932(n)` -/
def P18351990345753513655.Spec : Prop :=
  ∀ n, P18351990345753513655.a n = (A055374 n : ℚ)

end A055374

/-! ## A055374.P398307734500301199

`A038234(n)/(2-A000007(n))²`
-/

namespace A055374.P398307734500301199
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038234 n : ℚ) / ((2 - A000007 n) ^ 2 : ℚ)

end

end A055374.P398307734500301199

namespace A055374

/-- `A038234(n)/(2-A000007(n))²` -/
def P398307734500301199.Spec : Prop :=
  ∀ n, P398307734500301199.a n = (A055374 n : ℚ)

end A055374

/-! ## A055374.P2907404724363954179

`A038234(n)/A020639(A103517(n))²`
-/

namespace A055374.P2907404724363954179
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038234 n : ℚ) / (A020639 (A103517 n).toNat ^ 2 : ℚ)

end

end A055374.P2907404724363954179

namespace A055374

/-- `A038234(n)/A020639(A103517(n))²` -/
def P2907404724363954179.Spec : Prop :=
  ∀ n, P2907404724363954179.a n = (A055374 n : ℚ)

end A055374

/-! ## A055374.P16113003622718734776

`A055372(n)²/A007318(n)`
-/

namespace A055374.P16113003622718734776
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055372 n ^ 2 : ℚ) / (A007318 n : ℚ)

end

end A055374.P16113003622718734776

namespace A055374

/-- `A055372(n)²/A007318(n)` -/
def P16113003622718734776.Spec : Prop :=
  ∀ n, P16113003622718734776.a n = (A055374 n : ℚ)

end A055374

/-! ## A055374.P5239657415251356291

`A055372(n)²/Δ[A102363(n)]`
-/

namespace A055374.P5239657415251356291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055372 n ^ 2 : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A055374.P5239657415251356291

namespace A055374

/-- `A055372(n)²/Δ[A102363(n)]` -/
def P5239657415251356291.Spec : Prop :=
  ∀ n, P5239657415251356291.a n = (A055374 n : ℚ)

end A055374

/-! ## A055374.P14153161639544171378

`A000010(A137688(n))²*A007318(n)`
-/

namespace A055374.P14153161639544171378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A137688 n).toNat ^ 2 * A007318 n

end

end A055374.P14153161639544171378

namespace A055374

/-- `A000010(A137688(n))²*A007318(n)` -/
def P14153161639544171378.Spec : Prop :=
  ∀ n, P14153161639544171378.a n = A055374 n

end A055374

/-! ## A055374.P10698849672025282349

`A000010(Δ[A007664(n)])*A055372(n)`
-/

namespace A055374.P10698849672025282349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (f1 (n + 1) - f1 n).toNat * A055372 n

end

end A055374.P10698849672025282349

namespace A055374

/-- `A000010(Δ[A007664(n)])*A055372(n)` -/
def P10698849672025282349.Spec : Prop :=
  ∀ n, P10698849672025282349.a n = A055374 n

end A055374

/-! ## A055374.P6733730804856195782

`A007318(n)*A000463(A137688(n))`
-/

namespace A055374.P6733730804856195782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A000463 (A137688 n).toNat

end

end A055374.P6733730804856195782

namespace A055374

/-- `A007318(n)*A000463(A137688(n))` -/
def P6733730804856195782.Spec : Prop :=
  ∀ n, P6733730804856195782.a n = A055374 n

end A055374

/-!
# A055375: Euler transform of Pascal's triangle A007318.

The programs for A055375, there is no canonical definition to state claims against.
-/

/-! ## A055375.P6163367908820499948

`A008621(A141402(n)%A141405(n+1))`
-/

namespace A055375.P6163367908820499948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (Int.tmod (A141402 n) (A141405 (n + 1))).toNat

end

end A055375.P6163367908820499948

/-! ## A055375.P17572419076001200200

`or(A079025(n), A393054(A398429(n+1)))`
-/

namespace A055375.P17572419076001200200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A079025 n) (A393054 (A398429 (n + 1)).toNat)

end

end A055375.P17572419076001200200

/-! ## A055375.P9428369673745551544

`A226764(A219704(n+1)*A296725(n+1))`
-/

namespace A055375.P9428369673745551544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226764 (A219704 (n + 1) * A296725 (n + 1)).toNat

end

end A055375.P9428369673745551544

/-! ## A055375.P16035161110600720950

`A035985(A059036(n)%A325780(3*n+4))`
-/

namespace A055375.P16035161110600720950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035985 (Int.tmod (A059036 n) (A325780 (3 * n + 4))).toNat

end

end A055375.P16035161110600720950

/-! ## A055375.P873468006824552291

`A091533(n)-A184946(A344182(n))`
-/

namespace A055375.P873468006824552291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091533 n - A184946 (A344182 n).toNat

end

end A055375.P873468006824552291

/-!
# A055376: CIK transform of Pascal's triangle A007318.

The programs for A055376, there is no canonical definition to state claims against.
-/

/-! ## A055376.P13599153460061733713

`A218007(A227594(n+1))-2`
-/

namespace A055376.P13599153460061733713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218007 (A227594 (n + 1)).toNat - 2

end

end A055376.P13599153460061733713

/-! ## A055376.P4192541308283382532

`A206958(A207015(n+1))+A071068(A038208(n))`
-/

namespace A055376.P4192541308283382532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206958 (A207015 (n + 1)).toNat + A071068 (A038208 n).toNat

end

end A055376.P4192541308283382532

/-! ## A055376.P16641783610594574440

`A046042(A189814(n+1))%A137541(n+1)`
-/

namespace A055376.P16641783610594574440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A046042 (A189814 (n + 1)).toNat) (A137541 (n + 1))

end

end A055376.P16641783610594574440

/-! ## A055376.P2134059583976374710

`A181834(A059797(n))`
-/

namespace A055376.P2134059583976374710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181834 (A059797 n).toNat

end

end A055376.P2134059583976374710

/-!
# A055377: a(n) = largest prime <= n/2.

The programs for A055377, the canonical program `A055377.P14568606601197756608` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055377 has offset 4).

The definition of A055377 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A055377.P11617866508249518136

`A007917(2+floor(n/2))`
-/

namespace A055377.P11617866508249518136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007917 (2 + ⌊(n : ℚ) / 2⌋).toNat

end

end A055377.P11617866508249518136

namespace A055377

/-- `A007917(2+floor(n/2))` -/
def P11617866508249518136.Spec : Prop :=
  ∀ n, P11617866508249518136.a n = A055377 (n + 4)

end A055377

/-! ## A055377.P12955381076222320425

`A151799(3+floor(n/2))`
-/

namespace A055377.P12955381076222320425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (3 + ⌊(n : ℚ) / 2⌋).toNat

end

end A055377.P12955381076222320425

namespace A055377

/-- `A151799(3+floor(n/2))` -/
def P12955381076222320425.Spec : Prop :=
  ∀ n, P12955381076222320425.a n = A055377 (n + 4)

end A055377

/-! ## A055377.P14317714238701782598

`A060308(A128929(n+4))`
-/

namespace A055377.P14317714238701782598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060308 (A128929 (n + 4)).toNat

end

end A055377.P14317714238701782598

namespace A055377

/-- `A060308(A128929(n+4))` -/
def P14317714238701782598.Spec : Prop :=
  ∀ n, P14317714238701782598.a n = A055377 (n + 4)

end A055377

/-! ## A055377.P14568606601197756608

`A000040(A000720(ceil((n+3)/2)))`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A055377

/-- `A000040(A000720(ceil((n+3)/2)))` -/
def P14568606601197756608.Spec : Prop :=
  ∀ n, P14568606601197756608.a n = A055377 (n + 4)

theorem P14568606601197756608.correct : P14568606601197756608.Spec := by
  intro n
  simp only [A055377, Nat.add_sub_cancel]

end A055377

/-! ## A055377.P8829354829783954855

`A000040(A056172(n+4))`
-/

namespace A055377.P8829354829783954855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A056172 (n + 4)).toNat

end

end A055377.P8829354829783954855

namespace A055377

/-- `A000040(A056172(n+4))` -/
def P8829354829783954855.Spec : Prop :=
  ∀ n, P8829354829783954855.a n = A055377 (n + 4)

end A055377

/-! ## A055377.P6915546505233394650

`A136548(3+floor(n/2))`
-/

namespace A055377.P6915546505233394650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136548 (3 + ⌊(n : ℚ) / 2⌋).toNat

end

end A055377.P6915546505233394650

namespace A055377

/-- `A136548(3+floor(n/2))` -/
def P6915546505233394650.Spec : Prop :=
  ∀ n, P6915546505233394650.a n = A055377 (n + 4)

end A055377

/-! ## A055377.P9283069934800296065

`A000040(A055679(n+4))`
-/

namespace A055377.P9283069934800296065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A055679 (n + 4)).toNat

end

end A055377.P9283069934800296065

namespace A055377

/-- `A000040(A055679(n+4))` -/
def P9283069934800296065.Spec : Prop :=
  ∀ n, P9283069934800296065.a n = A055377 (n + 4)

end A055377

/-! ## A055377.P1713641643335977752

`A357980(A109763(n+3))`
-/

namespace A055377.P1713641643335977752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357980 (A109763 (n + 3)).toNat

end

end A055377.P1713641643335977752

namespace A055377

/-- `A357980(A109763(n+3))` -/
def P1713641643335977752.Spec : Prop :=
  ∀ n, P1713641643335977752.a n = A055377 (n + 4)

end A055377

/-! ## A055377.P5230735603957221710

`A139421(A267460(n+1))`
-/

namespace A055377.P5230735603957221710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139421 (A267460 (n + 1)).toNat

end

end A055377.P5230735603957221710

namespace A055377

/-- `A139421(A267460(n+1))` -/
def P5230735603957221710.Spec : Prop :=
  ∀ n, P5230735603957221710.a n = A055377 (n + 4)

end A055377

/-! ## A055377.P7759661079232978486

`max(A355250(n+6), a(n-1))` with `a(0)=2`
-/

namespace A055377.P7759661079232978486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  max (A355250 (n + 6)) (a (n - 1))

end

end A055377.P7759661079232978486

namespace A055377

/-- `max(A355250(n+6), a(n-1))` -/
def P7759661079232978486.Spec : Prop :=
  ∀ n, P7759661079232978486.a n = A055377 (n + 4)

end A055377

/-! ## A055377.P4078006488629730663

`fp[fp[A056609(n+3)]]`
-/

namespace A055377.P4078006488629730663
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056609 (n + 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A055377.P4078006488629730663

namespace A055377

/-- `fp[fp[A056609(n+3)]]` -/
def P4078006488629730663.Spec : Prop :=
  ∀ n, (P4078006488629730663.a n : ℤ) = A055377 (n + 4)

end A055377

/-! ## A055377.P11854443488740078833

`A006530(a(n-1)*∑[1-a(n-1)])` with `a(0)=2`
-/

namespace A055377.P11854443488740078833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  1 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A006530 (a (n - 1) * (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A055377.P11854443488740078833

namespace A055377

/-- `A006530(a(n-1)*∑[1-a(n-1)])` -/
def P11854443488740078833.Spec : Prop :=
  ∀ n, P11854443488740078833.a n = A055377 (n + 4)

end A055377

/-! ## A055377.P13548322434674133620

`A006530((gcd(2, n)+2+n)*a(n-1))` with `a(0)=2`
-/

namespace A055377.P13548322434674133620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A006530 ((Nat.gcd 2 n + 2 + n : ℤ) * a (n - 1)).toNat

end

end A055377.P13548322434674133620

namespace A055377

/-- `A006530((gcd(2, n)+2+n)*a(n-1))` -/
def P13548322434674133620.Spec : Prop :=
  ∀ n, P13548322434674133620.a n = A055377 (n + 4)

end A055377

/-! ## A055377.P16351529710008274969

`A056813(A014616(n+2))`
-/

namespace A055377.P16351529710008274969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056813 (A014616 (n + 2)).toNat

end

end A055377.P16351529710008274969

namespace A055377

/-- `A056813(A014616(n+2))` -/
def P16351529710008274969.Spec : Prop :=
  ∀ n, P16351529710008274969.a n = A055377 (n + 4)

end A055377

/-!
# A055378: Table read by antidiagonals: T(n,k) = n^trinv(k)+n^(k-((trinv(k)*(trinv(k)-1))/2)) where trinv (k) = floor((1+sqrt(1+8*k))/2) and with 0^0 = 1.

The programs for A055378, there is no canonical definition to state claims against.
-/

/-! ## A055378.P18058009195124990486

`A097805(n)+A039982(A081172(n))`
-/

namespace A055378.P18058009195124990486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097805 n + A039982 (A081172 n).toNat

end

end A055378.P18058009195124990486

/-! ## A055378.P13800701969489026399

`A295316(A000051(n))+A097805(n)`
-/

namespace A055378.P13800701969489026399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295316 (A000051 n).toNat + A097805 n

end

end A055378.P13800701969489026399

/-! ## A055378.P9956541709227852883

`A205600(A209148(n+1))+A177767(n)`
-/

namespace A055378.P9956541709227852883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205600 (A209148 (n + 1)).toNat + A177767 n

end

end A055378.P9956541709227852883

/-! ## A055378.P17523255976384105838

`A097805(n)+A000035(A241131(2*(n+2)))`
-/

namespace A055378.P17523255976384105838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097805 n + A000035 (A241131 (2 * (n + 2))).toNat

end

end A055378.P17523255976384105838

/-! ## A055378.P7493891931539289820

`A336169(A060137(n))+A097805(n)`
-/

namespace A055378.P7493891931539289820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336169 (A060137 n).toNat + A097805 n

end

end A055378.P7493891931539289820

/-!
# A055380: Central prime p in the smallest (2n+1)-tuple of consecutive primes that are symmetric with respect to p.

The programs for A055380, there is no canonical definition to state claims against.
-/

/-! ## A055380.P8484185899123275983

`A391881(2*n+3)/2`
-/

namespace A055380.P8484185899123275983
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A391881 (2 * n + 3) : ℚ) / 2

end

end A055380.P8484185899123275983

/-! ## A055380.P9136724975094506719

`A391880(A001844(n+1))`
-/

namespace A055380.P9136724975094506719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391880 (A001844 (n + 1)).toNat

end

end A055380.P9136724975094506719

/-!
# A055381: Smallest composite k such that the n closest primes below and above k are symmetric about k.

The programs for A055381, there is no canonical definition to state claims against.
-/

/-! ## A055381.P13483739171308669871

`(A055382(n+1)+A000040(A000720(A055382(n+1)+1)+2*n+1))/2`
-/

namespace A055381.P13483739171308669871
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055382 (n + 1) + A000040 (A000720 (A055382 (n + 1) + 1).toNat + (2 * n : ℤ) + 1).toNat : ℚ) / 2

end

end A055381.P13483739171308669871

/-! ## A055381.P7664669117898011203

`A226602(A222885(n+1))+3`
-/

namespace A055381.P7664669117898011203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226602 (A222885 (n + 1)).toNat + 3

end

end A055381.P7664669117898011203

/-!
# A055382: Smallest prime starting a sequence of 2n consecutive odd primes with symmetrical gaps about the center.

The programs for A055382, there is no canonical definition to state claims against.
-/

/-! ## A055382.P17127617825932548836

`or(1, A081235(n+1))`
-/

namespace A055382.P17127617825932548836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A081235 (n + 1))

end

end A055382.P17127617825932548836

/-! ## A055382.P1697769073743596782

`A081235(n+1)+A000007(n)`
-/

namespace A055382.P1697769073743596782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081235 (n + 1) + A000007 n

end

end A055382.P1697769073743596782

/-! ## A055382.P4098163157636511705

`A081235(n+1)+A014376(n)`
-/

namespace A055382.P4098163157636511705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081235 (n + 1) + A014376 n

end

end A055382.P4098163157636511705

/-! ## A055382.P2156251660898225284

`A081235(n+1)+char[A016913(n)]`
-/

namespace A055382.P2156251660898225284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016913 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081235 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A055382.P2156251660898225284

/-! ## A055382.P5322875917836020880

`A081235(n+1)+char[A017066(n)]`
-/

namespace A055382.P5322875917836020880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017066 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081235 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A055382.P5322875917836020880

/-!
# A055383: Expansion of (1+3*x+9*x^2+12*x^3+11*x^4+3*x^5+x^6)/((1-x)^2*(1-x^2)^2*(1-x^3)).

The programs for A055383, the canonical program `A055383.P8901662805707780996` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055383 has offset 0).

The definition of A055383 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+3x+9x^2+12x^3+11x^4+3x^5+x^6)/(1-2x-x^2+3x^3+x^4-x^5-3x^6+x^7+2x^8-x^9))` (program `A055383.P8901662805707780996`, by `A055383.P8901662805707780996.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A055383.P8901662805707780996

`ogf((1+3x+9x^2+12x^3+11x^4+3x^5+x^6)/(1-2x-x^2+3x^3+x^4-x^5-3x^6+x^7+2x^8-x^9))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055383

/-- `ogf((1+3x+9x^2+12x^3+11x^4+3x^5+x^6)/(1-2x-x^2+3x^3+x^4-x^5-3x^6+x^7+2x^8-x^9))` -/
def P8901662805707780996.Spec : Prop :=
  ∀ n, P8901662805707780996.a n = A055383 n

theorem P8901662805707780996.correct : P8901662805707780996.Spec := by
  intro n
  simp only [A055383]

end A055383

/-! ## A055383.P999849177589774357

`A006010(n+1)+∑[2*A181120(n)]`
-/

namespace A055383.P999849177589774357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A181120 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006010 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055383.P999849177589774357

namespace A055383

/-- `A006010(n+1)+∑[2*A181120(n)]` -/
def P999849177589774357.Spec : Prop :=
  ∀ n, P999849177589774357.a n = A055383 n

end A055383

/-!
# A055384: Expansion of (1 + 4*x + 14*x^2 + 34*x^3 + 63*x^4 + 80*x^5 + 87*x^6 + 68*x^7 + 42*x^8 + 20*x^9 + 7*x^10) / ((1 - x)*(1 - x^2)^2*(1 - x^3)^2*(1 - x^4)).

The programs for A055384, the canonical program `A055384.P601577086494347703` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055384 has offset 0).

The definition of A055384 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+4x+14x^2+34x^3+63x^4+80x^5+87x^6+68x^7+42x^8+20x^9+7x^10)/(1-x-2x^2+2x^4+4x^5-x^6-3x^7-3x^8-x^9+4x^10+2x^11-2x^13-x^14+x^15))` (program `A055384.P601577086494347703`, by `A055384.P601577086494347703.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A055384.P601577086494347703

`ogf((1+4x+14x^2+34x^3+63x^4+80x^5+87x^6+68x^7+42x^8+20x^9+7x^10)/(1-x-2x^2+2x^4+4x^5-x^6-3x^7-3x^8-x^9+4x^10+2x^11-2x^13-x^14+x^15))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055384

/-- `ogf((1+4x+14x^2+34x^3+63x^4+80x^5+87x^6+68x^7+42x^8+20x^9+7x^10)/(1-x-2x^2+2x^4+4x^5-x^6-3x^7-3x^8-x^9+4x^10+2x^11-2x^13-x^14+x^15))` -/
def P601577086494347703.Spec : Prop :=
  ∀ n, P601577086494347703.a n = A055384 n

theorem P601577086494347703.correct : P601577086494347703.Spec := by
  intro n
  simp only [A055384]

end A055384

/-!
# A055385: Smallest prime factor of n^n + 1.

The programs for A055385, there is no canonical definition to state claims against.
-/

/-! ## A055385.P16772042642109686542

`A089120((n+1)^A331953(n))`
-/

namespace A055385.P16772042642109686542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089120 (SequenceMachineLib.roundAway ((n + 1 : ℚ) ^ (A331953 n : ℤ))).toNat

end

end A055385.P16772042642109686542

/-!
# A055386: Smallest factor of (2n)^(2n) + 1.

The programs for A055386, there is no canonical definition to state claims against.
-/

/-! ## A055386.P4912040848123553275

`A055385(2*(n+1))`
-/

namespace A055386.P4912040848123553275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055385 (2 * (n + 1))

end

end A055386.P4912040848123553275

/-!
# A055387: 2, 3, 5, 7, together with primes such that there is a nontrivial rearrangement of the digits which is a prime.

The programs for A055387, there is no canonical definition to state claims against.
-/

/-! ## A055387.P8650084656671994231

`∪[A046732(n+1), A225035(n+1)]`
-/

namespace A055387.P8650084656671994231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046732 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225035 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A055387.P8650084656671994231

/-! ## A055387.P18111272019542682317

`∪[A054218(n+1), A225035(n+1)]`
-/

namespace A055387.P18111272019542682317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054218 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225035 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A055387.P18111272019542682317

/-! ## A055387.P9642189709717155614

`∪[A090720(n+1), A225035(n+1)]`
-/

namespace A055387.P9642189709717155614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090720 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225035 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A055387.P9642189709717155614

/-! ## A055387.P14894874357166914296

`∪[A109208(n+1), A225035(n+1)]`
-/

namespace A055387.P14894874357166914296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109208 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225035 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A055387.P14894874357166914296

/-! ## A055387.P13079562576328939404

`∪[A208361(n+1), A225035(n+1)]`
-/

namespace A055387.P13079562576328939404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208361 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225035 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A055387.P13079562576328939404

/-! ## A055387.P6235583236139190510

`∪[A224164(n+1), A225035(n+1)]`
-/

namespace A055387.P6235583236139190510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224164 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225035 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A055387.P6235583236139190510

/-! ## A055387.P16462969007651156372

`∪[A225035(n+1), A281021(n+1)]`
-/

namespace A055387.P16462969007651156372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225035 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281021 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A055387.P16462969007651156372

/-! ## A055387.P9249877211008459352

`∪[A225035(n+1), A293663(n+1)]`
-/

namespace A055387.P9249877211008459352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225035 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293663 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A055387.P9249877211008459352

/-! ## A055387.P12869980542365798582

`∪[A225035(n+1), A360986(n+1)]`
-/

namespace A055387.P12869980542365798582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225035 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A055387.P12869980542365798582

/-!
# A055388: Number of riffle shuffles of 2n cards required to return the deck to its initial state.

The programs for A055388, there is no canonical definition to state claims against.
-/

/-! ## A055388.P11814512348631688220

`2*A053447(n)`
-/

namespace A055388.P11814512348631688220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A053447 n

end

end A055388.P11814512348631688220

/-! ## A055388.P12376258167983505579

`lcm(2, A002326(n))`
-/

namespace A055388.P12376258167983505579
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A002326 n)

end

end A055388.P12376258167983505579

/-! ## A055388.P13002695099096543100

`A004277(A053447(n))`
-/

namespace A055388.P13002695099096543100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A053447 n).toNat

end

end A055388.P13002695099096543100

/-! ## A055388.P14551122926896876110

`2*A050976(A028310(n))`
-/

namespace A055388.P14551122926896876110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A050976 (A028310 n).toNat

end

end A055388.P14551122926896876110

/-! ## A055388.P13761987205160714343

`A004273(A053447(n)+1)-1`
-/

namespace A055388.P13761987205160714343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A053447 n + 1).toNat - 1

end

end A055388.P13761987205160714343

/-! ## A055388.P701902065651056051

`A005408(A053447(n)-1)+1`
-/

namespace A055388.P701902065651056051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A053447 n - 1).toNat + 1

end

end A055388.P701902065651056051

/-! ## A055388.P1096587768649574242

`A317439(A053447(n)+1)-1`
-/

namespace A055388.P1096587768649574242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317439 (A053447 n + 1).toNat - 1

end

end A055388.P1096587768649574242

/-! ## A055388.P15405686605333320105

`2*A050976(A004277(n)-n)`
-/

namespace A055388.P15405686605333320105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A050976 (A004277 n - (n : ℤ)).toNat

end

end A055388.P15405686605333320105

/-! ## A055388.P530992191118381120

`2*A037225(n)/A339049(n)`
-/

namespace A055388.P530992191118381120
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((A037225 n : ℚ) / (A339049 n : ℚ))

end

end A055388.P530992191118381120

/-! ## A055388.P8627052008407162743

`2*gcd(A002326(n), A216829(n+1))`
-/

namespace A055388.P8627052008407162743
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Int.gcd (A002326 n) (A216829 (n + 1))

end

end A055388.P8627052008407162743

/-! ## A055388.P4767428551461956583

`A053447(A000007(n)+n)+A053447(n)`
-/

namespace A055388.P4767428551461956583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053447 (A000007 n + (n : ℤ)).toNat + A053447 n

end

end A055388.P4767428551461956583

/-! ## A055388.P17970387661864815533

`A109043(A002326(n))`
-/

namespace A055388.P17970387661864815533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109043 (A002326 n).toNat

end

end A055388.P17970387661864815533

/-! ## A055388.P17959130388938205361

`A052928(A053447(n)+A053447(n)+1)`
-/

namespace A055388.P17959130388938205361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052928 (A053447 n + (A053447 n + 1)).toNat

end

end A055388.P17959130388938205361

/-! ## A055388.P12147670007432279883

`2*A007735(Δ[n²])`
-/

namespace A055388.P12147670007432279883
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007735 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A055388.P12147670007432279883

/-! ## A055388.P10140520362679102953

`2*A054705(Δ[n²])`
-/

namespace A055388.P10140520362679102953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A054705 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A055388.P10140520362679102953

/-! ## A055388.P6450746472973736404

`2*A054705(2*n+1)%(n+2)`
-/

namespace A055388.P6450746472973736404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * Int.tmod (A054705 (2 * n + 1)) (n + 2 : ℤ)

end

end A055388.P6450746472973736404

/-! ## A055388.P3694369598008142372

`2*A026741(A007733(2*n+1))`
-/

namespace A055388.P3694369598008142372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A026741 (A007733 (2 * n + 1)).toNat

end

end A055388.P3694369598008142372

/-! ## A055388.P1438854665317560710

`2*A026741(A024222(2*(n+1)))`
-/

namespace A055388.P1438854665317560710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A026741 (A024222 (2 * (n + 1))).toNat

end

end A055388.P1438854665317560710

/-! ## A055388.P9924159948247384836

`A007735(2*n+1)+A007735(2*n+1)`
-/

namespace A055388.P9924159948247384836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007735 (2 * n + 1) + A007735 (2 * n + 1)

end

end A055388.P9924159948247384836

/-! ## A055388.P7878347970836969416

`A007733(lcm(3, 2*n+1))`
-/

namespace A055388.P7878347970836969416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007733 (Nat.lcm 3 (2 * n + 1))

end

end A055388.P7878347970836969416

/-!
# A055389: a(0) = 1, then twice the Fibonacci sequence.

The programs for A055389, the canonical program `A055389.P6564026117531553464` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055389 has offset 0).

The definition of A055389 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055389.P6564026117531553464

`ogf((1+x-x^2)/(1-x-x^2))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055389

/-- `ogf((1+x-x^2)/(1-x-x^2))` -/
def P6564026117531553464.Spec : Prop :=
  ∀ n, P6564026117531553464.a n = A055389 n

theorem P6564026117531553464.correct : P6564026117531553464.Spec := by
  intro n
  simp only [A055389]

end A055389

/-! ## A055389.P15966438191619091540

`round(ϕ*a(n-1))` with `a(0)=1, a(1)=2, a(2)=2, a(3)=4`
-/

namespace A055389.P15966438191619091540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2, 4] fun n a =>
  SequenceMachineLib.roundAway (Real.goldenRatio * (a (n - 1) : ℝ))

end

end A055389.P15966438191619091540

namespace A055389

/-- `round(ϕ*a(n-1))` -/
def P15966438191619091540.Spec : Prop :=
  ∀ n, P15966438191619091540.a n = A055389 n

end A055389

/-! ## A055389.P3649799877947525108

`a(n-1)+a(n-2)` with `a(0)=1, a(1)=2, a(2)=2`
-/

namespace A055389.P3649799877947525108
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 2] fun n a =>
  a (n - 1) + a (n - 2)

end

end A055389.P3649799877947525108

namespace A055389

/-- `a(n-1)+a(n-2)` -/
def P3649799877947525108.Spec : Prop :=
  ∀ n, (P3649799877947525108.a n : ℤ) = A055389 n

/-- Found by the tactic `generating_function`. -/
theorem P3649799877947525108.correct : P3649799877947525108.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055389, Nat.add_sub_cancel, A055389.P3649799877947525108.a, A055389.P6564026117531553464.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A055389

/-! ## A055389.P13101500006357643183

`a(n-1)-floor(-a(n-2))` with `a(0)=1, a(1)=2, a(2)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A055389.P13101500006357643183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A055389.P13101500006357643183

namespace A055389

/-- `a(n-1)-floor(-a(n-2))` -/
def P13101500006357643183.Spec : Prop :=
  ∀ n, P13101500006357643183.a n = A055389 n

/-- Found by the tactic `generating_function`. -/
theorem P13101500006357643183.correct : P13101500006357643183.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055389, Nat.add_sub_cancel, A055389.P13101500006357643183.a, A055389.P6564026117531553464.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A055389

/-! ## A055389.P936066064703253526

`a(n-1)-ceil(-a(n-2))` with `a(0)=1, a(1)=2, a(2)=2`

`ceil` is left out, it is the identity on integers.
-/

namespace A055389.P936066064703253526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A055389.P936066064703253526

namespace A055389

/-- `a(n-1)-ceil(-a(n-2))` -/
def P936066064703253526.Spec : Prop :=
  ∀ n, P936066064703253526.a n = A055389 n

/-- Found by the tactic `generating_function`. -/
theorem P936066064703253526.correct : P936066064703253526.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055389, Nat.add_sub_cancel, A055389.P936066064703253526.a, A055389.P6564026117531553464.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A055389

/-! ## A055389.P2913465684728906952

`a(n-1)-round(-a(n-2))` with `a(0)=1, a(1)=2, a(2)=2`

`round` is left out, it is the identity on integers.
-/

namespace A055389.P2913465684728906952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A055389.P2913465684728906952

namespace A055389

/-- `a(n-1)-round(-a(n-2))` -/
def P2913465684728906952.Spec : Prop :=
  ∀ n, P2913465684728906952.a n = A055389 n

/-- Found by the tactic `generating_function`. -/
theorem P2913465684728906952.correct : P2913465684728906952.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055389, Nat.add_sub_cancel, A055389.P2913465684728906952.a, A055389.P6564026117531553464.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A055389

/-! ## A055389.P8113111863908692959

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=1, a(1)=2, a(2)=0`
-/

namespace A055389.P8113111863908692959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 0] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A055389.P8113111863908692959

namespace A055389

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P8113111863908692959.Spec : Prop :=
  ∀ n, P8113111863908692959.a n = A055389 n

end A055389

/-! ## A055389.P9956538648686034676

`a(n-1)-(char[2]-a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A055389.P9956538648686034676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A055389.P9956538648686034676

namespace A055389

/-- `a(n-1)-(char[2]-a(n-2))` -/
def P9956538648686034676.Spec : Prop :=
  ∀ n, P9956538648686034676.a n = A055389 n

end A055389

/-! ## A055389.P11238698528860222722

`2*a(n-1)-a(n-3)` with `a(0)=1, a(1)=2, a(2)=2, a(3)=4`
-/

namespace A055389.P11238698528860222722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2, 4] fun n a =>
  2 * a (n - 1) - a (n - 3)

end

end A055389.P11238698528860222722

namespace A055389

/-- `2*a(n-1)-a(n-3)` -/
def P11238698528860222722.Spec : Prop :=
  ∀ n, P11238698528860222722.a n = A055389 n

/-- Found by the tactic `generating_function`. -/
theorem P11238698528860222722.correct : P11238698528860222722.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055389, Nat.add_sub_cancel, A055389.P11238698528860222722.a, A055389.P6564026117531553464.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A055389

/-! ## A055389.P1902678400814707602

`a(n-1)-floor(2/n-a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A055389.P1902678400814707602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) - ⌊2 / (n : ℚ) - (a (n - 2) : ℚ)⌋

end

end A055389.P1902678400814707602

namespace A055389

/-- `a(n-1)-floor(2/n-a(n-2))` -/
def P1902678400814707602.Spec : Prop :=
  ∀ n, P1902678400814707602.a n = A055389 n

end A055389

/-! ## A055389.P10018948219301645022

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=1, a(1)=2, a(2)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A055389.P10018948219301645022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A055389.P10018948219301645022

namespace A055389

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P10018948219301645022.Spec : Prop :=
  ∀ n, P10018948219301645022.a n = A055389 n

/-- Found by the tactic `generating_function`. -/
theorem P10018948219301645022.correct : P10018948219301645022.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055389, Nat.add_sub_cancel, A055389.P10018948219301645022.a, A055389.P6564026117531553464.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A055389

/-! ## A055389.P5185071828902705696

`a(n-2)-a(n-1)/(gcd(2, a(n-2))-3)` with `a(0)=1, a(1)=2`
-/

namespace A055389.P5185071828902705696
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) - a (n - 1) / ((Int.gcd 2 (SequenceMachineLib.roundAway (a (n - 2))) : ℤ) - 3 : ℚ)

end

end A055389.P5185071828902705696

namespace A055389

/-- `a(n-2)-a(n-1)/(gcd(2, a(n-2))-3)` -/
def P5185071828902705696.Spec : Prop :=
  ∀ n, P5185071828902705696.a n = (A055389 n : ℚ)

end A055389

/-! ## A055389.P1193961347916303630

`A163733(n+2)`
-/

namespace A055389.P1193961347916303630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163733 (n + 2)

end

end A055389.P1193961347916303630

namespace A055389

/-- `A163733(n+2)` -/
def P1193961347916303630.Spec : Prop :=
  ∀ n, P1193961347916303630.a n = A055389 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1193961347916303630.correct : P1193961347916303630.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055389] [A055389.P1193961347916303630.a, A055389.P6564026117531553464.a] [A163733, A163733.P10566443872996321996.a]

end A055389

/-! ## A055389.P8403105793839909418

`A173388(2*(n+1))`
-/

namespace A055389.P8403105793839909418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173388 (2 * (n + 1))

end

end A055389.P8403105793839909418

namespace A055389

/-- `A173388(2*(n+1))` -/
def P8403105793839909418.Spec : Prop :=
  ∀ n, P8403105793839909418.a n = A055389 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8403105793839909418.correct : P8403105793839909418.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055389] [A055389.P8403105793839909418.a, A055389.P6564026117531553464.a] [A173388, A173388.P11415529211012087862.a]

end A055389

/-! ## A055389.P557570425620684087

`A198834(n)+a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A055389.P557570425620684087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A198834 n + a (n - 1)

end

end A055389.P557570425620684087

namespace A055389

/-- `A198834(n)+a(n-1)` -/
def P557570425620684087.Spec : Prop :=
  ∀ n, P557570425620684087.a n = A055389 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P557570425620684087.correct : P557570425620684087.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055389] [A055389.P557570425620684087.a, A055389.P6564026117531553464.a] [A198834, A198834.P293684814417992349.a]

end A055389

/-! ## A055389.P4659033578936725795

`A006355((n+1)%(2*n+1))`
-/

namespace A055389.P4659033578936725795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006355 ((n + 1) % (2 * n + 1))

end

end A055389.P4659033578936725795

namespace A055389

/-- `A006355((n+1)%(2*n+1))` -/
def P4659033578936725795.Spec : Prop :=
  ∀ n, P4659033578936725795.a n = A055389 n

end A055389

/-! ## A055389.P6639386249731900844

`C(2, n+2)+2*A000045(n)`
-/

namespace A055389.P6639386249731900844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose 2 (n + 2) : ℤ) + 2 * A000045 n

end

end A055389.P6639386249731900844

namespace A055389

/-- `C(2, n+2)+2*A000045(n)` -/
def P6639386249731900844.Spec : Prop :=
  ∀ n, P6639386249731900844.a n = A055389 n

end A055389

/-! ## A055389.P16538338993844149884

`round(2/ϕ²*A000045(n+2))`
-/

namespace A055389.P16538338993844149884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (2 / Real.goldenRatio ^ 2 * (A000045 (n + 2) : ℝ))

end

end A055389.P16538338993844149884

namespace A055389

/-- `round(2/ϕ²*A000045(n+2))` -/
def P16538338993844149884.Spec : Prop :=
  ∀ n, P16538338993844149884.a n = A055389 n

end A055389

/-! ## A055389.P9328427435959868435

`2*(A000032(n)-a(n-1))` with `a(0)=1, a(1)=2`
-/

namespace A055389.P9328427435959868435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * (A000032 n - a (n - 1))

end

end A055389.P9328427435959868435

namespace A055389

/-- `2*(A000032(n)-a(n-1))` -/
def P9328427435959868435.Spec : Prop :=
  ∀ n, P9328427435959868435.a n = A055389 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9328427435959868435.correct : P9328427435959868435.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055389] [A055389.P9328427435959868435.a, A055389.P6564026117531553464.a] [A000032, A000032.P8352177345629330861.a]

end A055389

/-! ## A055389.P2017272856286417079

`2*(a(n-1)-A000045(n-3))` with `a(0)=1, a(1)=2, a(2)=2`
-/

namespace A055389.P2017272856286417079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2] fun n a =>
  2 * (a (n - 1) - A000045 (n - 3))

end

end A055389.P2017272856286417079

namespace A055389

/-- `2*(a(n-1)-A000045(n-3))` -/
def P2017272856286417079.Spec : Prop :=
  ∀ n, P2017272856286417079.a n = A055389 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2017272856286417079.correct : P2017272856286417079.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055389] [A055389.P2017272856286417079.a, A055389.P6564026117531553464.a] [A000045, A000045.P11838749114346432762.a]

end A055389

/-!
# A055390: Terms of A007634 where n - 40 is not a square.

The programs for A055390, there is no canonical definition to state claims against.
-/

/-! ## A055390.P8294651449068228679

`lt[A020639(A202018(n)), n-36]`
-/

namespace A055390.P8294651449068228679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A202018 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 36

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A055390.P8294651449068228679

/-! ## A055390.P14669719461855683127

`lt[A020639(or(1, n²+40+n)), A023480(n)]`
-/

namespace A055390.P14669719461855683127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (Nat.lor 1 (n ^ 2 + 40 + n))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023480 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A055390.P14669719461855683127

/-! ## A055390.P13189114504002716113

`eq[4, A060741(A202018(n))]`
-/

namespace A055390.P13189114504002716113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060741 (A202018 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A055390.P13189114504002716113

/-!
# A055391: Palindromic Lucas numbers (in the order of appearance).

The programs for A055391, there is no canonical definition to state claims against.
-/

/-! ## A055391.P7844266786306295073

`A000032(A237342(n))`
-/

namespace A055391.P7844266786306295073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (A237342 n).toNat

end

end A055391.P7844266786306295073

/-!
# A055392: Number of bracketings of 0#0#0#...#0 giving result 0, where 0#0 = 1, 0#1 = 1#0 = 1#1 = 0.

The programs for A055392, there is no canonical definition to state claims against.
-/

/-! ## A055392.P8441110171452636880

`A112521(n+1)/(n+1)`
-/

namespace A055392.P8441110171452636880
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A112521 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A055392.P8441110171452636880

/-! ## A055392.P5141776761891439067

`A112519(∑[1+n]+1)`
-/

namespace A055392.P5141776761891439067
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112519 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A055392.P5141776761891439067

/-!
# A055393: Sum of a square and a nonnegative cube in more than one way.

The programs for A055393, there is no canonical definition to state claims against.
-/

/-! ## A055393.P17496222318540236299

`lt[1, A045634(n)]`
-/

namespace A055393.P17496222318540236299
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045634 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A055393.P17496222318540236299

/-! ## A055393.P16365082191217883375

`eq[0, A045634(n)!%2*A066159(n+1)]`
-/

namespace A055393.P16365082191217883375
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.factorial (A045634 n).toNat % 2 : ℕ) : ℤ) * A066159 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A055393.P16365082191217883375

/-! ## A055393.P9081950090250597234

`eq[A020639(A028326(n)), A045634(n)]`
-/

namespace A055393.P9081950090250597234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A028326 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045634 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A055393.P9081950090250597234

/-! ## A055393.P13930295046510449036

`eq[A045634(n), A085082(A023202(n+1))]`
-/

namespace A055393.P13930295046510449036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045634 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085082 (A023202 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A055393.P13930295046510449036

/-!
# A055394: Numbers that are the sum of a positive square and a positive cube.

The programs for A055394, there is no canonical definition to state claims against.
-/

/-! ## A055394.P12332641275753929148

`∪[A054402(n+1), A078360(n+1)]`
-/

namespace A055394.P12332641275753929148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054402 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078360 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A055394.P12332641275753929148

/-! ## A055394.P9337688260432559660

`∪[A066649(n+1), A078390(n+1)]`
-/

namespace A055394.P9337688260432559660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066649 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078390 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A055394.P9337688260432559660

/-! ## A055394.P17028408665048819501

`∪[A078390(n+1), A078393(n+1)]`
-/

namespace A055394.P17028408665048819501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078390 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A055394.P17028408665048819501

/-! ## A055394.P2523253460966747190

`comp[A066650(n+1)-1]+1`
-/

namespace A055394.P2523253460966747190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066650 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A055394.P2523253460966747190

/-! ## A055394.P16877688778099941702

`eq[1, A266364(n)]+1`
-/

namespace A055394.P16877688778099941702
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266364 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A055394.P16877688778099941702

/-! ## A055394.P17123416269501272985

`record[(n+2)/A266364(n+1)]`
-/

namespace A055394.P17123416269501272985
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (A266364 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055394.P17123416269501272985

/-! ## A055394.P4618588613208119656

`A020725(eq[1, A266364(n)])`
-/

namespace A055394.P4618588613208119656
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266364 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A055394.P4618588613208119656

/-! ## A055394.P13986909464469875864

`1-A001478(eq[1, A266364(n)])`
-/

namespace A055394.P13986909464469875864
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266364 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A001478 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A055394.P13986909464469875864

/-! ## A055394.P2075255165720052071

`lt[0, A078359(n+1)]+1`
-/

namespace A055394.P2075255165720052071
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078359 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A055394.P2075255165720052071

/-! ## A055394.P6651596997400189417

`lt[a(A078359(n))-1, 0]` with `a(0)=1`
-/

namespace A055394.P6651596997400189417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (A078359 n).toNat - 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A055394.P6651596997400189417

/-! ## A055394.P7654915898819650891

`lt[1, A078359(A028310(n))+1]`
-/

namespace A055394.P7654915898819650891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078359 (A028310 n).toNat + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A055394.P7654915898819650891

/-! ## A055394.P14481969141365200331

`2-A024000(eq[1, A266364(n)])`
-/

namespace A055394.P14481969141365200331
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266364 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A024000 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A055394.P14481969141365200331

/-! ## A055394.P15929509835811188026

`eq[1, A266364(A004273(n)-n)]`
-/

namespace A055394.P15929509835811188026
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266364 (A004273 n - (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A055394.P15929509835811188026

/-! ## A055394.P6628649621925110099

`A008619(2*eq[1, A266364(n)])`
-/

namespace A055394.P6628649621925110099
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266364 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A055394.P6628649621925110099

/-! ## A055394.P11128537441142370521

`A080513(2*eq[1, A266364(n)])`
-/

namespace A055394.P11128537441142370521
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266364 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080513 (2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A055394.P11128537441142370521

/-! ## A055394.P9055284745716090070

`A008611(3*eq[1, A266364(n)])`
-/

namespace A055394.P9055284745716090070
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266364 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (3 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A055394.P9055284745716090070

/-! ## A055394.P5788721985363522946

`eq[1, A266528(n)]+1`
-/

namespace A055394.P5788721985363522946
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266528 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A055394.P5788721985363522946

/-! ## A055394.P7272632943736663504

`record[(n+2)/A266528(n+1)]`
-/

namespace A055394.P7272632943736663504
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (A266528 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055394.P7272632943736663504

/-!
# A055395: Number of bracketings of 0#0#0#...#0 giving result 0, where 0#0 = 0#1 = 1#0 = 1, 1#1 = 0.

The programs for A055395, there is no canonical definition to state claims against.
-/

/-! ## A055395.P8765632135496895318

`abs(Δ[A206915(A346923(n))])`
-/

namespace A055395.P8765632135496895318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206915 (A346923 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A055395.P8765632135496895318

/-! ## A055395.P3746339310231954543

`A051889(∑[A289678(n+1)])-n`
-/

namespace A055395.P3746339310231954543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289678 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051889 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - (n : ℤ)

end

end A055395.P3746339310231954543

/-! ## A055395.P1427527714655497438

`A096974(A004148(n))-char[ceil((3^(2/5))^n)]`
-/

namespace A055395.P1427527714655497438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((3 : ℝ) ^ ((2 : ℚ) / 5 : ℝ)) ^ n⌉

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096974 (A004148 n).toNat - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A055395.P1427527714655497438

/-! ## A055395.P10700525912314667701

`A052302(n)-A168046(A001791(n))`
-/

namespace A055395.P10700525912314667701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052302 n - A168046 (A001791 n).toNat

end

end A055395.P10700525912314667701

/-!
# A055396: Smallest prime dividing n is a(n)-th prime (a(1)=0).

The programs for A055396, the canonical program `A055396.P17826085050628259744` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055396 has offset 1).

The definition of A055396 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055396.P17826085050628259744

`A049084(A020639(n+1))`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A055396

/-- `A049084(A020639(n+1))` -/
def P17826085050628259744.Spec : Prop :=
  ∀ n, P17826085050628259744.a n = A055396 (n + 1)

theorem P17826085050628259744.correct : P17826085050628259744.Spec := by
  intro n
  simp only [A055396, Nat.add_sub_cancel]

end A055396

/-! ## A055396.P4446818285678680266

`col(A286164(1+n))`
-/

namespace A055396.P4446818285678680266
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (A286164 (1 + n)).toNat

end

end A055396.P4446818285678680266

namespace A055396

/-- `col(A286164(1+n))` -/
def P4446818285678680266.Spec : Prop :=
  ∀ n, (P4446818285678680266.a n : ℤ) = A055396 (n + 1)

end A055396

/-! ## A055396.P13275264961887268422

`col(A286455(n+1))`
-/

namespace A055396.P13275264961887268422
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (A286455 (n + 1)).toNat

end

end A055396.P13275264961887268422

namespace A055396

/-- `col(A286455(n+1))` -/
def P13275264961887268422.Spec : Prop :=
  ∀ n, (P13275264961887268422.a n : ℤ) = A055396 (n + 1)

end A055396

/-! ## A055396.P13788064771753973210

`A277697(∏{p}[1+n, #])`
-/

namespace A055396.P13788064771753973210
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277697 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A055396.P13788064771753973210

namespace A055396

/-- `A277697(∏{p}[1+n, #])` -/
def P13788064771753973210.Spec : Prop :=
  ∀ n, P13788064771753973210.a n = A055396 (n + 1)

end A055396

/-! ## A055396.P5775569965600948557

`A277707(∏{p}[1+n, #])`
-/

namespace A055396.P5775569965600948557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277707 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A055396.P5775569965600948557

namespace A055396

/-- `A277707(∏{p}[1+n, #])` -/
def P5775569965600948557.Spec : Prop :=
  ∀ n, P5775569965600948557.a n = A055396 (n + 1)

end A055396

/-! ## A055396.P6516484369294852949

`A353931(∏{p}[n+1, #])`
-/

namespace A055396.P6516484369294852949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353931 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A055396.P6516484369294852949

namespace A055396

/-- `A353931(∏{p}[n+1, #])` -/
def P6516484369294852949.Spec : Prop :=
  ∀ n, P6516484369294852949.a n = A055396 (n + 1)

end A055396

/-! ## A055396.P8997788748426352050

`A364191(∏{p}[n+1, #])`
-/

namespace A055396.P8997788748426352050
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364191 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A055396.P8997788748426352050

namespace A055396

/-- `A364191(∏{p}[n+1, #])` -/
def P8997788748426352050.Spec : Prop :=
  ∀ n, P8997788748426352050.a n = A055396 (n + 1)

end A055396

/-! ## A055396.P5057084637600829447

`A381132(∏{p}[n+1, #])`
-/

namespace A055396.P5057084637600829447
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381132 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A055396.P5057084637600829447

namespace A055396

/-- `A381132(∏{p}[n+1, #])` -/
def P5057084637600829447.Spec : Prop :=
  ∀ n, P5057084637600829447.a n = A055396 (n + 1)

end A055396

/-! ## A055396.P6283692869165610102

`A061395(A028233(n+1))`
-/

namespace A055396.P6283692869165610102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A028233 (n + 1)).toNat

end

end A055396.P6283692869165610102

namespace A055396

/-- `A061395(A028233(n+1))` -/
def P6283692869165610102.Spec : Prop :=
  ∀ n, P6283692869165610102.a n = A055396 (n + 1)

end A055396

/-! ## A055396.P14875895615855011141

`A079067(A117367(n+1))`
-/

namespace A055396.P14875895615855011141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079067 (A117367 (n + 1)).toNat

end

end A055396.P14875895615855011141

namespace A055396

/-- `A079067(A117367(n+1))` -/
def P14875895615855011141.Spec : Prop :=
  ∀ n, P14875895615855011141.a n = A055396 (n + 1)

end A055396

/-! ## A055396.P3073867039520404314

`A066328(A304181(n+1))`
-/

namespace A055396.P3073867039520404314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066328 (A304181 (n + 1)).toNat

end

end A055396.P3073867039520404314

namespace A055396

/-- `A066328(A304181(n+1))` -/
def P3073867039520404314.Spec : Prop :=
  ∀ n, P3073867039520404314.a n = A055396 (n + 1)

end A055396

/-! ## A055396.P689147769095750568

`A346698(2*A020639(n+1))`
-/

namespace A055396.P689147769095750568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346698 (2 * A020639 (n + 1)).toNat

end

end A055396.P689147769095750568

namespace A055396

/-- `A346698(2*A020639(n+1))` -/
def P689147769095750568.Spec : Prop :=
  ∀ n, P689147769095750568.a n = A055396 (n + 1)

end A055396

/-! ## A055396.P3353862364097522610

`gcd(A091337(n), A338101(n+1))`
-/

namespace A055396.P3353862364097522610
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A091337 n) (A338101 (n + 1))

end

end A055396.P3353862364097522610

namespace A055396

/-- `gcd(A091337(n), A338101(n+1))` -/
def P3353862364097522610.Spec : Prop :=
  ∀ n, (P3353862364097522610.a n : ℤ) = A055396 (n + 1)

end A055396

/-! ## A055396.P5469973286733368998

`∑{d}[A020639(n+1), A056239(#)]`
-/

namespace A055396.P5469973286733368998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A056239 d

end

end A055396.P5469973286733368998

namespace A055396

/-- `∑{d}[A020639(n+1), A056239(#)]` -/
def P5469973286733368998.Spec : Prop :=
  ∀ n, P5469973286733368998.a n = A055396 (n + 1)

end A055396

/-! ## A055396.P12065024035891602922

`∑{d}[A020639(n+1), A061395(#)]`
-/

namespace A055396.P12065024035891602922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A061395 d

end

end A055396.P12065024035891602922

namespace A055396

/-- `∑{d}[A020639(n+1), A061395(#)]` -/
def P12065024035891602922.Spec : Prop :=
  ∀ n, P12065024035891602922.a n = A055396 (n + 1)

end A055396

/-! ## A055396.P18305262754425103137

`A061395(n+1)-A243055(n+1)`
-/

namespace A055396.P18305262754425103137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (n + 1) - A243055 (n + 1)

end

end A055396.P18305262754425103137

namespace A055396

/-- `A061395(n+1)-A243055(n+1)` -/
def P18305262754425103137.Spec : Prop :=
  ∀ n, P18305262754425103137.a n = A055396 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18305262754425103137.correct : P18305262754425103137.Spec := by
  intro n
  simp only [A055396, Nat.add_sub_cancel, A055396.P18305262754425103137.a, A055396.P17826085050628259744.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A049084, A049084.P10934933317972537770.a, A061395, A061395.P8431317036300486107.a, A243055, A243055.P16603287015984232085.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, A029837, A029837.P1050578713049589.a, A087207, A087207.P11502774318173954539.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A055396

/-! ## A055396.P12764963711578701578

`A286477(n+1)-A080339(n+1)`
-/

namespace A055396.P12764963711578701578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286477 (n + 1) - A080339 (n + 1)

end

end A055396.P12764963711578701578

namespace A055396

/-- `A286477(n+1)-A080339(n+1)` -/
def P12764963711578701578.Spec : Prop :=
  ∀ n, P12764963711578701578.a n = A055396 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12764963711578701578.correct : P12764963711578701578.Spec := by
  intro n
  simp only [A055396, Nat.add_sub_cancel, A055396.P12764963711578701578.a, A055396.P17826085050628259744.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A049084, A049084.P10934933317972537770.a, A080339, A080339.P4198475235150707531.f1, A080339.P4198475235150707531.a, A286477, A286477.P11429596284722373726.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A055396

/-! ## A055396.P1330369869325490855

`A390430(n+1)-A061395(n+1)`
-/

namespace A055396.P1330369869325490855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390430 (n + 1) - A061395 (n + 1)

end

end A055396.P1330369869325490855

namespace A055396

/-- `A390430(n+1)-A061395(n+1)` -/
def P1330369869325490855.Spec : Prop :=
  ∀ n, P1330369869325490855.a n = A055396 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1330369869325490855.correct : P1330369869325490855.Spec := by
  intro n
  simp only [A055396, Nat.add_sub_cancel, A055396.P1330369869325490855.a, A055396.P17826085050628259744.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A049084, A049084.P10934933317972537770.a, A061395, A061395.P8431317036300486107.a, A390430, A390430.P10162283032244462444.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, A029837, A029837.P1050578713049589.a, A087207, A087207.P11502774318173954539.a, A243055, A243055.P16603287015984232085.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A055396

/-! ## A055396.P4925402833680090035

`A056239((n+1)/A032742(n+1))`
-/

namespace A055396.P4925402833680090035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A032742 (n + 1) : ℚ))).toNat

end

end A055396.P4925402833680090035

namespace A055396

/-- `A056239((n+1)/A032742(n+1))` -/
def P4925402833680090035.Spec : Prop :=
  ∀ n, P4925402833680090035.a n = A055396 (n + 1)

end A055396

/-!
# A055398: Result of fourth stage of sieve of Eratosthenes (after eliminating multiples of 2, 3, 5, 7).

The programs for A055398, the canonical program `A055398.P5120495182018114897` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055398 has offset 1).

The definition of A055398 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A055398.P10855095304388373768

`∪[A008364(2+n), A042988(n)]`
-/

namespace A055398.P10855095304388373768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008364 (2 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042988 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A055398.P10855095304388373768

namespace A055398

/-- `∪[A008364(2+n), A042988(n)]` -/
def P10855095304388373768.Spec : Prop :=
  ∀ n, (P10855095304388373768.a n : ℤ) = A055398 (n + 1)

end A055398

/-! ## A055398.P3713815042684652125

`∪[A008364(2+n), A042990(n)]`
-/

namespace A055398.P3713815042684652125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008364 (2 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042990 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A055398.P3713815042684652125

namespace A055398

/-- `∪[A008364(2+n), A042990(n)]` -/
def P3713815042684652125.Spec : Prop :=
  ∀ n, (P3713815042684652125.a n : ℤ) = A055398 (n + 1)

end A055398

/-! ## A055398.P14118225886433284883

`∪[Δ[A007504(n)], A008364(n+5)]`
-/

namespace A055398.P14118225886433284883
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008364 (n + 5)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A055398.P14118225886433284883

namespace A055398

/-- `∪[Δ[A007504(n)], A008364(n+5)]` -/
def P14118225886433284883.Spec : Prop :=
  ∀ n, (P14118225886433284883.a n : ℤ) = A055398 (n + 1)

end A055398

/-! ## A055398.P5120495182018114897

`∪[A000040(n+1), A038511(n+1)]`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A055398

/-- `∪[A000040(n+1), A038511(n+1)]` -/
def P5120495182018114897.Spec : Prop :=
  ∀ n, (P5120495182018114897.a n : ℤ) = A055398 (n + 1)

theorem P5120495182018114897.correct : P5120495182018114897.Spec := by
  intro n
  simp only [A055398, Nat.add_sub_cancel]

end A055398

/-! ## A055398.P10318767694344375511

`∪[A000040(n+1), A008364(n+3)]`
-/

namespace A055398.P10318767694344375511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008364 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A055398.P10318767694344375511

namespace A055398

/-- `∪[A000040(n+1), A008364(n+3)]` -/
def P10318767694344375511.Spec : Prop :=
  ∀ n, (P10318767694344375511.a n : ℤ) = A055398 (n + 1)

end A055398

/-! ## A055398.P14833113724963801665

`∪[∑[A054541(n+1)], A008364(n+3)]`
-/

namespace A055398.P14833113724963801665
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008364 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A055398.P14833113724963801665

namespace A055398

/-- `∪[∑[A054541(n+1)], A008364(n+3)]` -/
def P14833113724963801665.Spec : Prop :=
  ∀ n, (P14833113724963801665.a n : ℤ) = A055398 (n + 1)

end A055398

/-! ## A055398.P17904515806931596351

`∪[A006093(n+1)+1, A008364(n+3)]`
-/

namespace A055398.P17904515806931596351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008364 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A055398.P17904515806931596351

namespace A055398

/-- `∪[A006093(n+1)+1, A008364(n+3)]` -/
def P17904515806931596351.Spec : Prop :=
  ∀ n, (P17904515806931596351.a n : ℤ) = A055398 (n + 1)

end A055398

/-! ## A055398.P1738270115718753451

`A052424(2+n)`
-/

namespace A055398.P1738270115718753451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052424 (2 + n)

end

end A055398.P1738270115718753451

namespace A055398

/-- `A052424(2+n)` -/
def P1738270115718753451.Spec : Prop :=
  ∀ n, P1738270115718753451.a n = A055398 (n + 1)

end A055398

/-!
# A055399: Number of stages of sieve of Eratosthenes needed to identify n as prime or composite.

The programs for A055399, the canonical program `A055399.P5015523057563830656` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055399 has offset 3).

The definition of A055399 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055399.P5015523057563830656

`A010051(n+3)*(A056811(n+3)+1)+(1-A010051(n+3))*A055396(n+3)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A055399

/-- `A010051(n+3)*(A056811(n+3)+1)+(1-A010051(n+3))*A055396(n+3)` -/
def P5015523057563830656.Spec : Prop :=
  ∀ n, P5015523057563830656.a n = A055399 (n + 3)

theorem P5015523057563830656.correct : P5015523057563830656.Spec := by
  intro n
  simp only [A055399, Nat.add_sub_cancel]

end A055399

/-! ## A055399.P2441983667287280141

`A055396(A230775(n+3)*A249817(n+3))`
-/

namespace A055399.P2441983667287280141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A230775 (n + 3) * A249817 (n + 3)).toNat

end

end A055399.P2441983667287280141

namespace A055399

/-- `A055396(A230775(n+3)*A249817(n+3))` -/
def P2441983667287280141.Spec : Prop :=
  ∀ n, P2441983667287280141.a n = A055399 (n + 3)

end A055399

/-! ## A055399.P11506296941587511011

`A003056(A360005(2*(n+3))-char[xor(n, 2*n)])`
-/

namespace A055399.P11506296941587511011
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A360005 (2 * (n + 3)) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)).toNat

end

end A055399.P11506296941587511011

namespace A055399

/-- `A003056(A360005(2*(n+3))-char[xor(n, 2*n)])` -/
def P11506296941587511011.Spec : Prop :=
  ∀ n, P11506296941587511011.a n = A055399 (n + 3)

end A055399

/-! ## A055399.P708918740367183750

`A091090(A000051(A275727(n))-A275727(n))`
-/

namespace A055399.P708918740367183750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091090 (A000051 (A275727 n).toNat - A275727 n).toNat

end

end A055399.P708918740367183750

namespace A055399

/-- `A091090(A000051(A275727(n))-A275727(n))` -/
def P708918740367183750.Spec : Prop :=
  ∀ n, P708918740367183750.a n = A055399 (n + 3)

end A055399

/-! ## A055399.P18326949361776375914

`A249223(A000330(n+2)+1)`
-/

namespace A055399.P18326949361776375914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249223 (A000330 (n + 2) + 1).toNat

end

end A055399.P18326949361776375914

namespace A055399

/-- `A249223(A000330(n+2)+1)` -/
def P18326949361776375914.Spec : Prop :=
  ∀ n, P18326949361776375914.a n = A055399 (n + 3)

end A055399

