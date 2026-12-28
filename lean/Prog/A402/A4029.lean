import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C007
import Seq.B000.C009
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C015
import Seq.B000.C017
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C040
import Seq.B000.C045
import Seq.B000.C051
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C013
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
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
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import Tactics.Generated.keepers_merged_references
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A402901: a(n) = Sum_{k=1..n} gcd(ceiling(n/k), n).

The programs for A402901, the canonical program `A402901.P7255083682316856908` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402901 has offset 1).

The definition of A402901 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, gcd(ceil((n+1)/(#+1)), n+1)]` (program `A402901.P7255083682316856908`, by `A402901.P7255083682316856908.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A402901.P5993470410385175558

`A384628(n+1)+A399878(n+1)`
-/

namespace A402901.P5993470410385175558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384628 (n + 1) + A399878 (n + 1)

end

end A402901.P5993470410385175558

namespace A402901

/-- `A384628(n+1)+A399878(n+1)` -/
def P5993470410385175558.Spec : Prop :=
  ∀ n, P5993470410385175558.a n = A402901 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5993470410385175558.correct : P5993470410385175558.Spec := by
  sequence_tactic Tactics.unfold_references [A402901] [A402901.P5993470410385175558.a, A402901.P7255083682316856908.f1, A402901.P7255083682316856908.a] [A384628, A384628.P13926361255697979705.f1, A384628.P13926361255697979705.a, A399878, A399878.P13666199279154250738.a] {features := []}

end A402901

/-! ## A402901.P7255083682316856908

`∑{#}[n, gcd(ceil((n+1)/(#+1)), n+1)]`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A402901

/-- `∑{#}[n, gcd(ceil((n+1)/(#+1)), n+1)]` -/
def P7255083682316856908.Spec : Prop :=
  ∀ n, (P7255083682316856908.a n : ℤ) = A402901 (n + 1)

theorem P7255083682316856908.correct : P7255083682316856908.Spec := by
  intro n
  simp only [A402901, Nat.add_sub_cancel]

end A402901

/-! ## A402901.P13529632986834792626

`A399878(n+1)+A018804(n+1)-A400361(n+1)`
-/

namespace A402901.P13529632986834792626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399878 (n + 1) + A018804 (n + 1) - A400361 (n + 1)

end

end A402901.P13529632986834792626

namespace A402901

/-- `A399878(n+1)+A018804(n+1)-A400361(n+1)` -/
def P13529632986834792626.Spec : Prop :=
  ∀ n, P13529632986834792626.a n = A402901 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13529632986834792626.correct : P13529632986834792626.Spec := by
  sequence_tactic Tactics.unfold_references [A402901] [A402901.P13529632986834792626.a, A402901.P7255083682316856908.f1, A402901.P7255083682316856908.a] [A018804, A018804.P4748681952283325633.f1, A018804.P4748681952283325633.a, A399878, A399878.P13666199279154250738.a, A400361, A400361.P1889396071312864242.a, A384628, A384628.P13926361255697979705.f1, A384628.P13926361255697979705.a] {features := []}

end A402901

/-!
# A402911: Positive integers that are both a difference of two positive squares (cf. A024352) and a difference of two positive cubes (cf. A181123).

The programs for A402911, there is no canonical definition to state claims against.
-/

/-! ## A402911.P17617463262087222154

`∪[A038847(n+1), A038849(n+1)]`
-/

namespace A402911.P17617463262087222154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038847 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A402911.P17617463262087222154

/-! ## A402911.P7685096907710427993

`filter[A038593(n+1), A152822(#)]`
-/

namespace A402911.P7685096907710427993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038593 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A152822 (f1 j).toNat = 1) n)

end

end A402911.P7685096907710427993

/-! ## A402911.P9842772068243870849

`filter[A181123(n+2), A152822(#)]`
-/

namespace A402911.P9842772068243870849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181123 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A152822 (f1 j).toNat = 1) n)

end

end A402911.P9842772068243870849

/-! ## A402911.P9638681131662503830

`∩[A038593(n+1), A107750(n)]`
-/

namespace A402911.P9638681131662503830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038593 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107750 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402911.P9638681131662503830

/-! ## A402911.P8600563729349392825

`∩[A024352(n+1), A038593(n+1)]`
-/

namespace A402911.P8600563729349392825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024352 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402911.P8600563729349392825

/-! ## A402911.P8369162948368809843

`∩[A038593(n+1), A042965(n+1)]`
-/

namespace A402911.P8369162948368809843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038593 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042965 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402911.P8369162948368809843

/-! ## A402911.P4998176837225929605

`∩[A024352(n+1), A181123(n+1)]`
-/

namespace A402911.P4998176837225929605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024352 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181123 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402911.P4998176837225929605

/-!
# A402914: a(n) = length of shortest binary string with n different nonempty subsequences.

The programs for A402914, there is no canonical definition to state claims against.
-/

/-! ## A402914.P1152086816585181521

`A178031(n+3)-2`
-/

namespace A402914.P1152086816585181521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178031 (n + 3) - 2

end

end A402914.P1152086816585181521

/-! ## A402914.P4000777490286988317

`floor(log2(A359050(n+3)))`
-/

namespace A402914.P4000777490286988317
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A359050 (n + 3)).toNat

end

end A402914.P4000777490286988317

/-! ## A402914.P16902255918174667250

`A178047(n+3)-1`
-/

namespace A402914.P16902255918174667250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178047 (n + 3) - 1

end

end A402914.P16902255918174667250

/-!
# A402916: a(n) = Sum_{d|n} d * (phi(d)-1).

The programs for A402916, the canonical program `A402916.P10410805304089611723` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402916 has offset 1).

The definition of A402916 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{d}[n+1, #*(A000010(#)-1)]` (program `A402916.P10410805304089611723`, by `A402916.P10410805304089611723.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A402916.P10410805304089611723

`∑{d}[n+1, #*(A000010(#)-1)]`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A402916

/-- `∑{d}[n+1, #*(A000010(#)-1)]` -/
def P10410805304089611723.Spec : Prop :=
  ∀ n, P10410805304089611723.a n = A402916 (n + 1)

theorem P10410805304089611723.correct : P10410805304089611723.Spec := by
  intro n
  simp only [A402916, Nat.add_sub_cancel]

end A402916

/-! ## A402916.P11837508793869357586

`A057660(n+1)-A000203(n+1)`
-/

namespace A402916.P11837508793869357586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057660 (n + 1) - A000203 (n + 1)

end

end A402916.P11837508793869357586

namespace A402916

/-- `A057660(n+1)-A000203(n+1)` -/
def P11837508793869357586.Spec : Prop :=
  ∀ n, P11837508793869357586.a n = A402916 (n + 1)

end A402916

/-! ## A402916.P10132083731493837708

`A001157((n+1)²)/A000203((n+1)²)-A000203(n+1)`
-/

namespace A402916.P10132083731493837708
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001157 ((n + 1) ^ 2) : ℚ) / (A000203 ((n + 1) ^ 2) : ℚ) - (A000203 (n + 1) : ℚ)

end

end A402916.P10132083731493837708

namespace A402916

/-- `A001157((n+1)²)/A000203((n+1)²)-A000203(n+1)` -/
def P10132083731493837708.Spec : Prop :=
  ∀ n, P10132083731493837708.a n = (A402916 (n + 1) : ℚ)

end A402916

/-! ## A402916.P2218628945706878337

`∑{d}[n+1, #*A109606(#)]`
-/

namespace A402916.P2218628945706878337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A109606 d

end

end A402916.P2218628945706878337

namespace A402916

/-- `∑{d}[n+1, #*A109606(#)]` -/
def P2218628945706878337.Spec : Prop :=
  ∀ n, P2218628945706878337.a n = A402916 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2218628945706878337.correct : P2218628945706878337.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A402916] [A402916.P2218628945706878337.f1, A402916.P2218628945706878337.a, A402916.P10410805304089611723.f1, A402916.P10410805304089611723.a] [A000010, A000010.P4673923239450215316.a, A109606, A109606.P2415810041766612210.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A402916

/-! ## A402916.P11605115915300064130

`A086148(n+1)-A224880(n+1)`
-/

namespace A402916.P11605115915300064130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086148 (n + 1) - A224880 (n + 1)

end

end A402916.P11605115915300064130

namespace A402916

/-- `A086148(n+1)-A224880(n+1)` -/
def P11605115915300064130.Spec : Prop :=
  ∀ n, P11605115915300064130.a n = A402916 (n + 1)

end A402916

/-! ## A402916.P14173014233281787081

`A365076(n+1)-A088580(n+1)`
-/

namespace A402916.P14173014233281787081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365076 (n + 1) - A088580 (n + 1)

end

end A402916.P14173014233281787081

namespace A402916

/-- `A365076(n+1)-A088580(n+1)` -/
def P14173014233281787081.Spec : Prop :=
  ∀ n, P14173014233281787081.a n = A402916 (n + 1)

end A402916

/-! ## A402916.P3333972361221569245

`A065827(n+1)/A065764(n+1)-A000203(n+1)`
-/

namespace A402916.P3333972361221569245
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A065827 (n + 1) : ℚ) / (A065764 (n + 1) : ℚ) - (A000203 (n + 1) : ℚ)

end

end A402916.P3333972361221569245

namespace A402916

/-- `A065827(n+1)/A065764(n+1)-A000203(n+1)` -/
def P3333972361221569245.Spec : Prop :=
  ∀ n, P3333972361221569245.a n = (A402916 (n + 1) : ℚ)

end A402916

/-!
# A402918: a(n) is the area enclosed by the spirolateral of order k with turn angle 90 degrees, where k is the n-th positive integer not divisible by 4.

The programs for A402918, the canonical program `A402918.P1731715425981984753` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402918 has offset 1).

The definition of A402918 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 436 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A402918.P1731715425981984753

`ogf((1+2x+8x^2+54x^3+34x^4+72x^5+41x^6+20x^7+16x^8)/(1-3x^3+3x^6-x^9))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A402918

/-- `ogf((1+2x+8x^2+54x^3+34x^4+72x^5+41x^6+20x^7+16x^8)/(1-3x^3+3x^6-x^9))` -/
def P1731715425981984753.Spec : Prop :=
  ∀ n, P1731715425981984753.a n = A402918 (n + 1)

theorem P1731715425981984753.correct : P1731715425981984753.Spec := by
  intro n
  simp only [A402918, Nat.add_sub_cancel]

end A402918

/-!
# A402919: Delta sequence for a 2-close Gray code.

The programs for A402919, there is no canonical definition to state claims against.
-/

/-! ## A402919.P13441187737568611206

`A370078(A374098(n+1))`
-/

namespace A402919.P13441187737568611206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370078 (A374098 (n + 1)).toNat

end

end A402919.P13441187737568611206

/-! ## A402919.P8043923885642277905

`A322523(A132402(n))`
-/

namespace A402919.P8043923885642277905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322523 (A132402 n).toNat

end

end A402919.P8043923885642277905

/-! ## A402919.P17616411974529995819

`A119241(A041457(n+1))`
-/

namespace A402919.P17616411974529995819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119241 (A041457 (n + 1)).toNat

end

end A402919.P17616411974529995819

/-! ## A402919.P16784701535387399363

`A328081(A378236(n+1))`
-/

namespace A402919.P16784701535387399363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328081 (A378236 (n + 1)).toNat

end

end A402919.P16784701535387399363

/-! ## A402919.P4052109112657879839

`A277994(A246922(n+2))`
-/

namespace A402919.P4052109112657879839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277994 (A246922 (n + 2)).toNat

end

end A402919.P4052109112657879839

/-!
# A402920: Square array read by descending antidiagonals: T(n,k) = (n^2 + 4*n + 4*k^2 + 4*k)/4 + n*k + ((-1)^n-1)/8.

The programs for A402920, there is no canonical definition to state claims against.
-/

/-! ## A402920.P6960119006549143827

`A368604(n+1)+A055630(n)`
-/

namespace A402920.P6960119006549143827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368604 (n + 1) + A055630 n

end

end A402920.P6960119006549143827

/-! ## A402920.P3613384449699920117

`fo[A402921(n)]`
-/

namespace A402920.P3613384449699920117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402921 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A402920.P3613384449699920117

/-! ## A402920.P8553760434637347082

`A163255(n+1)-1`
-/

namespace A402920.P8553760434637347082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163255 (n + 1) - 1

end

end A402920.P8553760434637347082

/-! ## A402920.P10742745278556774409

`A023443(A163255(n+1))`
-/

namespace A402920.P10742745278556774409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A163255 (n + 1)).toNat

end

end A402920.P10742745278556774409

/-!
# A402921: Inverse permutation to A402920.

The programs for A402921, there is no canonical definition to state claims against.
-/

/-! ## A402921.P3167172468640586338

`fo[A402920(n)]`
-/

namespace A402921.P3167172468640586338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402920 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A402921.P3167172468640586338

/-! ## A402921.P4903831026438862195

`A061579(A090894(n))`
-/

namespace A402921.P4903831026438862195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061579 (A090894 n).toNat

end

end A402921.P4903831026438862195

/-! ## A402921.P16467982794355805326

`fo[A163255(n+1)-1]`
-/

namespace A402921.P16467982794355805326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163255 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A402921.P16467982794355805326

/-!
# A402930: Greatest common divisor of the counts of histories ending with each possible number of black balls after n moves from one white ball, where choosing one particular white ball turns it black and choosing one particular black ball replaces it with three distinct white balls.

The programs for A402930, there is no canonical definition to state claims against.
-/

/-! ## A402930.P7237034745173974235

`A097706(A022917(n))`
-/

namespace A402930.P7237034745173974235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097706 (A022917 n).toNat

end

end A402930.P7237034745173974235

/-!
# A402934: Sum of the n smallest values of Euler's totient function on the odd squarefree positive integers, counted with multiplicity.

The programs for A402934, there is no canonical definition to state claims against.
-/

/-! ## A402934.P584087036424993513

`record[A402933(n+2)]`
-/

namespace A402934.P584087036424993513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402933 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A402934.P584087036424993513

/-! ## A402934.P6005867827286912952

`A402933(A060434(n))`
-/

namespace A402934.P6005867827286912952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402933 (A060434 n).toNat

end

end A402934.P6005867827286912952

/-! ## A402934.P5918726397741416721

`eq[A046205(n+1), A083375(n+1)]`
-/

namespace A402934.P5918726397741416721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046205 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083375 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A402934.P5918726397741416721

/-! ## A402934.P17696717071163675708

`A161208(n+1)+A161206(n)-A401471(n+1)`
-/

namespace A402934.P17696717071163675708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161208 (n + 1) + A161206 n - A401471 (n + 1)

end

end A402934.P17696717071163675708

/-! ## A402934.P3824830974386535011

`eq[A065251(n+1), A137753(n+1)]`
-/

namespace A402934.P3824830974386535011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065251 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137753 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A402934.P3824830974386535011

/-!
# A402935: Primes p such that every trajectory of T(x) = (x^2*(x^2 - 3)^2 - 2)^2 in GF(p) eventually reaches the critical boundary value 4.

The programs for A402935, there is no canonical definition to state claims against.
-/

/-! ## A402935.P9570030806850955308

`∩[A007693(n+1), A035061(n+1)]`
-/

namespace A402935.P9570030806850955308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007693 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035061 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402935.P9570030806850955308

/-! ## A402935.P7468037320361624771

`∩[A035061(n+1), A152245(n+1)]`
-/

namespace A402935.P7468037320361624771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035061 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152245 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402935.P7468037320361624771

/-! ## A402935.P11574205471144248939

`∩[A035061(n+1), A249644(n+1)]`
-/

namespace A402935.P11574205471144248939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035061 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249644 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402935.P11574205471144248939

/-! ## A402935.P3083196392201846459

`∩[A035061(n+1), A344384(n+1)]`
-/

namespace A402935.P3083196392201846459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035061 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344384 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402935.P3083196392201846459

/-! ## A402935.P5783283254503385104

`∩[A128898(n+1), A255724(n+1)]`
-/

namespace A402935.P5783283254503385104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128898 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255724 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402935.P5783283254503385104

/-!
# A402936: Primes p such that every trajectory of D(x) = x^2*(x - 2)^2 in GF(p) eventually reaches a fixed point (i.e., D has no periodic cycles of length >= 2 in GF(p)).

The programs for A402936, there is no canonical definition to state claims against.
-/

/-! ## A402936.P420523450569138894

`∩[A087521(n+1), A123093(n+1)]`
-/

namespace A402936.P420523450569138894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087521 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123093 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402936.P420523450569138894

/-! ## A402936.P18048679711416076085

`∩[A087521(n+1), A236674(n+1)]`
-/

namespace A402936.P18048679711416076085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087521 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236674 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402936.P18048679711416076085

/-! ## A402936.P16118711134532978746

`∩[A257658(n+1), A317407(n+1)]`
-/

namespace A402936.P16118711134532978746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257658 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317407 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402936.P16118711134532978746

/-!
# A402937: Minimum number of two-input AND and OR gates in a circuit with unrestricted fan-out that outputs 1 if and only if at least two of its n input bits are 1.

The programs for A402937, there is no canonical definition to state claims against.
-/

/-! ## A402937.P8926571029950612161

`A265359(n+1)+2*n`
-/

namespace A402937.P8926571029950612161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265359 (n + 1) + (2 * n : ℤ)

end

end A402937.P8926571029950612161

/-! ## A402937.P4845495712144982933

`A194206(A301680(n+1))`
-/

namespace A402937.P4845495712144982933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194206 (A301680 (n + 1)).toNat

end

end A402937.P4845495712144982933

/-! ## A402937.P968515357486245752

`A016789(n)-A253144(n)`
-/

namespace A402937.P968515357486245752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 n - A253144 n

end

end A402937.P968515357486245752

/-! ## A402937.P9440087242939815610

`A273670(n)+A254614(n+1)`
-/

namespace A402937.P9440087242939815610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273670 n + A254614 (n + 1)

end

end A402937.P9440087242939815610

/-! ## A402937.P13703613435697782894

`A016825(n)-A037143(n+1)`
-/

namespace A402937.P13703613435697782894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016825 n - A037143 (n + 1)

end

end A402937.P13703613435697782894

/-!
# A402943: Cubefull numbers that are products of primorials.

The programs for A402943, there is no canonical definition to state claims against.
-/

/-! ## A402943.P11189514824972415303

`∩[A181800(n+1), A400039(n+1)]`
-/

namespace A402943.P11189514824972415303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181800 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400039 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402943.P11189514824972415303

/-! ## A402943.P11297195893852102449

`∩[A025487(n+1), A400039(n+1)]`
-/

namespace A402943.P11297195893852102449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025487 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400039 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402943.P11297195893852102449

/-! ## A402943.P15034904654184655310

`∩[A025487(n+1), A036966(n+1)]`
-/

namespace A402943.P15034904654184655310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025487 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036966 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402943.P15034904654184655310

/-! ## A402943.P5991299586617546013

`∩[A036966(n+1), A181800(n+1)]`
-/

namespace A402943.P5991299586617546013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181800 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402943.P5991299586617546013

/-! ## A402943.P3201556576800252561

`∩[A025487(n+1), A349306(n+1)]`
-/

namespace A402943.P3201556576800252561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025487 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349306 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402943.P3201556576800252561

/-! ## A402943.P144410712757828632

`∩[A181800(n+1), A349306(n+1)]`
-/

namespace A402943.P144410712757828632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181800 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349306 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402943.P144410712757828632

/-! ## A402943.P6904609216247174806

`∩[A333964(n+1), A349306(n+1)]`
-/

namespace A402943.P6904609216247174806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333964 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349306 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402943.P6904609216247174806

/-!
# A402944: Cubefull k that are not products of primorials, yet rad(k) is a primorial (in A002110), where rad = A007947.

The programs for A402944, there is no canonical definition to state claims against.
-/

/-! ## A402944.P16230797391911440256

`∩[A369420(n+1), A400039(n+1)]`
-/

namespace A402944.P16230797391911440256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369420 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400039 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402944.P16230797391911440256

/-! ## A402944.P10075200889280392348

`∩[A369420(n+1), A389551(n+1)]`
-/

namespace A402944.P10075200889280392348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369420 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389551 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402944.P10075200889280392348

/-! ## A402944.P16699453240367729781

`∩[A369420(n+1), A372695(n+1)]`
-/

namespace A402944.P16699453240367729781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369420 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372695 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402944.P16699453240367729781

/-! ## A402944.P17920377275409346036

`∩[A369374(n+1), A402945(n+1)]`
-/

namespace A402944.P17920377275409346036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369374 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402945 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402944.P17920377275409346036

/-! ## A402944.P6970912825757112138

`∩[A369420(n+1), A402945(n+1)]`
-/

namespace A402944.P6970912825757112138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369420 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402945 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402944.P6970912825757112138

/-! ## A402944.P16396741079095729882

`∩[A387901(n+1), A402945(n+1)]`
-/

namespace A402944.P16396741079095729882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387901 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402945 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402944.P16396741079095729882

/-! ## A402944.P11639180328379356709

`∩[A398301(n+1), A402945(n+1)]`
-/

namespace A402944.P11639180328379356709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398301 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402945 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402944.P11639180328379356709

/-! ## A402944.P2903706050093007934

`∩[A400039(n+1), A402945(n+1)]`
-/

namespace A402944.P2903706050093007934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400039 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402945 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402944.P2903706050093007934

/-! ## A402944.P1583999349614608107

`∩[A036966(n+1), A369420(n+1)]`
-/

namespace A402944.P1583999349614608107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369420 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402944.P1583999349614608107

/-! ## A402944.P10788211161461293583

`∩[A036966(n+1), A056808(n+1)]`
-/

namespace A402944.P10788211161461293583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402944.P10788211161461293583

/-! ## A402944.P16374549717988624579

`∩[A056808(n+1), A372695(n+1)]`
-/

namespace A402944.P16374549717988624579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372695 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402944.P16374549717988624579

/-! ## A402944.P7755241199839020156

`∩[A056808(n+1), A389551(n+1)]`
-/

namespace A402944.P7755241199839020156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389551 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402944.P7755241199839020156

/-! ## A402944.P12509185510211371474

`∩[A056808(n+1), A400039(n+1)]`
-/

namespace A402944.P12509185510211371474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400039 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402944.P12509185510211371474

/-! ## A402944.P16134992120537715846

`∩[A056808(n+1), A402945(n+1)]`
-/

namespace A402944.P16134992120537715846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402945 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402944.P16134992120537715846

/-! ## A402944.P6213912010768539550

`∩[A363814(n+1), A402945(n+1)]`
-/

namespace A402944.P6213912010768539550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363814 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402945 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402944.P6213912010768539550

/-! ## A402944.P5887354112049951664

`∩[A055932(n+1), A402945(n+1)]`
-/

namespace A402944.P5887354112049951664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055932 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402945 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402944.P5887354112049951664

/-!
# A402945: Cubefull numbers that are not products of primorials.

The programs for A402945, there is no canonical definition to state claims against.
-/

/-! ## A402945.P8071051789859784331

`∪[A402944(n+1), A402946(n+1)]`
-/

namespace A402945.P8071051789859784331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402944 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402946 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A402945.P8071051789859784331

/-! ## A402945.P14545178083749199410

`∩[A036966(n+1), A402769(n+1)]`
-/

namespace A402945.P14545178083749199410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402769 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402945.P14545178083749199410

/-!
# A402946: Cubefull numbers k such that there exists a nondivisor prime q smaller than the greatest prime factor gpf(k).

The programs for A402946, there is no canonical definition to state claims against.
-/

/-! ## A402946.P7388878708359626836

`filter[A402945(n+1), A168185(#)]`
-/

namespace A402946.P7388878708359626836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402945 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168185 (f1 j).toNat = 1) n)

end

end A402946.P7388878708359626836

/-! ## A402946.P7896294599876012388

`filter[A402945(n+1), A097325(#)]`
-/

namespace A402946.P7896294599876012388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402945 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A097325 (f1 j).toNat = 1) n)

end

end A402946.P7896294599876012388

/-! ## A402946.P17131471429324934184

`∩[A144862(n+1), A325372(n+1)]`
-/

namespace A402946.P17131471429324934184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144862 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325372 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402946.P17131471429324934184

/-! ## A402946.P11481831871020481105

`∩[A144862(n+1), A325373(n+1)]`
-/

namespace A402946.P11481831871020481105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144862 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325373 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402946.P11481831871020481105

/-!
# A402953: a(n) = n * k, where k is the least positive integer such that A033677(n * k) = n.

The programs for A402953, there is no canonical definition to state claims against.
-/

/-! ## A402953.P2786490546347220626

`A397409(A027384(n))`
-/

namespace A402953.P2786490546347220626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397409 (A027384 n).toNat

end

end A402953.P2786490546347220626

/-! ## A402953.P6198619899450058259

`fo[A033677(n+1)-1]+1`
-/

namespace A402953.P6198619899450058259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A402953.P6198619899450058259

/-!
# A402955: Number of numbers k < n not dividing n such that n/gcd(n,k) is squarefree.

The programs for A402955, the canonical program `A402955.P9286606893663478493` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402955 has offset 1).

The definition of A402955 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402955.P17959340362575434694

`A007947(n+1)-2^A001221(n+1)`
-/

namespace A402955.P17959340362575434694
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007947 (n + 1) : ℚ) - (2 : ℚ) ^ (A001221 (n + 1) : ℤ)

end

end A402955.P17959340362575434694

namespace A402955

/-- `A007947(n+1)-2^A001221(n+1)` -/
def P17959340362575434694.Spec : Prop :=
  ∀ n, P17959340362575434694.a n = (A402955 (n + 1) : ℚ)

end A402955

/-! ## A402955.P9286606893663478493

`∑{d}[n+1, (A000010(#)-1)*A008683(#)²]`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A402955

/-- `∑{d}[n+1, (A000010(#)-1)*A008683(#)²]` -/
def P9286606893663478493.Spec : Prop :=
  ∀ n, P9286606893663478493.a n = A402955 (n + 1)

theorem P9286606893663478493.correct : P9286606893663478493.Spec := by
  intro n
  simp only [A402955, Nat.add_sub_cancel]

end A402955

/-! ## A402955.P7613478445320436239

`A049820(∏{p}[n+1, #])`
-/

namespace A402955.P7613478445320436239
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049820 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A402955.P7613478445320436239

namespace A402955

/-- `A049820(∏{p}[n+1, #])` -/
def P7613478445320436239.Spec : Prop :=
  ∀ n, P7613478445320436239.a n = A402955 (n + 1)

end A402955

/-! ## A402955.P18209997568933868779

`A402704(∏{p}[n+1, #])`
-/

namespace A402955.P18209997568933868779
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402704 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A402955.P18209997568933868779

namespace A402955

/-- `A402704(∏{p}[n+1, #])` -/
def P18209997568933868779.Spec : Prop :=
  ∀ n, P18209997568933868779.a n = A402955 (n + 1)

end A402955

/-! ## A402955.P1042689431436663967

`A007947(n+1)-A034444(n+1)`
-/

namespace A402955.P1042689431436663967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1) - A034444 (n + 1)

end

end A402955.P1042689431436663967

namespace A402955

/-- `A007947(n+1)-A034444(n+1)` -/
def P1042689431436663967.Spec : Prop :=
  ∀ n, P1042689431436663967.a n = A402955 (n + 1)

end A402955

/-! ## A402955.P1967371495074307098

`A075423(n+1)-A309307(n+1)`
-/

namespace A402955.P1967371495074307098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075423 (n + 1) - A309307 (n + 1)

end

end A402955.P1967371495074307098

namespace A402955

/-- `A075423(n+1)-A309307(n+1)` -/
def P1967371495074307098.Spec : Prop :=
  ∀ n, P1967371495074307098.a n = A402955 (n + 1)

end A402955

/-! ## A402955.P5795359785512994316

`A049820(n+1)-A402957(n+1)`
-/

namespace A402955.P5795359785512994316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049820 (n + 1) - A402957 (n + 1)

end

end A402955.P5795359785512994316

namespace A402955

/-- `A049820(n+1)-A402957(n+1)` -/
def P5795359785512994316.Spec : Prop :=
  ∀ n, P5795359785512994316.a n = A402955 (n + 1)

end A402955

/-! ## A402955.P2006036695486253215

`A007947(n+1)-A181819(A329607(n+1))`
-/

namespace A402955.P2006036695486253215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1) - A181819 (A329607 (n + 1)).toNat

end

end A402955.P2006036695486253215

namespace A402955

/-- `A007947(n+1)-A181819(A329607(n+1))` -/
def P2006036695486253215.Spec : Prop :=
  ∀ n, P2006036695486253215.a n = A402955 (n + 1)

end A402955

/-! ## A402955.P7233715309152364391

`A048105(n+1)+A007947(n+1)-A000005(n+1)`
-/

namespace A402955.P7233715309152364391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048105 (n + 1) + A007947 (n + 1) - A000005 (n + 1)

end

end A402955.P7233715309152364391

namespace A402955

/-- `A048105(n+1)+A007947(n+1)-A000005(n+1)` -/
def P7233715309152364391.Spec : Prop :=
  ∀ n, P7233715309152364391.a n = A402955 (n + 1)

end A402955

/-! ## A402955.P18424992482202367069

`A007947(n+1)-A181819(A328915(n+1))`
-/

namespace A402955.P18424992482202367069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1) - A181819 (A328915 (n + 1)).toNat

end

end A402955.P18424992482202367069

namespace A402955

/-- `A007947(n+1)-A181819(A328915(n+1))` -/
def P18424992482202367069.Spec : Prop :=
  ∀ n, P18424992482202367069.a n = A402955 (n + 1)

end A402955

/-! ## A402955.P16063517538247197020

`A007947(n+1)-A181819(A328878(n+1))`
-/

namespace A402955.P16063517538247197020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1) - A181819 (A328878 (n + 1)).toNat

end

end A402955.P16063517538247197020

namespace A402955

/-- `A007947(n+1)-A181819(A328878(n+1))` -/
def P16063517538247197020.Spec : Prop :=
  ∀ n, P16063517538247197020.a n = A402955 (n + 1)

end A402955

/-! ## A402955.P5103200843399701508

`A338236(A078615(n+1))`
-/

namespace A402955.P5103200843399701508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338236 (A078615 (n + 1)).toNat

end

end A402955.P5103200843399701508

namespace A402955

/-- `A338236(A078615(n+1))` -/
def P5103200843399701508.Spec : Prop :=
  ∀ n, P5103200843399701508.a n = A402955 (n + 1)

end A402955

/-!
# A402957: Number of numbers k < n not dividing n such that n/gcd(n,k) is divisible by a square > 1.

The programs for A402957, the canonical program `A402957.P5461750462220821444` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402957 has offset 1).

The definition of A402957 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402957.P9790414301773660643

`A066503(n+1)-A048105(n+1)`
-/

namespace A402957.P9790414301773660643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066503 (n + 1) - A048105 (n + 1)

end

end A402957.P9790414301773660643

namespace A402957

/-- `A066503(n+1)-A048105(n+1)` -/
def P9790414301773660643.Spec : Prop :=
  ∀ n, P9790414301773660643.a n = A402957 (n + 1)

end A402957

/-! ## A402957.P5461750462220821444

`∑{d}[n+1, (A000010(#)-1)*(1-A008683(#)²)]`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A402957

/-- `∑{d}[n+1, (A000010(#)-1)*(1-A008683(#)²)]` -/
def P5461750462220821444.Spec : Prop :=
  ∀ n, P5461750462220821444.a n = A402957 (n + 1)

theorem P5461750462220821444.correct : P5461750462220821444.Spec := by
  intro n
  simp only [A402957, Nat.add_sub_cancel]

end A402957

/-! ## A402957.P11730393619613504395

`n+1-A007947(n+1)-A000005(n+1)+2^A001221(n+1)`
-/

namespace A402957.P11730393619613504395
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) - A007947 (n + 1) - A000005 (n + 1) : ℚ) + (2 : ℚ) ^ (A001221 (n + 1) : ℤ)

end

end A402957.P11730393619613504395

namespace A402957

/-- `n+1-A007947(n+1)-A000005(n+1)+2^A001221(n+1)` -/
def P11730393619613504395.Spec : Prop :=
  ∀ n, P11730393619613504395.a n = (A402957 (n + 1) : ℚ)

end A402957

/-! ## A402957.P15326681654523728939

`A049820(n+1)-A402955(n+1)`
-/

namespace A402957.P15326681654523728939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049820 (n + 1) - A402955 (n + 1)

end

end A402957.P15326681654523728939

namespace A402957

/-- `A049820(n+1)-A402955(n+1)` -/
def P15326681654523728939.Spec : Prop :=
  ∀ n, P15326681654523728939.a n = A402957 (n + 1)

end A402957

/-! ## A402957.P14208661787991773155

`A066503(n+1)+A034444(n+1)-A000005(n+1)`
-/

namespace A402957.P14208661787991773155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066503 (n + 1) + A034444 (n + 1) - A000005 (n + 1)

end

end A402957.P14208661787991773155

namespace A402957

/-- `A066503(n+1)+A034444(n+1)-A000005(n+1)` -/
def P14208661787991773155.Spec : Prop :=
  ∀ n, P14208661787991773155.a n = A402957 (n + 1)

end A402957

/-!
# A402958: Sum of the greatest square divisor of k that is a unitary divisor of n for integers k from 1 to n.

The programs for A402958, there is no canonical definition to state claims against.
-/

/-! ## A402958.P5281577445406979467

`(n+1)*A145388(n+1)/A402964(n+1)`
-/

namespace A402958.P5281577445406979467
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * A145388 (n + 1) : ℚ) / (A402964 (n + 1) : ℚ)

end

end A402958.P5281577445406979467

/-! ## A402958.P10815293363645185277

`A129527(n+1)*A402965(n+1)/A402964(n+1)`
-/

namespace A402958.P10815293363645185277
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129527 (n + 1) * A402965 (n + 1) : ℚ) / (A402964 (n + 1) : ℚ)

end

end A402958.P10815293363645185277

/-!
# A402960: Sum of the greatest squarefree divisor of k that is a unitary divisor of n for integers k from 1 to n.

The programs for A402960, the canonical program `A402960.P17840263565955926875` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402960 has offset 1).

The definition of A402960 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402960.P340997198251020332

`(n+1)*A145388(n+1)/A402962(n+1)`
-/

namespace A402960.P340997198251020332
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * A145388 (n + 1) : ℚ) / (A402962 (n + 1) : ℚ)

end

end A402960.P340997198251020332

namespace A402960

/-- `(n+1)*A145388(n+1)/A402962(n+1)` -/
def P340997198251020332.Spec : Prop :=
  ∀ n, P340997198251020332.a n = (A402960 (n + 1) : ℚ)

end A402960

/-! ## A402960.P17840263565955926875

`∑{#}[n, gcd(#+1, A055231(n+1))]`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A402960

/-- `∑{#}[n, gcd(#+1, A055231(n+1))]` -/
def P17840263565955926875.Spec : Prop :=
  ∀ n, (P17840263565955926875.a n : ℤ) = A402960 (n + 1)

theorem P17840263565955926875.correct : P17840263565955926875.Spec := by
  intro n
  simp only [A402960, Nat.add_sub_cancel]

end A402960

/-!
# A402961: Sum of the greatest cubefree divisor of k that is a unitary divisor of n for integers k from 1 to n.

The programs for A402961, there is no canonical definition to state claims against.
-/

/-! ## A402961.P8029964765134540252

`(n+1)*A145388(n+1)/A402963(n+1)`
-/

namespace A402961.P8029964765134540252
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * A145388 (n + 1) : ℚ) / (A402963 (n + 1) : ℚ)

end

end A402961.P8029964765134540252

/-! ## A402961.P7714642572265346978

`A129527(n+1)*A402965(n+1)/A402963(n+1)`
-/

namespace A402961.P7714642572265346978
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129527 (n + 1) * A402965 (n + 1) : ℚ) / (A402963 (n + 1) : ℚ)

end

end A402961.P7714642572265346978

/-! ## A402961.P10735248081914092965

`A402958(n+1)*A402964(n+1)/A402963(n+1)`
-/

namespace A402961.P10735248081914092965
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A402958 (n + 1) * A402964 (n + 1) : ℚ) / (A402963 (n + 1) : ℚ)

end

end A402961.P10735248081914092965

/-!
# A402962: Sum of the greatest powerful divisor of k that is a unitary divisor of n for integers k from 1 to n.

The programs for A402962, the canonical program `A402962.P17075735398871244513` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402962 has offset 1).

The definition of A402962 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402962.P17075735398871244513

`(n+1)*A145388(n+1)/A402960(n+1)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A402962

/-- `(n+1)*A145388(n+1)/A402960(n+1)` -/
def P17075735398871244513.Spec : Prop :=
  ∀ n, P17075735398871244513.a n = (A402962 (n + 1) : ℚ)

end A402962

/-! ## A402962.P2491475580367237463

`A402958(n+1)*A402964(n+1)/A402960(n+1)`
-/

namespace A402962.P2491475580367237463
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A402958 (n + 1) * A402964 (n + 1) : ℚ) / (A402960 (n + 1) : ℚ)

end

end A402962.P2491475580367237463

namespace A402962

/-- `A402958(n+1)*A402964(n+1)/A402960(n+1)` -/
def P2491475580367237463.Spec : Prop :=
  ∀ n, P2491475580367237463.a n = (A402962 (n + 1) : ℚ)

end A402962

/-!
# A402963: Sum of the greatest cubefull divisor of k that is a unitary divisor of n for integers k from 1 to n.

The programs for A402963, there is no canonical definition to state claims against.
-/

/-! ## A402963.P15128192251293796255

`(n+1)*A145388(n+1)/A402961(n+1)`
-/

namespace A402963.P15128192251293796255
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * A145388 (n + 1) : ℚ) / (A402961 (n + 1) : ℚ)

end

end A402963.P15128192251293796255

/-!
# A402964: Sum of the greatest exponentially odd divisor of k that is a unitary divisor of n for integers k from 1 to n.

The programs for A402964, there is no canonical definition to state claims against.
-/

/-! ## A402964.P2272647505445589503

`(n+1)*A145388(n+1)/A402958(n+1)`
-/

namespace A402964.P2272647505445589503
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * A145388 (n + 1) : ℚ) / (A402958 (n + 1) : ℚ)

end

end A402964.P2272647505445589503

/-!
# A402965: Sum of the greatest odd divisor of k that is a unitary divisor of n for integers k from 1 to n.

The programs for A402965, the canonical program `A402965.P2694289757678995586` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402965 has offset 1).

The definition of A402965 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A129527, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A402965.P2694289757678995586

`(n+1)*A145388(n+1)/A129527(n+1)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A402965

/-- `(n+1)*A145388(n+1)/A129527(n+1)` -/
def P2694289757678995586.Spec : Prop :=
  ∀ n, P2694289757678995586.a n = (A402965 (n + 1) : ℚ)

end A402965

/-! ## A402965.P14434625272231450793

`A402958(n+1)*A402964(n+1)/A129527(n+1)`
-/

namespace A402965.P14434625272231450793
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A402958 (n + 1) * A402964 (n + 1) : ℚ) / (A129527 (n + 1) : ℚ)

end

end A402965.P14434625272231450793

namespace A402965

/-- `A402958(n+1)*A402964(n+1)/A129527(n+1)` -/
def P14434625272231450793.Spec : Prop :=
  ∀ n, P14434625272231450793.a n = (A402965 (n + 1) : ℚ)

end A402965

/-! ## A402965.P13274914279443192141

`A090106(A339597(n))`
-/

namespace A402965.P13274914279443192141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090106 (A339597 n).toNat

end

end A402965.P13274914279443192141

namespace A402965

/-- `A090106(A339597(n))` -/
def P13274914279443192141.Spec : Prop :=
  ∀ n, P13274914279443192141.a n = A402965 (n + 1)

end A402965

/-! ## A402965.P14400756857525740552

`A241816(A161511(A000079(n))+n+1)`
-/

namespace A402965.P14400756857525740552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241816 (A161511 (A000079 n).toNat + (n + 1 : ℤ)).toNat

end

end A402965.P14400756857525740552

namespace A402965

/-- `A241816(A161511(A000079(n))+n+1)` -/
def P14400756857525740552.Spec : Prop :=
  ∀ n, P14400756857525740552.a n = A402965 (n + 1)

end A402965

/-! ## A402965.P5216594056966712613

`A000120(A000225(A129760(n+1)))+n+1`
-/

namespace A402965.P5216594056966712613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A000225 (A129760 (n + 1)).toNat).toNat + (n + 1 : ℤ)

end

end A402965.P5216594056966712613

namespace A402965

/-- `A000120(A000225(A129760(n+1)))+n+1` -/
def P5216594056966712613.Spec : Prop :=
  ∀ n, P5216594056966712613.a n = A402965 (n + 1)

end A402965

/-!
# A402966: Sum of the greatest 5-rough divisor of k that is a unitary divisor of n for integers k from 1 to n.

The programs for A402966, the canonical program `A402966.P4567607152660215982` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402966 has offset 1).

The definition of A402966 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A402967, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A402966.P4567607152660215982

`(n+1)*A145388(n+1)/A402967(n+1)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A402966

/-- `(n+1)*A145388(n+1)/A402967(n+1)` -/
def P4567607152660215982.Spec : Prop :=
  ∀ n, P4567607152660215982.a n = (A402966 (n + 1) : ℚ)

end A402966

/-! ## A402966.P2415186560468719107

`A402958(n+1)*A402964(n+1)/A402967(n+1)`
-/

namespace A402966.P2415186560468719107
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A402958 (n + 1) * A402964 (n + 1) : ℚ) / (A402967 (n + 1) : ℚ)

end

end A402966.P2415186560468719107

namespace A402966

/-- `A402958(n+1)*A402964(n+1)/A402967(n+1)` -/
def P2415186560468719107.Spec : Prop :=
  ∀ n, P2415186560468719107.a n = (A402966 (n + 1) : ℚ)

end A402966

/-! ## A402966.P7468905409671698164

`A090106(A402854(n+1))`
-/

namespace A402966.P7468905409671698164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090106 (A402854 (n + 1)).toNat

end

end A402966.P7468905409671698164

namespace A402966

/-- `A090106(A402854(n+1))` -/
def P7468905409671698164.Spec : Prop :=
  ∀ n, P7468905409671698164.a n = A402966 (n + 1)

end A402966

/-! ## A402966.P16318927529807479569

`A402854(A187829(n+1))`
-/

namespace A402966.P16318927529807479569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402854 (A187829 (n + 1)).toNat

end

end A402966.P16318927529807479569

namespace A402966

/-- `A402854(A187829(n+1))` -/
def P16318927529807479569.Spec : Prop :=
  ∀ n, P16318927529807479569.a n = A402966 (n + 1)

end A402966

/-! ## A402966.P10262784612551208636

`A402854(A077168(n))`
-/

namespace A402966.P10262784612551208636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402854 (A077168 n).toNat

end

end A402966.P10262784612551208636

namespace A402966

/-- `A402854(A077168(n))` -/
def P10262784612551208636.Spec : Prop :=
  ∀ n, P10262784612551208636.a n = A402966 (n + 1)

end A402966

/-!
# A402967: Sum of the greatest 3-smooth divisor of k that is a unitary divisor of n for integers k from 1 to n.

The programs for A402967, the canonical program `A402967.P7251495830580800154` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402967 has offset 1).

The definition of A402967 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A402967.P5658071450731274393

`(n+1)*A145388(n+1)/A402966(n+1)`
-/

namespace A402967.P5658071450731274393
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * A145388 (n + 1) : ℚ) / (A402966 (n + 1) : ℚ)

end

end A402967.P5658071450731274393

namespace A402967

/-- `(n+1)*A145388(n+1)/A402966(n+1)` -/
def P5658071450731274393.Spec : Prop :=
  ∀ n, P5658071450731274393.a n = (A402967 (n + 1) : ℚ)

end A402967

/-! ## A402967.P7251495830580800154

`∑{d}[n+1, A177702(#-1)*A372671((n+1)/#)]`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A402967

/-- `∑{d}[n+1, A177702(#-1)*A372671((n+1)/#)]` -/
def P7251495830580800154.Spec : Prop :=
  ∀ n, P7251495830580800154.a n = A402967 (n + 1)

theorem P7251495830580800154.correct : P7251495830580800154.Spec := by
  intro n
  simp only [A402967, Nat.add_sub_cancel]

end A402967

/-! ## A402967.P10474414803375413921

`A385137(n+1)+A385137(n+1)-A129527(n+1)`
-/

namespace A402967.P10474414803375413921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385137 (n + 1) + A385137 (n + 1) - A129527 (n + 1)

end

end A402967.P10474414803375413921

namespace A402967

/-- `A385137(n+1)+A385137(n+1)-A129527(n+1)` -/
def P10474414803375413921.Spec : Prop :=
  ∀ n, P10474414803375413921.a n = A402967 (n + 1)

end A402967

/-! ## A402967.P9921474190291739559

`A402958(n+1)*A402964(n+1)/A402966(n+1)`
-/

namespace A402967.P9921474190291739559
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A402958 (n + 1) * A402964 (n + 1) : ℚ) / (A402966 (n + 1) : ℚ)

end

end A402967.P9921474190291739559

namespace A402967

/-- `A402958(n+1)*A402964(n+1)/A402966(n+1)` -/
def P9921474190291739559.Spec : Prop :=
  ∀ n, P9921474190291739559.a n = (A402967 (n + 1) : ℚ)

end A402967

/-!
# A402981: Number of n X n binary matrices with term rank n-1.

The programs for A402981, there is no canonical definition to state claims against.
-/

/-! ## A402981.P10598605174147726365

`A402980(∑[n+1]+n)`
-/

namespace A402981.P10598605174147726365
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402980 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A402981.P10598605174147726365

/-!
# A402991: Triangle read by rows: T(n,k) is the number of naturally labeled posets on n elements having exactly k irreducible blocks in their ordinal sum decomposition.

The programs for A402991, there is no canonical definition to state claims against.
-/

/-! ## A402991.P9827624786607357240

`A329200(A265435(n))`
-/

namespace A402991.P9827624786607357240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329200 (A265435 n).toNat

end

end A402991.P9827624786607357240

/-! ## A402991.P3943951966932063352

`A367147(A371077(n))`
-/

namespace A402991.P3943951966932063352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367147 (A371077 n).toNat

end

end A402991.P3943951966932063352

/-! ## A402991.P3652988128153174979

`A341935(A266861(n+2))`
-/

namespace A402991.P3652988128153174979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341935 (A266861 (n + 2)).toNat

end

end A402991.P3652988128153174979

/-!
# A402994: Maximum number of edges in a simple graph on n vertices that does not contain two edge-disjoint cycles with the same vertex set.

The programs for A402994, there is no canonical definition to state claims against.
-/

/-! ## A402994.P17167957388808316368

`A020659(A031435(n+1))`
-/

namespace A402994.P17167957388808316368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020659 (A031435 (n + 1)).toNat

end

end A402994.P17167957388808316368

/-! ## A402994.P13044421569297596527

`A174058(n+1)+A172268(n)`
-/

namespace A402994.P13044421569297596527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174058 (n + 1) + A172268 n

end

end A402994.P13044421569297596527

/-! ## A402994.P8681143169469257369

`A384480(n)+A001855(n+1)`
-/

namespace A402994.P8681143169469257369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384480 n + A001855 (n + 1)

end

end A402994.P8681143169469257369

/-! ## A402994.P4980081924682636531

`A056556(A212134(n))`
-/

namespace A402994.P4980081924682636531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056556 (A212134 n).toNat

end

end A402994.P4980081924682636531

/-! ## A402994.P2073197531916045094

`ceil(log2(A277740(n)))`
-/

namespace A402994.P2073197531916045094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A277740 n : ℝ)⌉

end

end A402994.P2073197531916045094

/-!
# A402995: Minimum sum of n nonnegative integers whose scalar products with the n! permutations of (1,...,n) are all distinct.

The programs for A402995, there is no canonical definition to state claims against.
-/

/-! ## A402995.P7160850163451469296

`A385297(A116733(n+1))`
-/

namespace A402995.P7160850163451469296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385297 (A116733 (n + 1)).toNat

end

end A402995.P7160850163451469296

/-!
# A402996: Minimum possible largest entry of an n-tuple of nonnegative integers whose scalar products with the n! permutations of (1,...,n) are all distinct.

The programs for A402996, there is no canonical definition to state claims against.
-/

/-! ## A402996.P7869243381760232469

`A363511(n+1)+A124419(n)*A363588(n+1)`
-/

namespace A402996.P7869243381760232469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363511 (n + 1) + A124419 n * A363588 (n + 1)

end

end A402996.P7869243381760232469

/-!
# A402997: Sum of the numbers k in [1..n] such that n/gcd(n,k) is squarefree.

The programs for A402997, the canonical program `A402997.P1908169143712617677` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402997 has offset 1).

The definition of A402997 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402997.P15811840157924848245

`(A007947(n+1)+1)*(n+1)/2`
-/

namespace A402997.P15811840157924848245
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A007947 (n + 1) + 1) * (n + 1 : ℤ) : ℚ) / 2

end

end A402997.P15811840157924848245

namespace A402997

/-- `(A007947(n+1)+1)*(n+1)/2` -/
def P15811840157924848245.Spec : Prop :=
  ∀ n, P15811840157924848245.a n = (A402997 (n + 1) : ℚ)

end A402997

/-! ## A402997.P13600062117426574897

`A001615(n+1)+A402998(n+1)`
-/

namespace A402997.P13600062117426574897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001615 (n + 1) + A402998 (n + 1)

end

end A402997.P13600062117426574897

namespace A402997

/-- `A001615(n+1)+A402998(n+1)` -/
def P13600062117426574897.Spec : Prop :=
  ∀ n, P13600062117426574897.a n = A402997 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13600062117426574897.correct : P13600062117426574897.Spec := by
  sequence_tactic Tactics.unfold_references [A402997] [A402997.P13600062117426574897.a, A402997.P1908169143712617677.f1, A402997.P1908169143712617677.a] [A001615, A001615.P12078511981713404634.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A402998, A402998.P153823619735063707.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a] {features := []}

end A402997

/-! ## A402997.P1908169143712617677

`∑{#}[n, (#+1)*A008683((n+1)/gcd(n+1, #+1))²]`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A402997

/-- `∑{#}[n, (#+1)*A008683((n+1)/gcd(n+1, #+1))²]` -/
def P1908169143712617677.Spec : Prop :=
  ∀ n, P1908169143712617677.a n = A402997 (n + 1)

theorem P1908169143712617677.correct : P1908169143712617677.Spec := by
  intro n
  simp only [A402997, Nat.add_sub_cancel]

end A402997

/-! ## A402997.P11530858852283773171

`(A078310(n+1)+n)/2`
-/

namespace A402997.P11530858852283773171
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A078310 (n + 1) + (n : ℤ) : ℚ) / 2

end

end A402997.P11530858852283773171

namespace A402997

/-- `(A078310(n+1)+n)/2` -/
def P11530858852283773171.Spec : Prop :=
  ∀ n, P11530858852283773171.a n = (A402997 (n + 1) : ℚ)

end A402997

/-! ## A402997.P177808245648406362

`∑[n+1]-A399586(n+1)`
-/

namespace A402997.P177808245648406362
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A399586 (n + 1)

end

end A402997.P177808245648406362

namespace A402997

/-- `∑[n+1]-A399586(n+1)` -/
def P177808245648406362.Spec : Prop :=
  ∀ n, P177808245648406362.a n = A402997 (n + 1)

end A402997

/-! ## A402997.P15962371063632070903

`(A064549(n+1)+n+1)/2`
-/

namespace A402997.P15962371063632070903
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064549 (n + 1) + (n + 1 : ℤ) : ℚ) / 2

end

end A402997.P15962371063632070903

namespace A402997

/-- `(A064549(n+1)+n+1)/2` -/
def P15962371063632070903.Spec : Prop :=
  ∀ n, P15962371063632070903.a n = (A402997 (n + 1) : ℚ)

end A402997

/-! ## A402997.P17935054316614895593

`(n+1)*A076618(n+1)/2`
-/

namespace A402997.P17935054316614895593
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * A076618 (n + 1) : ℚ) / 2

end

end A402997.P17935054316614895593

namespace A402997

/-- `(n+1)*A076618(n+1)/2` -/
def P17935054316614895593.Spec : Prop :=
  ∀ n, P17935054316614895593.a n = (A402997 (n + 1) : ℚ)

end A402997

/-! ## A402997.P16855389123680098973

`A000217(n+1)-(A403002(n+1)+A244963(n+1))`
-/

namespace A402997.P16855389123680098973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) - (A403002 (n + 1) + A244963 (n + 1))

end

end A402997.P16855389123680098973

namespace A402997

/-- `A000217(n+1)-(A403002(n+1)+A244963(n+1))` -/
def P16855389123680098973.Spec : Prop :=
  ∀ n, P16855389123680098973.a n = A402997 (n + 1)

end A402997

/-!
# A402998: Sum of the numbers k < n not dividing n such that n/gcd(n,k) is squarefree.

The programs for A402998, the canonical program `A402998.P153823619735063707` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402998 has offset 1).

The definition of A402998 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402998.P153823619735063707

`A402997(n+1)-A001615(n+1)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A402998

/-- `A402997(n+1)-A001615(n+1)` -/
def P153823619735063707.Spec : Prop :=
  ∀ n, P153823619735063707.a n = A402998 (n + 1)

theorem P153823619735063707.correct : P153823619735063707.Spec := by
  intro n
  simp only [A402998, Nat.add_sub_cancel]

end A402998

/-! ## A402998.P8075726279837959234

`A024816(n+1)-A403002(n+1)`
-/

namespace A402998.P8075726279837959234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024816 (n + 1) - A403002 (n + 1)

end

end A402998.P8075726279837959234

namespace A402998

/-- `A024816(n+1)-A403002(n+1)` -/
def P8075726279837959234.Spec : Prop :=
  ∀ n, P8075726279837959234.a n = A402998 (n + 1)

end A402998

