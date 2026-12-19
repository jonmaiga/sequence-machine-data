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
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C051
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
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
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
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A105017: Positions of records in A064097.

The programs for A105017, there is no canonical definition to state claims against.
-/

/-! ## A105017.P11955573494010803513

`fp[A073933(n+1)]+1`
-/

namespace A105017.P11955573494010803513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073933 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A105017.P11955573494010803513

/-! ## A105017.P8716252404110151444

`fo[A064097(n+1)]+1`
-/

namespace A105017.P8716252404110151444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064097 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A105017.P8716252404110151444

/-! ## A105017.P13458861714779493483

`A334111(∑[A175125(n)]-A175125(n))`
-/

namespace A105017.P13458861714779493483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175125 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334111 (∑ j ∈ Finset.range (n + 1), f1 j - A175125 n).toNat

end

end A105017.P13458861714779493483

/-! ## A105017.P335103293968680005

`fo[A117498(n+1)]+1`
-/

namespace A105017.P335103293968680005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117498 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A105017.P335103293968680005

/-! ## A105017.P13290353184405040617

`A094802(A297026(n+2))`
-/

namespace A105017.P13290353184405040617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094802 (A297026 (n + 2)).toNat

end

end A105017.P13290353184405040617

/-!
# A105018: Indices of the irregular primes.

The programs for A105018, there is no canonical definition to state claims against.
-/

/-! ## A105018.P8600725594924818040

`lt[0, A091888(n+2)]+2`
-/

namespace A105018.P8600725594924818040
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091888 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 2

end

end A105018.P8600725594924818040

/-! ## A105018.P11956990045333573457

`A000720(A000928(1+n))`
-/

namespace A105018.P11956990045333573457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A000928 (1 + n)).toNat

end

end A105018.P11956990045333573457

/-! ## A105018.P17260208911573016142

`A061395(A000928(n+1))`
-/

namespace A105018.P17260208911573016142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A000928 (n + 1)).toNat

end

end A105018.P17260208911573016142

/-! ## A105018.P17902398233052924670

`A003963(A000928(n+1))`
-/

namespace A105018.P17902398233052924670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A000928 (n + 1)).toNat

end

end A105018.P17902398233052924670

/-! ## A105018.P12841665343425199370

`A065864(A000928(n+1)+1)`
-/

namespace A105018.P12841665343425199370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065864 (A000928 (n + 1) + 1).toNat

end

end A105018.P12841665343425199370

/-! ## A105018.P17690524941245478618

`A230980(A000928(n+1)+1)`
-/

namespace A105018.P17690524941245478618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 (A000928 (n + 1) + 1).toNat

end

end A105018.P17690524941245478618

/-! ## A105018.P7394947334602534180

`A391765(A000928(n+1)-1)`
-/

namespace A105018.P7394947334602534180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391765 (A000928 (n + 1) - 1).toNat

end

end A105018.P7394947334602534180

/-! ## A105018.P12494895987110006194

`A204892(A000928(n+1)-2)`
-/

namespace A105018.P12494895987110006194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204892 (A000928 (n + 1) - 2).toNat

end

end A105018.P12494895987110006194

/-! ## A105018.P1151808269638705252

`A055396(or(1, A000928(n+1)))`
-/

namespace A105018.P1151808269638705252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (Int.lor 1 (A000928 (n + 1))).toNat

end

end A105018.P1151808269638705252

/-! ## A105018.P1578287409634790065

`A277707(or(1, A000928(n+1)))`
-/

namespace A105018.P1578287409634790065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277707 (Int.lor 1 (A000928 (n + 1))).toNat

end

end A105018.P1578287409634790065

/-! ## A105018.P14129691294879946154

`∑{d}[A000928(n+1), A049084(#)]`
-/

namespace A105018.P14129691294879946154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000928 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A049084 d

end

end A105018.P14129691294879946154

/-! ## A105018.P14902240302413659079

`A067004(A000928(2*n+1-n))`
-/

namespace A105018.P14902240302413659079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067004 (A000928 (2 * n + 1 - n)).toNat

end

end A105018.P14902240302413659079

/-!
# A105020: Array read by upward antidiagonals: row n (n >= 0) contains the numbers m^2 - n^2, m >= n+1.

The programs for A105020, the canonical program `A105020.P13422593106926396251` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A105020 has offset 0).

The definition of A105020 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A105020.P14381399503539453831

`1+2*row(n)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A105020.P14381399503539453831
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  1 + 2 * SequenceMachineLib.triRow n + SequenceMachineLib.triUpLeft a n

end

end A105020.P14381399503539453831

namespace A105020

/-- `1+2*row(n)+T(n-1,k-1)` -/
def P14381399503539453831.Spec : Prop :=
  ∀ n, (P14381399503539453831.a n : ℤ) = A105020 n

end A105020

/-! ## A105020.P11695647333971842040

`row(n)+1+row(n)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A105020.P11695647333971842040
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triRow n + 1 + (SequenceMachineLib.triRow n + SequenceMachineLib.triUpLeft a n)

end

end A105020.P11695647333971842040

namespace A105020

/-- `row(n)+1+row(n)+T(n-1,k-1)` -/
def P11695647333971842040.Spec : Prop :=
  ∀ n, (P11695647333971842040.a n : ℤ) = A105020 n

end A105020

/-! ## A105020.P2750477290949297415

`∑[2*char[∑[n]]]-1+T(n-1,k-1)` with `a(0)=1`
-/

namespace A105020.P2750477290949297415
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (if ∃ j, f2 j = n then 1 else 0)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1 + SequenceMachineLib.triUpLeft a n

end

end A105020.P2750477290949297415

namespace A105020

/-- `∑[2*char[∑[n]]]-1+T(n-1,k-1)` -/
def P2750477290949297415.Spec : Prop :=
  ∀ n, P2750477290949297415.a n = A105020 n

end A105020

/-! ## A105020.P9443160534094905957

`T(n,k-1)+2*(row(n)-col(n))+1` with `a(0)=1`
-/

namespace A105020.P9443160534094905957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triLeft a n + 2 * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) + 1

end

end A105020.P9443160534094905957

namespace A105020

/-- `T(n,k-1)+2*(row(n)-col(n))+1` -/
def P9443160534094905957.Spec : Prop :=
  ∀ n, P9443160534094905957.a n = A105020 n

end A105020

/-! ## A105020.P11261147021283004887

`(row(n)+1)²-(row(n)-col(n))²`
-/

namespace A105020.P11261147021283004887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triRow n + 1) ^ 2 : ℤ) - ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) ^ 2

end

end A105020.P11261147021283004887

namespace A105020

/-- `(row(n)+1)²-(row(n)-col(n))²` -/
def P11261147021283004887.Spec : Prop :=
  ∀ n, P11261147021283004887.a n = A105020 n

/-- Found by the tactic `unfold_references`. -/
theorem P11261147021283004887.correct : P11261147021283004887.Spec := by
  intro n
  simp only [A105020, Nat.add_sub_cancel, A105020.P11261147021283004887.a, A105020.P13422593106926396251.a, A059036, A059036.P14090632459187506294.a, A081493, A081493.P4701708159405145004.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A105020

/-! ## A105020.P11744371754838313286

`(2*row(n)-col(n)+1)*(col(n)+1)`
-/

namespace A105020.P11744371754838313286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) * (SequenceMachineLib.triCol n + 1 : ℤ)

end

end A105020.P11744371754838313286

namespace A105020

/-- `(2*row(n)-col(n)+1)*(col(n)+1)` -/
def P11744371754838313286.Spec : Prop :=
  ∀ n, P11744371754838313286.a n = A105020 n

/-- Found by the tactic `unfold_references`. -/
theorem P11744371754838313286.correct : P11744371754838313286.Spec := by
  intro n
  simp only [A105020, Nat.add_sub_cancel, A105020.P11744371754838313286.a, A105020.P13422593106926396251.a, A059036, A059036.P14090632459187506294.a, A081493, A081493.P4701708159405145004.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A105020

/-! ## A105020.P3135146589465108687

`T(n-1,k-1)+2*floor(sqrt(2*n+1)+1/2)-1` with `a(0)=1`
-/

namespace A105020.P3135146589465108687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + (2 * ⌊Real.sqrt (2 * n + 1 : ℝ) + ((1 : ℚ) / 2 : ℝ)⌋ - 1)

end

end A105020.P3135146589465108687

namespace A105020

/-- `T(n-1,k-1)+2*floor(sqrt(2*n+1)+1/2)-1` -/
def P3135146589465108687.Spec : Prop :=
  ∀ n, P3135146589465108687.a n = A105020 n

end A105020

/-! ## A105020.P6546394894899737270

`∑[char[∑[n]]]²-A025581(n)²`
-/

namespace A105020.P6546394894899737270
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - A025581 n ^ 2

end

end A105020.P6546394894899737270

namespace A105020

/-- `∑[char[∑[n]]]²-A025581(n)²` -/
def P6546394894899737270.Spec : Prop :=
  ∀ n, P6546394894899737270.a n = A105020 n

end A105020

/-! ## A105020.P11779045787514854388

`∑[char[∑[n]]]²-A095831(n+1)`
-/

namespace A105020.P11779045787514854388
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - A095831 (n + 1)

end

end A105020.P11779045787514854388

namespace A105020

/-- `∑[char[∑[n]]]²-A095831(n+1)` -/
def P11779045787514854388.Spec : Prop :=
  ∀ n, P11779045787514854388.a n = A105020 n

end A105020

/-! ## A105020.P13422593106926396251

`A081493(n+1)+A059036(n)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A105020

/-- `A081493(n+1)+A059036(n)` -/
def P13422593106926396251.Spec : Prop :=
  ∀ n, P13422593106926396251.a n = A105020 n

theorem P13422593106926396251.correct : P13422593106926396251.Spec := by
  intro n
  simp only [A105020]

end A105020

/-! ## A105020.P4775024431410055337

`A162610(n+1)+A004247(n)`
-/

namespace A105020.P4775024431410055337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162610 (n + 1) + A004247 n

end

end A105020.P4775024431410055337

namespace A105020

/-- `A162610(n+1)+A004247(n)` -/
def P4775024431410055337.Spec : Prop :=
  ∀ n, P4775024431410055337.a n = A105020 n

/-- Found by the tactic `unfold_references`. -/
theorem P4775024431410055337.correct : P4775024431410055337.Spec := by
  intro n
  simp only [A105020, Nat.add_sub_cancel, A105020.P4775024431410055337.a, A105020.P13422593106926396251.a, A004247, A004247.P2751605162508615148.a, A059036, A059036.P14090632459187506294.a, A081493, A081493.P4701708159405145004.a, A162610, A162610.P6374762696531714150.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A105020

/-! ## A105020.P12467235129238588160

`A112367(n)+A070543(n+1)`
-/

namespace A105020.P12467235129238588160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112367 n + A070543 (n + 1)

end

end A105020.P12467235129238588160

namespace A105020

/-- `A112367(n)+A070543(n+1)` -/
def P12467235129238588160.Spec : Prop :=
  ∀ n, P12467235129238588160.a n = A105020 n

end A105020

/-! ## A105020.P16165918691198208961

`A204250(n+1)+A079904(n)`
-/

namespace A105020.P16165918691198208961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204250 (n + 1) + A079904 n

end

end A105020.P16165918691198208961

namespace A105020

/-- `A204250(n+1)+A079904(n)` -/
def P16165918691198208961.Spec : Prop :=
  ∀ n, P16165918691198208961.a n = A105020 n

/-- Found by the tactic `unfold_references`. -/
theorem P16165918691198208961.correct : P16165918691198208961.Spec := by
  intro n
  simp only [A105020, Nat.add_sub_cancel, A105020.P16165918691198208961.a, A105020.P13422593106926396251.a, A059036, A059036.P14090632459187506294.a, A079904, A079904.P681072687927778273.a, A081493, A081493.P4701708159405145004.a, A204250, A204250.P2607520245277091701.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A105020

/-! ## A105020.P13671235678528166157

`A064801(n+1)-A055630(n)`
-/

namespace A105020.P13671235678528166157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064801 (n + 1) - A055630 n

end

end A105020.P13671235678528166157

namespace A105020

/-- `A064801(n+1)-A055630(n)` -/
def P13671235678528166157.Spec : Prop :=
  ∀ n, P13671235678528166157.a n = A105020 n

end A105020

/-! ## A105020.P13456978167258653364

`A094053(n+1)+A075362(n+1)`
-/

namespace A105020.P13456978167258653364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094053 (n + 1) + A075362 (n + 1)

end

end A105020.P13456978167258653364

namespace A105020

/-- `A094053(n+1)+A075362(n+1)` -/
def P13456978167258653364.Spec : Prop :=
  ∀ n, P13456978167258653364.a n = A105020 n

/-- Found by the tactic `unfold_references`. -/
theorem P13456978167258653364.correct : P13456978167258653364.Spec := by
  intro n
  simp only [A105020, Nat.add_sub_cancel, A105020.P13456978167258653364.a, A105020.P13422593106926396251.a, A059036, A059036.P14090632459187506294.a, A075362, A075362.P14519753816398962141.a, A081493, A081493.P4701708159405145004.a, A094053, A094053.P7632435431613033853.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A105020

/-! ## A105020.P13220885441218077144

`A141419(n+1)+A141418(n+1)`
-/

namespace A105020.P13220885441218077144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141419 (n + 1) + A141418 (n + 1)

end

end A105020.P13220885441218077144

namespace A105020

/-- `A141419(n+1)+A141418(n+1)` -/
def P13220885441218077144.Spec : Prop :=
  ∀ n, P13220885441218077144.a n = A105020 n

end A105020

/-! ## A105020.P5198727526766406114

`A002260(n+1)*A128076(n+1)`
-/

namespace A105020.P5198727526766406114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A128076 (n + 1)

end

end A105020.P5198727526766406114

namespace A105020

/-- `A002260(n+1)*A128076(n+1)` -/
def P5198727526766406114.Spec : Prop :=
  ∀ n, P5198727526766406114.a n = A105020 n

/-- Found by the tactic `unfold_references`. -/
theorem P5198727526766406114.correct : P5198727526766406114.Spec := by
  intro n
  simp only [A105020, Nat.add_sub_cancel, A105020.P5198727526766406114.a, A105020.P13422593106926396251.a, A002260, A002260.P9170571874073898642.a, A059036, A059036.P14090632459187506294.a, A081493, A081493.P4701708159405145004.a, A128076, A128076.P18422387938473498740.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A105020

/-! ## A105020.P9178840035084617311

`(A002262(n)+1)*A128076(n+1)`
-/

namespace A105020.P9178840035084617311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002262 n + 1) * A128076 (n + 1)

end

end A105020.P9178840035084617311

namespace A105020

/-- `(A002262(n)+1)*A128076(n+1)` -/
def P9178840035084617311.Spec : Prop :=
  ∀ n, P9178840035084617311.a n = A105020 n

/-- Found by the tactic `unfold_references`. -/
theorem P9178840035084617311.correct : P9178840035084617311.Spec := by
  intro n
  simp only [A105020, Nat.add_sub_cancel, A105020.P9178840035084617311.a, A105020.P13422593106926396251.a, A002262, A002262.P17823619022233514403.a, A059036, A059036.P14090632459187506294.a, A081493, A081493.P4701708159405145004.a, A128076, A128076.P18422387938473498740.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A105020

/-! ## A105020.P10880060936559365257

`(A294317(n)+1)*A002260(n+1)`
-/

namespace A105020.P10880060936559365257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A294317 n + 1) * A002260 (n + 1)

end

end A105020.P10880060936559365257

namespace A105020

/-- `(A294317(n)+1)*A002260(n+1)` -/
def P10880060936559365257.Spec : Prop :=
  ∀ n, P10880060936559365257.a n = A105020 n

/-- Found by the tactic `unfold_references`. -/
theorem P10880060936559365257.correct : P10880060936559365257.Spec := by
  intro n
  simp only [A105020, Nat.add_sub_cancel, A105020.P10880060936559365257.a, A105020.P13422593106926396251.a, A002260, A002260.P9170571874073898642.a, A059036, A059036.P14090632459187506294.a, A081493, A081493.P4701708159405145004.a, A294317, A294317.P6597418737474744620.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A105020

/-! ## A105020.P6977949000542144401

`A093995(n+1)-log2(A130321(n))²`
-/

namespace A105020.P6977949000542144401
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A093995 (n + 1) : ℝ) - Real.logb 2 (A130321 n : ℝ) ^ 2

end

end A105020.P6977949000542144401

namespace A105020

/-- `A093995(n+1)-log2(A130321(n))²` -/
def P6977949000542144401.Spec : Prop :=
  ∀ n, P6977949000542144401.a n = (A105020 n : ℝ)

end A105020

/-!
# A105022: Entries in the n-th row of Pascal's triangle that have the 2's bit set in their binary expansion.

The programs for A105022, there is no canonical definition to state claims against.
-/

/-! ## A105022.P12946326922690335286

`A382723(n)-A270438(n)`
-/

namespace A105022.P12946326922690335286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382723 n - A270438 n

end

end A105022.P12946326922690335286

/-! ## A105022.P17993635139001009135

`(A384715(n)-A001316(n))/2`
-/

namespace A105022.P17993635139001009135
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A384715 n - A001316 n : ℚ) / 2

end

end A105022.P17993635139001009135

/-! ## A105022.P5569755804133284458

`(A384715(n)-A060632(2*n))/2`
-/

namespace A105022.P5569755804133284458
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A384715 n - A060632 (2 * n) : ℚ) / 2

end

end A105022.P5569755804133284458

/-! ## A105022.P5770237184817201356

`(A384715(n)-2^A000120(n))/2`
-/

namespace A105022.P5770237184817201356
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A384715 n : ℚ) - (2 : ℚ) ^ (A000120 n : ℤ)) / 2

end

end A105022.P5770237184817201356

/-! ## A105022.P4129152846692449734

`1+n-(A270438(n)+A249732(n))`
-/

namespace A105022.P4129152846692449734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) - (A270438 n + A249732 n)

end

end A105022.P4129152846692449734

/-! ## A105022.P9488588097601333030

`A026741(A384715(n)-sqrt(A102376(n)))`
-/

namespace A105022.P9488588097601333030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (SequenceMachineLib.roundAway ((A384715 n : ℝ) - Real.sqrt (A102376 n : ℝ))).toNat

end

end A105022.P9488588097601333030

/-! ## A105022.P16286957468415914228

`A001316(n)+A163000(n)-A270438(n)`
-/

namespace A105022.P16286957468415914228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 n + (A163000 n - A270438 n)

end

end A105022.P16286957468415914228

/-! ## A105022.P457541570527745749

`A163000(n)-A270438(n)+A038573(n)+1`
-/

namespace A105022.P457541570527745749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163000 n - A270438 n + (A038573 n + 1)

end

end A105022.P457541570527745749

/-! ## A105022.P8514383224230915300

`((A270438(n)+A249732(n))*A000096(n))%(n+1)`
-/

namespace A105022.P8514383224230915300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((A270438 n + A249732 n) * A000096 n) (n + 1 : ℤ)

end

end A105022.P8514383224230915300

/-!
# A105023: a(n) = A102370(n) - n. Or, 2*A103185(n).

The programs for A105023, there is no canonical definition to state claims against.
-/

/-! ## A105023.P8298243504840178637

`2*A103185(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A105023.P8298243504840178637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A103185 n

end

end A105023.P8298243504840178637

/-! ## A105023.P16104250730772446683

`A102370(n)-n`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A105023.P16104250730772446683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102370 n - (n : ℤ)

end

end A105023.P16104250730772446683

/-! ## A105023.P15961389053210107183

`A105228(1+n)-(1+n)`
-/

namespace A105023.P15961389053210107183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105228 (1 + n) - (1 + n : ℤ)

end

end A105023.P15961389053210107183

/-! ## A105023.P4667003486147613978

`∑[A104378(abs(1-n))]-(n+3)`
-/

namespace A105023.P4667003486147613978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104378 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n + 3 : ℤ)

end

end A105023.P4667003486147613978

/-! ## A105023.P12762888461101205591

`A005843(A103185(n))`
-/

namespace A105023.P12762888461101205591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A103185 n).toNat

end

end A105023.P12762888461101205591

/-! ## A105023.P2633667070799578709

`A047540(A103185(n)+1)`
-/

namespace A105023.P2633667070799578709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047540 (A103185 n + 1).toNat

end

end A105023.P2633667070799578709

/-! ## A105023.P8841411148676470807

`A023443(A105228(n+1)-n)`
-/

namespace A105023.P8841411148676470807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A105228 (n + 1) - (n : ℤ)).toNat

end

end A105023.P8841411148676470807

/-! ## A105023.P13455850969196972006

`∑[A104378(n)]-A104378(n)-n`
-/

namespace A105023.P13455850969196972006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104378 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A104378 n - (n : ℤ)

end

end A105023.P13455850969196972006

/-! ## A105023.P3176331786092700774

`A105027(comp[∑[2^n]])-n`
-/

namespace A105023.P3176331786092700774
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105027 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) - (n : ℤ)

end

end A105023.P3176331786092700774

/-!
# A105024: a(n) = A102371(n) + n. Or, 2*A103745.

The programs for A105024, there is no canonical definition to state claims against.
-/

/-! ## A105024.P16408334090128276852

`2*and(a(n-1)+1, -n)` with `a(0)=0`
-/

namespace A105024.P16408334090128276852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 * Int.land (a (n - 1) + 1) (-(n : ℤ))

end

end A105024.P16408334090128276852

/-! ## A105024.P12436908467977160938

`and(1-2*n, 2*(a(n-1)+1))` with `a(0)=0`
-/

namespace A105024.P12436908467977160938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.land (1 - (2 * n : ℤ)) (2 * (a (n - 1) + 1))

end

end A105024.P12436908467977160938

/-! ## A105024.P9974017189478044319

`xor(or(2, a(n-1))-n, a(n-1))+n` with `a(0)=0`
-/

namespace A105024.P9974017189478044319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.xor (Int.lor 2 (a (n - 1)) - (n : ℤ)) (a (n - 1)) + (n : ℤ)

end

end A105024.P9974017189478044319

/-! ## A105024.P2054765158816012156

`xor(a(n-1)+1-n, a(n-1)+1)+n` with `a(0)=0`
-/

namespace A105024.P2054765158816012156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.xor (a (n - 1) + (1 - (n : ℤ))) (a (n - 1) + 1) + (n : ℤ)

end

end A105024.P2054765158816012156

/-! ## A105024.P11866400172255936049

`n-(xor(1, 2-xor(a(n-1)-n, a(n-1)))-3)` with `a(0)=0`
-/

namespace A105024.P11866400172255936049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n : ℤ) - (Int.xor 1 (2 - Int.xor (a (n - 1) - (n : ℤ)) (a (n - 1))) - 3)

end

end A105024.P11866400172255936049

/-!
# A105025: Write numbers in binary under each other; to get the next block of 2^k (k >= 0) terms of the sequence, start at 2^k, read diagonals in downward direction and convert to decimal.

The programs for A105025, there is no canonical definition to state claims against.
-/

/-! ## A105025.P2210835797835570739

`fo[A214416(n)]`
-/

namespace A105025.P2210835797835570739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214416 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A105025.P2210835797835570739

/-! ## A105025.P3996598977755789891

`A103530(A070939(n)+1+n)-1`
-/

namespace A105025.P3996598977755789891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103530 (A070939 n + 1 + (n : ℤ)).toNat - 1

end

end A105025.P3996598977755789891

/-! ## A105025.P4561364416374156317

`A105033(comp[∑[A000051(n)]])`
-/

namespace A105025.P4561364416374156317
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105033 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A105025.P4561364416374156317

/-! ## A105025.P6251560234641749127

`A028897(A105026(n))`
-/

namespace A105025.P6251560234641749127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028897 (A105026 n).toNat

end

end A105025.P6251560234641749127

/-!
# A105026: Binary equivalents of A105025.

The programs for A105026, there is no canonical definition to state claims against.
-/

/-! ## A105026.P13435274364244972713

`A007088(A105025(n))`
-/

namespace A105026.P13435274364244972713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A105025 n).toNat

end

end A105026.P13435274364244972713

/-! ## A105026.P9418851006637924420

`A185544(2*A105025(n))`
-/

namespace A105026.P9418851006637924420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A105025 n).toNat

end

end A105026.P9418851006637924420

/-! ## A105026.P1858525013997334733

`A007089(A005836(A105025(n)+1))`
-/

namespace A105026.P1858525013997334733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007089 (A005836 (A105025 n + 1).toNat).toNat

end

end A105026.P1858525013997334733

/-! ## A105026.P7975526315892996667

`A105034(floor(log2(A002064(n))))`
-/

namespace A105026.P7975526315892996667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105034 (Nat.log 2 (A002064 n).toNat)

end

end A105026.P7975526315892996667

/-!
# A105027: Write numbers in binary under each other; to get the next block of 2^k (k >= 0) terms of the sequence, start at 2^k, read diagonals in upward direction and convert to decimal.

The programs for A105027, there is no canonical definition to state claims against.
-/

/-! ## A105027.P11846294679036386798

`fo[A214417(n)]`
-/

namespace A105027.P11846294679036386798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214417 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A105027.P11846294679036386798

/-! ## A105027.P9877454264592455062

`A102370(A182220(1+n))%A062383(n)`
-/

namespace A105027.P9877454264592455062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A102370 (A182220 (1 + n)).toNat) (A062383 n)

end

end A105027.P9877454264592455062

/-! ## A105027.P9385085043457859584

`A028897(ceil(A105028(n)/5))`
-/

namespace A105027.P9385085043457859584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028897 ⌈(A105028 n : ℚ) / 5⌉.toNat

end

end A105027.P9385085043457859584

/-! ## A105027.P14690304282735064200

`A214417(A214417(A214417(n)%A078862(n+1)))`
-/

namespace A105027.P14690304282735064200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214417 (A214417 (Int.tmod (A214417 n) (A078862 (n + 1))).toNat).toNat

end

end A105027.P14690304282735064200

/-! ## A105027.P9192717783230358276

`A028897(A105028(n))`
-/

namespace A105027.P9192717783230358276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028897 (A105028 n).toNat

end

end A105027.P9192717783230358276

/-!
# A105028: Binary equivalents of A105027.

The programs for A105028, there is no canonical definition to state claims against.
-/

/-! ## A105028.P3091305673372878862

`A007088(A105027(n))`
-/

namespace A105028.P3091305673372878862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A105027 n).toNat

end

end A105028.P3091305673372878862

/-! ## A105028.P15670497345828599603

`A185544(2*A105027(n))`
-/

namespace A105028.P15670497345828599603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A105027 n).toNat

end

end A105028.P15670497345828599603

/-! ## A105028.P17690075937350542353

`A105026(A214416(A105027(n)%A000079(n)))`
-/

namespace A105028.P17690075937350542353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105026 (A214416 (Int.tmod (A105027 n) (A000079 n)).toNat).toNat

end

end A105028.P17690075937350542353

/-!
# A105030: Binary equivalents of A105029.

The programs for A105030, there is no canonical definition to state claims against.
-/

/-! ## A105030.P6593084711113272041

`A007088(A105029(n))`
-/

namespace A105030.P6593084711113272041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A105029 n).toNat

end

end A105030.P6593084711113272041

/-! ## A105030.P15465252723667637890

`A185544(2*A105029(n))`
-/

namespace A105030.P15465252723667637890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A105029 n).toNat

end

end A105030.P15465252723667637890

/-! ## A105030.P11371755035399442889

`A105026(or(n, A214416(A105029(n))))`
-/

namespace A105030.P11371755035399442889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105026 (Int.lor (n : ℤ) (A214416 (A105029 n).toNat)).toNat

end

end A105030.P11371755035399442889

/-!
# A105031: Binary equivalents of A103185.

The programs for A105031, there is no canonical definition to state claims against.
-/

/-! ## A105031.P15703407363976437894

`A007088(A103185(n))`
-/

namespace A105031.P15703407363976437894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A103185 n).toNat

end

end A105031.P15703407363976437894

/-! ## A105031.P9866211679734282451

`A185544(A105023(n))`
-/

namespace A105031.P9866211679734282451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (A105023 n).toNat

end

end A105031.P9866211679734282451

/-!
# A105032: Binary equivalents of A103745.

The programs for A105032, the canonical program `A105032.P9866371612079488807` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A105032 has offset 1).

The definition of A105032 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007088, A103745, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A105032.P9866371612079488807

`A007088(A103745(n+1))`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A105032

/-- `A007088(A103745(n+1))` -/
def P9866371612079488807.Spec : Prop :=
  ∀ n, P9866371612079488807.a n = A105032 (n + 1)

theorem P9866371612079488807.correct : P9866371612079488807.Spec := by
  intro n
  simp only [A105032, Nat.add_sub_cancel]

end A105032

/-! ## A105032.P12034997084793359375

`A011557(n)+A007088(A103528(n+1))`
-/

namespace A105032.P12034997084793359375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011557 n + A007088 (A103528 (n + 1)).toNat

end

end A105032.P12034997084793359375

namespace A105032

/-- `A011557(n)+A007088(A103528(n+1))` -/
def P12034997084793359375.Spec : Prop :=
  ∀ n, P12034997084793359375.a n = A105032 (n + 1)

end A105032

/-! ## A105032.P2204385856499989017

`A007088(record[and(2*a(n-1)+1, -(n+1))])` with `a(0)=1, a(1)=1`
-/

namespace A105032.P2204385856499989017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  Int.land (2 * f1 (n - 1) + 1) (-(n + 1 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A105032.P2204385856499989017

namespace A105032

/-- `A007088(record[and(2*a(n-1)+1, -(n+1))])` -/
def P2204385856499989017.Spec : Prop :=
  ∀ n, P2204385856499989017.a n = A105032 (n + 1)

end A105032

/-! ## A105032.P14589922091011872954

`A185544(A105024(n+1))`
-/

namespace A105032.P14589922091011872954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (A105024 (n + 1)).toNat

end

end A105032.P14589922091011872954

namespace A105032

/-- `A185544(A105024(n+1))` -/
def P14589922091011872954.Spec : Prop :=
  ∀ n, P14589922091011872954.a n = A105032 (n + 1)

end A105032

/-!
# A105033: Read binary numbers downwards to the right.

The programs for A105033, there is no canonical definition to state claims against.
-/

/-! ## A105033.P891481967429535481

`xor(a(n-1), n-a(n-1))` with `a(0)=0`
-/

namespace A105033.P891481967429535481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.xor (a (n - 1)) ((n : ℤ) - a (n - 1))

end

end A105033.P891481967429535481

/-! ## A105033.P16452326720971511412

`n-2*and(n-a(n-1), a(n-1))` with `a(0)=0`
-/

namespace A105033.P16452326720971511412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n : ℤ) - 2 * Int.land ((n : ℤ) - a (n - 1)) (a (n - 1))

end

end A105033.P16452326720971511412

/-! ## A105033.P15594017009372979095

`2*or(n-a(n-1), a(n-1))-n` with `a(0)=0`
-/

namespace A105033.P15594017009372979095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 * Int.lor ((n : ℤ) - a (n - 1)) (a (n - 1)) - (n : ℤ)

end

end A105033.P15594017009372979095

/-! ## A105033.P7755206758069609384

`A103530(2+n)-1`
-/

namespace A105033.P7755206758069609384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103530 (2 + n) - 1

end

end A105033.P7755206758069609384

/-! ## A105033.P6782754321772306385

`n-2*A103528(n+1)`
-/

namespace A105033.P6782754321772306385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2 * A103528 (n + 1)

end

end A105033.P6782754321772306385

/-! ## A105033.P4002914312773048895

`A023443(A103530(n+2))`
-/

namespace A105033.P4002914312773048895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A103530 (n + 2)).toNat

end

end A105033.P4002914312773048895

/-! ## A105033.P14488086243378929489

`n-A005843(A103528(n+1))`
-/

namespace A105033.P14488086243378929489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A005843 (A103528 (n + 1)).toNat

end

end A105033.P14488086243378929489

/-! ## A105033.P11738992990913182713

`A126646(n)-A102371(n+1)`
-/

namespace A105033.P11738992990913182713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n - A102371 (n + 1)

end

end A105033.P11738992990913182713

/-! ## A105033.P2665398136886069384

`A000225(n+1)-A102371(n+1)`
-/

namespace A105033.P2665398136886069384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) - A102371 (n + 1)

end

end A105033.P2665398136886069384

/-! ## A105033.P10402779673236566066

`A087100(2*n+1)-A102371(n+1)`
-/

namespace A105033.P10402779673236566066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087100 (2 * n + 1) - A102371 (n + 1)

end

end A105033.P10402779673236566066

/-!
# A105034: Binary equivalents of A105033.

The programs for A105034, there is no canonical definition to state claims against.
-/

/-! ## A105034.P19689593492704270

`A007088(A105033(n))`
-/

namespace A105034.P19689593492704270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A105033 n).toNat

end

end A105034.P19689593492704270

/-! ## A105034.P165921387930596436

`A185544(2*A105033(n))`
-/

namespace A105034.P165921387930596436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A105033 n).toNat

end

end A105034.P165921387930596436

/-! ## A105034.P13936114968707948654

`A256078(A102371(n+1))`
-/

namespace A105034.P13936114968707948654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256078 (A102371 (n + 1)).toNat

end

end A105034.P13936114968707948654

/-! ## A105034.P892034088247102976

`A103181(A001353(n))`
-/

namespace A105034.P892034088247102976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103181 (A001353 n).toNat

end

end A105034.P892034088247102976

/-!
# A105036: a(n) = 26*a(n-2) - a(n-4) + 12, with a(0) = 0, a(1) = 4, a(2) = 8, a(3) = 116.

The programs for A105036, the canonical program `A105036.P7068265146270782326` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A105036 has offset 0).

The definition of A105036 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `26*a(n-2)-a(n-4)+12` (program `A105036.P7068265146270782326`, by `A105036.P7068265146270782326.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A105036.P13731819387910378657

`ogf((4x+4x^2+4x^3)/(1-x-26x^2+26x^3+x^4-x^5))`
-/

namespace A105036.P13731819387910378657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, 4, 4] [1, -1, -26, 26, 1, -1] n

end

end A105036.P13731819387910378657

namespace A105036

/-- `ogf((4x+4x^2+4x^3)/(1-x-26x^2+26x^3+x^4-x^5))` -/
def P13731819387910378657.Spec : Prop :=
  ∀ n, P13731819387910378657.a n = A105036 n

/-- Found by the tactic `generating_function`. -/
theorem P13731819387910378657.correct : P13731819387910378657.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A105036, Nat.add_sub_cancel, A105036.P13731819387910378657.a, A105036.P7068265146270782326.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A105036

/-! ## A105036.P7068265146270782326

`26*a(n-2)-a(n-4)+12` with `a(0)=0, a(1)=4, a(2)=8, a(3)=116`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A105036

/-- `26*a(n-2)-a(n-4)+12` -/
def P7068265146270782326.Spec : Prop :=
  ∀ n, P7068265146270782326.a n = A105036 n

theorem P7068265146270782326.correct : P7068265146270782326.Spec := by
  intro n
  simp only [A105036]

end A105036

/-!
# A105037: a(n) = 22*a(n-2) - a(n-4) + 10, for n > 3, with a(0) = 0, a(1) = 4, a(2) = 6, a(3) = 98.

The programs for A105037, the canonical program `A105037.P8181965783884941926` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A105037 has offset 0).

The definition of A105037 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `22*a(n-2)-a(n-4)+10` (program `A105037.P8181965783884941926`, by `A105037.P8181965783884941926.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A105037.P1148880933662065194

`ogf((4x+2x^2+4x^3)/(1-x-22x^2+22x^3+x^4-x^5))`
-/

namespace A105037.P1148880933662065194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, 2, 4] [1, -1, -22, 22, 1, -1] n

end

end A105037.P1148880933662065194

namespace A105037

/-- `ogf((4x+2x^2+4x^3)/(1-x-22x^2+22x^3+x^4-x^5))` -/
def P1148880933662065194.Spec : Prop :=
  ∀ n, P1148880933662065194.a n = A105037 n

/-- Found by the tactic `generating_function`. -/
theorem P1148880933662065194.correct : P1148880933662065194.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A105037, Nat.add_sub_cancel, A105037.P1148880933662065194.a, A105037.P8181965783884941926.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A105037

/-! ## A105037.P8181965783884941926

`22*a(n-2)-a(n-4)+10` with `a(0)=0, a(1)=4, a(2)=6, a(3)=98`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A105037

/-- `22*a(n-2)-a(n-4)+10` -/
def P8181965783884941926.Spec : Prop :=
  ∀ n, P8181965783884941926.a n = A105037 n

theorem P8181965783884941926.correct : P8181965783884941926.Spec := by
  intro n
  simp only [A105037]

end A105037

/-!
# A105038: Nonnegative n such that 6*n^2 + 6*n + 1 is a square.

The programs for A105038, the canonical program `A105038.P11189707905644348297` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A105038 has offset 0).

The definition of A105038 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A105038.P12236939019457195779

`ogf(4x/(1-11x+11x^2-x^3))`
-/

namespace A105038.P12236939019457195779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4] [1, -11, 11, -1] n

end

end A105038.P12236939019457195779

namespace A105038

/-- `ogf(4x/(1-11x+11x^2-x^3))` -/
def P12236939019457195779.Spec : Prop :=
  ∀ n, P12236939019457195779.a n = A105038 n

/-- Found by the tactic `generating_function`. -/
theorem P12236939019457195779.correct : P12236939019457195779.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A105038, Nat.add_sub_cancel, A105038.P12236939019457195779.a, A105038.P11189707905644348297.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A105038

/-! ## A105038.P11189707905644348297

`11*a(n-1)-11*a(n-2)+a(n-3)` with `a(0)=0, a(1)=4, a(2)=44`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A105038

/-- `11*a(n-1)-11*a(n-2)+a(n-3)` -/
def P11189707905644348297.Spec : Prop :=
  ∀ n, P11189707905644348297.a n = A105038 n

theorem P11189707905644348297.correct : P11189707905644348297.Spec := by
  intro n
  simp only [A105038]

end A105038

/-! ## A105038.P14514773546076184794

`(A072256(n+1)-1)/2`
-/

namespace A105038.P14514773546076184794
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A072256 (n + 1) - 1 : ℚ) / 2

end

end A105038.P14514773546076184794

namespace A105038

/-- `(A072256(n+1)-1)/2` -/
def P14514773546076184794.Spec : Prop :=
  ∀ n, P14514773546076184794.a n = (A105038 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14514773546076184794.correct : P14514773546076184794.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105038] [A105038.P14514773546076184794.a, A105038.P11189707905644348297.a] [A072256, A072256.P9120941789255463504.a]

end A105038

/-! ## A105038.P6612329323408310020

`∑[ogf(4x/(1-10x+x^2))]`
-/

namespace A105038.P6612329323408310020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4] [1, -10, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A105038.P6612329323408310020

namespace A105038

/-- `∑[ogf(4x/(1-10x+x^2))]` -/
def P6612329323408310020.Spec : Prop :=
  ∀ n, P6612329323408310020.a n = A105038 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6612329323408310020.correct : P6612329323408310020.Spec := by
  sequence_tactic Tactics.keepers_merged [A105038] [A105038.P6612329323408310020.f1, A105038.P6612329323408310020.a, A105038.P11189707905644348297.a] []

end A105038

/-! ## A105038.P18178098307023484758

`∑[10*a(n-1)-a(n-2)]` with `a(0)=0, a(1)=4`
-/

namespace A105038.P18178098307023484758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 4] fun n f1 =>
  10 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A105038.P18178098307023484758

namespace A105038

/-- `∑[10*a(n-1)-a(n-2)]` -/
def P18178098307023484758.Spec : Prop :=
  ∀ n, P18178098307023484758.a n = A105038 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18178098307023484758.correct : P18178098307023484758.Spec := by
  sequence_tactic Tactics.keepers_merged [A105038] [A105038.P18178098307023484758.f1, A105038.P18178098307023484758.a, A105038.P11189707905644348297.a] []

end A105038

/-! ## A105038.P9472523629324629216

`10*a(n-1)-a(n-2)+4` with `a(0)=0, a(1)=4`
-/

namespace A105038.P9472523629324629216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 4] fun n a =>
  10 * a (n - 1) - a (n - 2) + 4

end

end A105038.P9472523629324629216

namespace A105038

/-- `10*a(n-1)-a(n-2)+4` -/
def P9472523629324629216.Spec : Prop :=
  ∀ n, P9472523629324629216.a n = A105038 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9472523629324629216.correct : P9472523629324629216.Spec := by
  sequence_tactic Tactics.keepers_merged [A105038] [A105038.P9472523629324629216.a, A105038.P11189707905644348297.a] []

end A105038

/-! ## A105038.P14829764169420447428

`1/2*∑{#}[n-1, 8^(#+1)*C(n+#+1, 2*(#+1))]`
-/

namespace A105038.P14829764169420447428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * ((∑ k ∈ Finset.range (f1 n + 1).toNat, 8 ^ (k + 1) * Nat.choose (n + (k + 1)) (2 * (k + 1)) : ℕ) : ℚ)

end

end A105038.P14829764169420447428

namespace A105038

/-- `1/2*∑{#}[n-1, 8^(#+1)*C(n+#+1, 2*(#+1))]` -/
def P14829764169420447428.Spec : Prop :=
  ∀ n, P14829764169420447428.a n = (A105038 n : ℚ)

end A105038

/-! ## A105038.P8429069361677775467

`∑[A122652(n)]`
-/

namespace A105038.P8429069361677775467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122652 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A105038.P8429069361677775467

namespace A105038

/-- `∑[A122652(n)]` -/
def P8429069361677775467.Spec : Prop :=
  ∀ n, P8429069361677775467.a n = A105038 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8429069361677775467.correct : P8429069361677775467.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105038] [A105038.P8429069361677775467.f1, A105038.P8429069361677775467.a, A105038.P11189707905644348297.a] [A122652, A122652.P586422497315091442.a]

end A105038

/-! ## A105038.P13413775853876697053

`floor(A138288(n)/2)`
-/

namespace A105038.P13413775853876697053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A138288 n : ℚ) / 2⌋

end

end A105038.P13413775853876697053

namespace A105038

/-- `floor(A138288(n)/2)` -/
def P13413775853876697053.Spec : Prop :=
  ∀ n, P13413775853876697053.a n = A105038 n

end A105038

/-! ## A105038.P15793383643350607511

`floor(A157085(n)/3)`
-/

namespace A105038.P15793383643350607511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A157085 n : ℚ) / 3⌋

end

end A105038.P15793383643350607511

namespace A105038

/-- `floor(A157085(n)/3)` -/
def P15793383643350607511.Spec : Prop :=
  ∀ n, P15793383643350607511.a n = A105038 n

end A105038

/-! ## A105038.P9798581031625437403

`∑[2*A001078(n)]`
-/

namespace A105038.P9798581031625437403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001078 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A105038.P9798581031625437403

namespace A105038

/-- `∑[2*A001078(n)]` -/
def P9798581031625437403.Spec : Prop :=
  ∀ n, P9798581031625437403.a n = A105038 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9798581031625437403.correct : P9798581031625437403.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105038] [A105038.P9798581031625437403.f1, A105038.P9798581031625437403.a, A105038.P11189707905644348297.a] [A001078, A001078.P5768478573712416427.a]

end A105038

/-! ## A105038.P6815618143130049491

`∑[4*A004189(n)]`
-/

namespace A105038.P6815618143130049491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A004189 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A105038.P6815618143130049491

namespace A105038

/-- `∑[4*A004189(n)]` -/
def P6815618143130049491.Spec : Prop :=
  ∀ n, P6815618143130049491.a n = A105038 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6815618143130049491.correct : P6815618143130049491.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105038] [A105038.P6815618143130049491.f1, A105038.P6815618143130049491.a, A105038.P11189707905644348297.a] [A004189, A004189.P15540389601031025057.a]

end A105038

/-! ## A105038.P15137249240176095712

`A054318(n+1)-1`
-/

namespace A105038.P15137249240176095712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054318 (n + 1) - 1

end

end A105038.P15137249240176095712

namespace A105038

/-- `A054318(n+1)-1` -/
def P15137249240176095712.Spec : Prop :=
  ∀ n, P15137249240176095712.a n = A105038 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15137249240176095712.correct : P15137249240176095712.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105038] [A105038.P15137249240176095712.a, A105038.P11189707905644348297.a] [A054318, A054318.P483928478254417729.a]

end A105038

/-! ## A105038.P8727574204905941291

`floor(A072256(n+1)/2)`
-/

namespace A105038.P8727574204905941291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A072256 (n + 1) : ℚ) / 2⌋

end

end A105038.P8727574204905941291

namespace A105038

/-- `floor(A072256(n+1)/2)` -/
def P8727574204905941291.Spec : Prop :=
  ∀ n, P8727574204905941291.a n = A105038 n

end A105038

/-! ## A105038.P4608433642701804691

`floor(A041007(2*n)/2)`
-/

namespace A105038.P4608433642701804691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A041007 (2 * n) : ℚ) / 2⌋

end

end A105038.P4608433642701804691

namespace A105038

/-- `floor(A041007(2*n)/2)` -/
def P4608433642701804691.Spec : Prop :=
  ∀ n, P4608433642701804691.a n = A105038 n

end A105038

/-! ## A105038.P13194475662981623330

`floor(A041039(2*n)/2)`
-/

namespace A105038.P13194475662981623330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A041039 (2 * n) : ℚ) / 2⌋

end

end A105038.P13194475662981623330

namespace A105038

/-- `floor(A041039(2*n)/2)` -/
def P13194475662981623330.Spec : Prop :=
  ∀ n, P13194475662981623330.a n = A105038 n

end A105038

/-! ## A105038.P11791321329345240933

`floor(A142239(2*n)/2)`
-/

namespace A105038.P11791321329345240933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A142239 (2 * n) : ℚ) / 2⌋

end

end A105038.P11791321329345240933

namespace A105038

/-- `floor(A142239(2*n)/2)` -/
def P11791321329345240933.Spec : Prop :=
  ∀ n, P11791321329345240933.a n = A105038 n

end A105038

/-! ## A105038.P5930064889463783510

`∑[A204519(3*(n+1))]`
-/

namespace A105038.P5930064889463783510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204519 (3 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A105038.P5930064889463783510

namespace A105038

/-- `∑[A204519(3*(n+1))]` -/
def P5930064889463783510.Spec : Prop :=
  ∀ n, P5930064889463783510.a n = A105038 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5930064889463783510.correct : P5930064889463783510.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105038] [A105038.P5930064889463783510.f1, A105038.P5930064889463783510.a, A105038.P11189707905644348297.a] [A204519, A204519.P4349383431821657763.a]

end A105038

/-! ## A105038.P6067845147859832504

`(A031138(n+1)-1)/3`
-/

namespace A105038.P6067845147859832504
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A031138 (n + 1) - 1 : ℚ) / 3

end

end A105038.P6067845147859832504

namespace A105038

/-- `(A031138(n+1)-1)/3` -/
def P6067845147859832504.Spec : Prop :=
  ∀ n, P6067845147859832504.a n = (A105038 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6067845147859832504.correct : P6067845147859832504.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105038] [A105038.P6067845147859832504.a, A105038.P11189707905644348297.a] [A031138, A031138.P14402222758888035602.a]

end A105038

/-! ## A105038.P14902744325877266545

`floor(A080872(2*n+1)/2)`
-/

namespace A105038.P14902744325877266545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A080872 (2 * n + 1) : ℚ) / 2⌋

end

end A105038.P14902744325877266545

namespace A105038

/-- `floor(A080872(2*n+1)/2)` -/
def P14902744325877266545.Spec : Prop :=
  ∀ n, P14902744325877266545.a n = A105038 n

end A105038

/-!
# A105039: Number of compositions of n with unique smallest part.

The programs for A105039, there is no canonical definition to state claims against.
-/

/-! ## A105039.P2256668324586794328

`2^n-A363224(n+1)`
-/

namespace A105039.P2256668324586794328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A363224 (n + 1)

end

end A105039.P2256668324586794328

/-! ## A105039.P15405117346024290115

`A001792(n)-∑[A323111(n+1)]`
-/

namespace A105039.P15405117346024290115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323111 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001792 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A105039.P15405117346024290115

/-! ## A105039.P14865186379377268354

`∑[A045623(n)-A323111(n+1)]`
-/

namespace A105039.P14865186379377268354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045623 n - A323111 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A105039.P14865186379377268354

/-! ## A105039.P10821305061552657878

`A097941(n+1)-A323111(n+1)`
-/

namespace A105039.P10821305061552657878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097941 (n + 1) - A323111 (n + 1)

end

end A105039.P10821305061552657878

/-! ## A105039.P18267919116334455304

`A238342(∑[n+1]+1)`
-/

namespace A105039.P18267919116334455304
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238342 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A105039.P18267919116334455304

/-! ## A105039.P5434785027100938910

`A097941(n+1)-A214258(A064226(n))`
-/

namespace A105039.P5434785027100938910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097941 (n + 1) - A214258 (A064226 n).toNat

end

end A105039.P5434785027100938910

/-!
# A105040: Nonnegative k such that 7*k^2 + 7*k + 1 is a square.

The programs for A105040, the canonical program `A105040.P10641202004524992493` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A105040 has offset 1).

The definition of A105040 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A105040.P10641202004524992493

`ogf((15x+96x^2+15x^3)/(1-x-254x^2+254x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A105040

/-- `ogf((15x+96x^2+15x^3)/(1-x-254x^2+254x^3+x^4-x^5))` -/
def P10641202004524992493.Spec : Prop :=
  ∀ n, P10641202004524992493.a n = A105040 (n + 1)

theorem P10641202004524992493.correct : P10641202004524992493.Spec := by
  intro n
  simp only [A105040, Nat.add_sub_cancel]

end A105040

/-! ## A105040.P9783883494035466134

`A253460(n+1)-1`
-/

namespace A105040.P9783883494035466134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253460 (n + 1) - 1

end

end A105040.P9783883494035466134

namespace A105040

/-- `A253460(n+1)-1` -/
def P9783883494035466134.Spec : Prop :=
  ∀ n, P9783883494035466134.a n = A105040 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P9783883494035466134.correct : P9783883494035466134.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A105040, Nat.add_sub_cancel, A105040.P9783883494035466134.a, A105040.P10641202004524992493.a, A253460, A253460.P16781986845170335512.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 15, 96, 15] [1, -1, -254, 254, 1, -1] [1] [1, -1, -254, 254, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 15, -158, 15, 1] [1, -1, -254, 254, 1, -1] [1] [1, -1, -254, 254, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A105040

/-! ## A105040.P3957282453070679427

`A105051(2+n)`
-/

namespace A105040.P3957282453070679427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105051 (2 + n)

end

end A105040.P3957282453070679427

namespace A105040

/-- `A105051(2+n)` -/
def P3957282453070679427.Spec : Prop :=
  ∀ n, P3957282453070679427.a n = A105040 (n + 1)

end A105040

/-! ## A105040.P576923399613601818

`floor(A294973(2*n)/2)`
-/

namespace A105040.P576923399613601818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A294973 (2 * n) : ℚ) / 2⌋

end

end A105040.P576923399613601818

namespace A105040

/-- `floor(A294973(2*n)/2)` -/
def P576923399613601818.Spec : Prop :=
  ∀ n, P576923399613601818.a n = A105040 (n + 1)

end A105040

/-!
# A105041: Positive integers k such that k^7 + 1 is semiprime.

The programs for A105041, there is no canonical definition to state claims against.
-/

/-! ## A105041.P18083707360051194385

`p?[A250174(n+1)+1]-1`
-/

namespace A105041.P18083707360051194385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250174 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 1

end

end A105041.P18083707360051194385

/-! ## A105041.P3474993410912743376

`∩[A006093(n+1), A250174(n+1)]`
-/

namespace A105041.P3474993410912743376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250174 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A105041.P3474993410912743376

/-! ## A105041.P7417337935500555157

`A000010(p?[A250174(n+1)+1])`
-/

namespace A105041.P7417337935500555157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250174 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A105041.P7417337935500555157

/-! ## A105041.P4267139374315799797

`A003958(p?[A250174(n+1)+1])`
-/

namespace A105041.P4267139374315799797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250174 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003958 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A105041.P4267139374315799797

/-! ## A105041.P5973915777925019255

`A173557(p?[A250174(n+1)+1])`
-/

namespace A105041.P5973915777925019255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250174 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173557 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A105041.P5973915777925019255

/-! ## A105041.P4853650219755206069

`A300718(p?[A250174(n+1)+1])`
-/

namespace A105041.P4853650219755206069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250174 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300718 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A105041.P4853650219755206069

/-! ## A105041.P3741837286582043001

`A300721(p?[A250174(n+1)+1])`
-/

namespace A105041.P3741837286582043001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250174 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300721 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A105041.P3741837286582043001

/-! ## A105041.P4612275662933481960

`A240828(p?[A250174(n+1)+1])`
-/

namespace A105041.P4612275662933481960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250174 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240828 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A105041.P4612275662933481960

/-! ## A105041.P16557900377257140040

`record[A014963(A250174(n+1)+1)-1]`
-/

namespace A105041.P16557900377257140040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A250174 (n + 1) + 1).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A105041.P16557900377257140040

/-!
# A105042: Numbers n such that 10n - 1 is prime.

The programs for A105042, the canonical program `A105042.P10666840312701966561` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A105042 has offset 1).

The definition of A105042 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A105042.P10666840312701966561

`floor(p?[abs(1-5*n)]/10)+1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A105042

/-- `floor(p?[abs(1-5*n)]/10)+1` -/
def P10666840312701966561.Spec : Prop :=
  ∀ n, P10666840312701966561.a n = A105042 (n + 1)

theorem P10666840312701966561.correct : P10666840312701966561.Spec := by
  intro n
  simp only [A105042, Nat.add_sub_cancel]

end A105042

/-! ## A105042.P5130655947423318920

`A102700(1+n)+1`
-/

namespace A105042.P5130655947423318920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102700 (1 + n) + 1

end

end A105042.P5130655947423318920

namespace A105042

/-- `A102700(1+n)+1` -/
def P5130655947423318920.Spec : Prop :=
  ∀ n, P5130655947423318920.a n = A105042 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5130655947423318920.correct : P5130655947423318920.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105042] [A105042.P5130655947423318920.a, A105042.P10666840312701966561.f1, A105042.P10666840312701966561.a] [A102700, A102700.P373409811137575195.a]

end A105042

/-! ## A105042.P17858758541186332104

`A153355(1+n)/2`
-/

namespace A105042.P17858758541186332104
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153355 (1 + n) : ℚ) / 2

end

end A105042.P17858758541186332104

namespace A105042

/-- `A153355(1+n)/2` -/
def P17858758541186332104.Spec : Prop :=
  ∀ n, P17858758541186332104.a n = (A105042 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17858758541186332104.correct : P17858758541186332104.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105042] [A105042.P17858758541186332104.a, A105042.P10666840312701966561.f1, A105042.P10666840312701966561.a] [A153355, A153355.P8034231718134944401.a, A024897, A024897.P12840462309774775136.a, A111230, A111230.P12790612550037976015.a]

end A105042

/-! ## A105042.P6407804921147546127

`A108856(n+1)-13`
-/

namespace A105042.P6407804921147546127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108856 (n + 1) - 13

end

end A105042.P6407804921147546127

namespace A105042

/-- `A108856(n+1)-13` -/
def P6407804921147546127.Spec : Prop :=
  ∀ n, P6407804921147546127.a n = A105042 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6407804921147546127.correct : P6407804921147546127.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105042] [A105042.P6407804921147546127.a, A105042.P10666840312701966561.f1, A105042.P10666840312701966561.a] [A108856, A108856.P18347256842306304218.a]

end A105042

/-! ## A105042.P8807444000497626488

`ceil(A024897(n+1)/2)`
-/

namespace A105042.P8807444000497626488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A024897 (n + 1) : ℚ) / 2⌉

end

end A105042.P8807444000497626488

namespace A105042

/-- `ceil(A024897(n+1)/2)` -/
def P8807444000497626488.Spec : Prop :=
  ∀ n, P8807444000497626488.a n = A105042 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8807444000497626488.correct : P8807444000497626488.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105042] [A105042.P8807444000497626488.a, A105042.P10666840312701966561.f1, A105042.P10666840312701966561.a] [A024897, A024897.P12840462309774775136.a, A111230, A111230.P12790612550037976015.a]

end A105042

/-! ## A105042.P17547478738717393354

`ceil(A030433(1+n)/10)`
-/

namespace A105042.P17547478738717393354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A030433 (1 + n) : ℚ) / 10⌉

end

end A105042.P17547478738717393354

namespace A105042

/-- `ceil(A030433(1+n)/10)` -/
def P17547478738717393354.Spec : Prop :=
  ∀ n, P17547478738717393354.a n = A105042 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17547478738717393354.correct : P17547478738717393354.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105042] [A105042.P17547478738717393354.a, A105042.P10666840312701966561.f1, A105042.P10666840312701966561.a] [A030433, A030433.P5160408850318071491.a, A102700, A102700.P373409811137575195.a]

end A105042

/-! ## A105042.P13712770328375729403

`(A111230(n+1)+3)/2`
-/

namespace A105042.P13712770328375729403
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A111230 (n + 1) + 3 : ℚ) / 2

end

end A105042.P13712770328375729403

namespace A105042

/-- `(A111230(n+1)+3)/2` -/
def P13712770328375729403.Spec : Prop :=
  ∀ n, P13712770328375729403.a n = (A105042 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P13712770328375729403.correct : P13712770328375729403.Spec := by
  intro n
  simp only [A105042, Nat.add_sub_cancel, A105042.P13712770328375729403.a, A105042.P10666840312701966561.f1, A105042.P10666840312701966561.a, A111230, A111230.P12790612550037976015.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A105042

/-! ## A105042.P2895127408302521742

`A139367(n+1)+A024914(n+1)`
-/

namespace A105042.P2895127408302521742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139367 (n + 1) + A024914 (n + 1)

end

end A105042.P2895127408302521742

namespace A105042

/-- `A139367(n+1)+A024914(n+1)` -/
def P2895127408302521742.Spec : Prop :=
  ∀ n, P2895127408302521742.a n = A105042 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2895127408302521742.correct : P2895127408302521742.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105042] [A105042.P2895127408302521742.a, A105042.P10666840312701966561.f1, A105042.P10666840312701966561.a] [A024914, A024914.P2903943263207869472.a, A139367, A139367.P12848330086499471846.a, A102342, A102342.P12936931481854029338.f1, A102342.P12936931481854029338.a, A102700, A102700.P373409811137575195.a]

end A105042

/-! ## A105042.P8939211874541387495

`A102342(n+1)+A139367(n+1)+1`
-/

namespace A105042.P8939211874541387495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102342 (n + 1) + (A139367 (n + 1) + 1)

end

end A105042.P8939211874541387495

namespace A105042

/-- `A102342(n+1)+A139367(n+1)+1` -/
def P8939211874541387495.Spec : Prop :=
  ∀ n, P8939211874541387495.a n = A105042 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8939211874541387495.correct : P8939211874541387495.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105042] [A105042.P8939211874541387495.a, A105042.P10666840312701966561.f1, A105042.P10666840312701966561.a] [A102342, A102342.P12936931481854029338.f1, A102342.P12936931481854029338.a, A139367, A139367.P12848330086499471846.a, A102700, A102700.P373409811137575195.a]

end A105042

/-! ## A105042.P11339774845123812782

`A078606(A049510(n+1))`
-/

namespace A105042.P11339774845123812782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078606 (A049510 (n + 1)).toNat

end

end A105042.P11339774845123812782

namespace A105042

/-- `A078606(A049510(n+1))` -/
def P11339774845123812782.Spec : Prop :=
  ∀ n, P11339774845123812782.a n = A105042 (n + 1)

end A105042

/-! ## A105042.P9217094025299716272

`eq[2, A000005(abs(1-10*n))]`
-/

namespace A105042.P9217094025299716272
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 |1 - (10 * n : ℤ)|.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A105042.P9217094025299716272

namespace A105042

/-- `eq[2, A000005(abs(1-10*n))]` -/
def P9217094025299716272.Spec : Prop :=
  ∀ n, (P9217094025299716272.a n : ℤ) = A105042 (n + 1)

end A105042

/-! ## A105042.P6779215389870336961

`eq[2, A000005(10*n+9)]+1`
-/

namespace A105042.P6779215389870336961
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (10 * n + 9)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A105042.P6779215389870336961

namespace A105042

/-- `eq[2, A000005(10*n+9)]+1` -/
def P6779215389870336961.Spec : Prop :=
  ∀ n, (P6779215389870336961.a n : ℤ) = A105042 (n + 1)

end A105042

/-! ## A105042.P17390935462051792016

`A020725(A102700(n+1))`
-/

namespace A105042.P17390935462051792016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A102700 (n + 1)).toNat

end

end A105042.P17390935462051792016

namespace A105042

/-- `A020725(A102700(n+1))` -/
def P17390935462051792016.Spec : Prop :=
  ∀ n, P17390935462051792016.a n = A105042 (n + 1)

end A105042

/-! ## A105042.P12445458114798629467

`eq[1, A101264(A008706(n)-1)]`
-/

namespace A105042.P12445458114798629467
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101264 (A008706 n - 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A105042.P12445458114798629467

namespace A105042

/-- `eq[1, A101264(A008706(n)-1)]` -/
def P12445458114798629467.Spec : Prop :=
  ∀ n, (P12445458114798629467.a n : ℤ) = A105042 (n + 1)

end A105042

/-! ## A105042.P9393364254670082605

`eq[1, A001222(A017377(n+1))]+2`
-/

namespace A105042.P9393364254670082605
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A017377 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A105042.P9393364254670082605

namespace A105042

/-- `eq[1, A001222(A017377(n+1))]+2` -/
def P9393364254670082605.Spec : Prop :=
  ∀ n, (P9393364254670082605.a n : ℤ) = A105042 (n + 1)

end A105042

/-! ## A105042.P6697455004614782799

`eq[1, A001222(A008592(n)+9)]+1`
-/

namespace A105042.P6697455004614782799
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A008592 n + 9).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A105042.P6697455004614782799

namespace A105042

/-- `eq[1, A001222(A008592(n)+9)]+1` -/
def P6697455004614782799.Spec : Prop :=
  ∀ n, (P6697455004614782799.a n : ℤ) = A105042 (n + 1)

end A105042

/-! ## A105042.P8703895237214796500

`eq[A122072(n+1), A268488(n+1)]+1`
-/

namespace A105042.P8703895237214796500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122072 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268488 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A105042.P8703895237214796500

namespace A105042

/-- `eq[A122072(n+1), A268488(n+1)]+1` -/
def P8703895237214796500.Spec : Prop :=
  ∀ n, (P8703895237214796500.a n : ℤ) = A105042 (n + 1)

end A105042

/-! ## A105042.P3774410506026210443

`lt[A001222(12*n+9-A004277(n)), 2]+1`
-/

namespace A105042.P3774410506026210443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 ((12 * n : ℤ) + (9 - A004277 n)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A105042.P3774410506026210443

namespace A105042

/-- `lt[A001222(12*n+9-A004277(n)), 2]+1` -/
def P3774410506026210443.Spec : Prop :=
  ∀ n, (P3774410506026210443.a n : ℤ) = A105042 (n + 1)

end A105042

/-! ## A105042.P16940862940973219168

`A023455(A108856(n+1))`
-/

namespace A105042.P16940862940973219168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023455 (A108856 (n + 1)).toNat

end

end A105042.P16940862940973219168

namespace A105042

/-- `A023455(A108856(n+1))` -/
def P16940862940973219168.Spec : Prop :=
  ∀ n, P16940862940973219168.a n = A105042 (n + 1)

end A105042

/-! ## A105042.P16371577095352488621

`A023456(A108856(n+1)+1)`
-/

namespace A105042.P16371577095352488621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023456 (A108856 (n + 1) + 1).toNat

end

end A105042.P16371577095352488621

namespace A105042

/-- `A023456(A108856(n+1)+1)` -/
def P16371577095352488621.Spec : Prop :=
  ∀ n, P16371577095352488621.a n = A105042 (n + 1)

end A105042

/-!
# A105043: Numbers n such that 100*n - 1 is prime.

The programs for A105043, there is no canonical definition to state claims against.
-/

/-! ## A105043.P4316366339432263307

`A102703(1+n)+1`
-/

namespace A105043.P4316366339432263307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102703 (1 + n) + 1

end

end A105043.P4316366339432263307

/-! ## A105043.P18433106686340577400

`A020725(A102703(1+n))`
-/

namespace A105043.P18433106686340577400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A102703 (1 + n)).toNat

end

end A105043.P18433106686340577400

/-! ## A105043.P8648590795507540076

`eq[1, A001221(10*10*n+99)]+1`
-/

namespace A105043.P8648590795507540076
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (10 * (10 * n) + 99)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A105043.P8648590795507540076

/-! ## A105043.P2871653647988852853

`eq[1, A001222(10*10*n+99)]+1`
-/

namespace A105043.P2871653647988852853
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (10 * (10 * n) + 99)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A105043.P2871653647988852853

/-! ## A105043.P13763655401124596024

`eq[2, A000005(10*10*n+99)]+1`
-/

namespace A105043.P13763655401124596024
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (10 * (10 * n) + 99)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A105043.P13763655401124596024

/-! ## A105043.P3926018702904007562

`eq[2, A000005(A004280(5*10*n+1))]`
-/

namespace A105043.P3926018702904007562
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A004280 (5 * (10 * n) + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A105043.P3926018702904007562

/-!
# A105044: Numbers n such that 1000*n - 1 is prime.

The programs for A105044, there is no canonical definition to state claims against.
-/

/-! ## A105044.P971207490719219077

`A102704(1+n)+1`
-/

namespace A105044.P971207490719219077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102704 (1 + n) + 1

end

end A105044.P971207490719219077

/-! ## A105044.P13501402407060716657

`A020725(A102704(1+n))`
-/

namespace A105044.P13501402407060716657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A102704 (1 + n)).toNat

end

end A105044.P13501402407060716657

/-! ## A105044.P10219576146199684673

`A182659(A102704(n+1))`
-/

namespace A105044.P10219576146199684673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182659 (A102704 (n + 1)).toNat

end

end A105044.P10219576146199684673

/-! ## A105044.P12458914719420283442

`A230202(n+1)%A304516(A053501(n))+1`
-/

namespace A105044.P12458914719420283442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A230202 (n + 1)) (A304516 (A053501 n).toNat) + 1

end

end A105044.P12458914719420283442

/-!
# A105045: a(0)=0, a(1)=1, a(2)=2, a(3)=3, a(4)=12; for n > 4, a(n) = 8*a(n-2) - a(n-4) - 3.

The programs for A105045, the canonical program `A105045.P17727958157420858603` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A105045 has offset 0).

The definition of A105045 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8*a(n-2)-a(n-4)-3` (program `A105045.P17727958157420858603`, by `A105045.P17727958157420858603.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A105045.P4755142495433813275

`ogf((x+x^2-7x^3+x^4+x^5)/(1-x-8x^2+8x^3+x^4-x^5))`
-/

namespace A105045.P4755142495433813275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, -7, 1, 1] [1, -1, -8, 8, 1, -1] n

end

end A105045.P4755142495433813275

namespace A105045

/-- `ogf((x+x^2-7x^3+x^4+x^5)/(1-x-8x^2+8x^3+x^4-x^5))` -/
def P4755142495433813275.Spec : Prop :=
  ∀ n, P4755142495433813275.a n = A105045 n

/-- Found by the tactic `generating_function`. -/
theorem P4755142495433813275.correct : P4755142495433813275.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A105045, Nat.add_sub_cancel, A105045.P4755142495433813275.a, A105045.P17727958157420858603.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A105045

/-! ## A105045.P17727958157420858603

`8*a(n-2)-a(n-4)-3` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3, a(4)=12`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A105045

/-- `8*a(n-2)-a(n-4)-3` -/
def P17727958157420858603.Spec : Prop :=
  ∀ n, P17727958157420858603.a n = A105045 n

theorem P17727958157420858603.correct : P17727958157420858603.Spec := by
  intro n
  simp only [A105045]

end A105045

/-! ## A105045.P11267988441360006241

`A105076(A028310(n))+n/A028310(n)`
-/

namespace A105045.P11267988441360006241
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A105076 (A028310 n).toNat : ℚ) + (n : ℚ) / (A028310 n : ℚ)

end

end A105045.P11267988441360006241

namespace A105045

/-- `A105076(A028310(n))+n/A028310(n)` -/
def P11267988441360006241.Spec : Prop :=
  ∀ n, P11267988441360006241.a n = (A105045 n : ℚ)

end A105045

/-! ## A105045.P4945924800650849411

`A105076(A028310(n))+A000040(n+1)%2`
-/

namespace A105045.P4945924800650849411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105076 (A028310 n).toNat + Int.tmod (A000040 (n + 1)) 2

end

end A105045.P4945924800650849411

namespace A105045

/-- `A105076(A028310(n))+A000040(n+1)%2` -/
def P4945924800650849411.Spec : Prop :=
  ∀ n, P4945924800650849411.a n = A105045 n

end A105045

/-! ## A105045.P14941474723599815735

`A077248(n)%A103200(n+1)`
-/

namespace A105045.P14941474723599815735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A077248 n) (A103200 (n + 1))

end

end A105045.P14941474723599815735

namespace A105045

/-- `A077248(n)%A103200(n+1)` -/
def P14941474723599815735.Spec : Prop :=
  ∀ n, P14941474723599815735.a n = A105045 n

end A105045

/-! ## A105045.P3258340651184417288

`A077248(n)-(A103200(n+1)+A000007(n))`
-/

namespace A105045.P3258340651184417288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077248 n - (A103200 (n + 1) + A000007 n)

end

end A105045.P3258340651184417288

namespace A105045

/-- `A077248(n)-(A103200(n+1)+A000007(n))` -/
def P3258340651184417288.Spec : Prop :=
  ∀ n, P3258340651184417288.a n = A105045 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3258340651184417288.correct : P3258340651184417288.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105045] [A105045.P3258340651184417288.a, A105045.P17727958157420858603.a] [A000007, A000007.P6599383543502402472.a, A077248, A077248.P622280321494726667.a, A103200, A103200.P6274132736230566760.a]

end A105045

/-! ## A105045.P11645221755076524129

`(A077248(n)-A103200(n+1))*A057427(n)`
-/

namespace A105045.P11645221755076524129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A077248 n - A103200 (n + 1)) * A057427 n

end

end A105045.P11645221755076524129

namespace A105045

/-- `(A077248(n)-A103200(n+1))*A057427(n)` -/
def P11645221755076524129.Spec : Prop :=
  ∀ n, P11645221755076524129.a n = A105045 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11645221755076524129.correct : P11645221755076524129.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105045] [A105045.P11645221755076524129.a, A105045.P17727958157420858603.a] [A057427, A057427.P17645173493419391152.a, A077248, A077248.P622280321494726667.a, A103200, A103200.P6274132736230566760.a]

end A105045

/-! ## A105045.P4288928676630580194

`A077248(n)-(A103200(n+1)+A008683((n+1)²))`
-/

namespace A105045.P4288928676630580194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077248 n - (A103200 (n + 1) + A008683 ((n + 1) ^ 2))

end

end A105045.P4288928676630580194

namespace A105045

/-- `A077248(n)-(A103200(n+1)+A008683((n+1)²))` -/
def P4288928676630580194.Spec : Prop :=
  ∀ n, P4288928676630580194.a n = A105045 n

end A105045

/-! ## A105045.P5624862592232095501

`(A077248(n)-A103200(n+1))*A000931(C(3, n²))`
-/

namespace A105045.P5624862592232095501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A077248 n - A103200 (n + 1)) * A000931 (Nat.choose 3 (n ^ 2))

end

end A105045.P5624862592232095501

namespace A105045

/-- `(A077248(n)-A103200(n+1))*A000931(C(3, n²))` -/
def P5624862592232095501.Spec : Prop :=
  ∀ n, P5624862592232095501.a n = A105045 n

end A105045

/-! ## A105045.P5468929586813381286

`(A077248(n)-A103200(n+1))*A001221(A000961(n+1))`
-/

namespace A105045.P5468929586813381286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A077248 n - A103200 (n + 1)) * A001221 (A000961 (n + 1)).toNat

end

end A105045.P5468929586813381286

namespace A105045

/-- `(A077248(n)-A103200(n+1))*A001221(A000961(n+1))` -/
def P5468929586813381286.Spec : Prop :=
  ∀ n, P5468929586813381286.a n = A105045 n

end A105045

/-!
# A105046: a(n) = 1298*a(n-3) - a(n-6) - 648, for n>6, with a(0)=0, a(1)=1, a(2)=8, a(3)=145, a(4)=505, a(5)=9728, a(6)=187561.

The programs for A105046, there is no canonical definition to state claims against.
-/

/-! ## A105046.P6815235670822597196

`record[A104240(A004197(n))+A023532(n)]`
-/

namespace A105046.P6815235670822597196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104240 (A004197 n).toNat + A023532 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A105046.P6815235670822597196

/-!
# A105047: Form an addition table of the primes; a(n) is the number of even numbers that appear for the first time in column n.

The programs for A105047, there is no canonical definition to state claims against.
-/

/-! ## A105047.P4450146485567426811

`A255402(n)-a(val(n, n+1))` with `a(0)=1`
-/

namespace A105047.P4450146485567426811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A255402 n - a (SequenceMachineLib.valuation n (n + 1))

end

end A105047.P4450146485567426811

/-! ## A105047.P1689578381055151557

`A255402((n-1)*ceil(abs(sin(n)))+1)-1`
-/

namespace A105047.P1689578381055151557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255402 (((n : ℤ) - 1) * ⌈|Real.sin (n : ℝ)|⌉ + 1).toNat - 1

end

end A105047.P1689578381055151557

/-! ## A105047.P4498341125693477596

`A255402(A028310(n))-1`
-/

namespace A105047.P4498341125693477596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255402 (A028310 n).toNat - 1

end

end A105047.P4498341125693477596

/-! ## A105047.P6288204634993214108

`A255402(A008574(n)-3*n)-1`
-/

namespace A105047.P6288204634993214108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255402 (A008574 n - (3 * n : ℤ)).toNat - 1

end

end A105047.P6288204634993214108

/-! ## A105047.P13169827514051096742

`A028310(n)+A061784(A028310(n))-A061784(n+1)`
-/

namespace A105047.P13169827514051096742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n + (A061784 (A028310 n).toNat - A061784 (n + 1))

end

end A105047.P13169827514051096742

/-! ## A105047.P1466462533792761042

`A255402(ceil(log2(2^n-n+1)))-1`
-/

namespace A105047.P1466462533792761042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255402 ⌈Real.logb 2 ((2 ^ n : ℤ) - (n : ℤ) + 1 : ℝ)⌉.toNat - 1

end

end A105047.P1466462533792761042

/-!
# A105048: Numbers n such that prime(n+2) - ( prime(n+1)-prime(n) ) is a semiprime.

The programs for A105048, there is no canonical definition to state claims against.
-/

/-! ## A105048.P8960690992927125215

`eq[2, A001222(A093667(1+n))]+1`
-/

namespace A105048.P8960690992927125215
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A093667 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A105048.P8960690992927125215

/-! ## A105048.P16053038706868744537

`eq[2, A001222(A008578(n+1)+A001223(n+1))]`
-/

namespace A105048.P16053038706868744537
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A008578 (n + 1) + A001223 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A105048.P16053038706868744537

/-! ## A105048.P7802310250621179457

`eq[2, A001222(A054541(n+2)+A008578(n+1))]`
-/

namespace A105048.P7802310250621179457
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A054541 (n + 2) + A008578 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A105048.P7802310250621179457

/-! ## A105048.P3938603234864444937

`∑[A305936(A139457(2*n+3)+2*n)]`
-/

namespace A105048.P3938603234864444937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305936 (A139457 (2 * n + 3) + (2 * n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A105048.P3938603234864444937

/-!
# A105049: a(n) is the smallest prime p such that p+n! is prime and p differs from all a(i), i<n.

The programs for A105049, there is no canonical definition to state claims against.
-/

/-! ## A105049.P16461017318673010184

`p?[floor(n/A330098(2*n+3))]`
-/

namespace A105049.P16461017318673010184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / (A330098 (2 * n + 3) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A105049.P16461017318673010184

/-! ## A105049.P11607325661347102584

`p?[A130472(A305926(n))]`
-/

namespace A105049.P11607325661347102584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130472 (A305926 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A105049.P11607325661347102584

/-! ## A105049.P13526544759169479049

`p?[A194907(p?[A305933(n)])]`
-/

namespace A105049.P13526544759169479049
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305933 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194907 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A105049.P13526544759169479049

/-!
# A105051: Define a(1)=0, a(2)=0, a(3)=15, a(4)=111 then a(n) = 254*a(n-2) - a(n-4) + 126 also sequence such that 7*a(n)*(a(n) + 1) + 1 = a square.

The programs for A105051, the canonical program `A105051.P14184223357306771013` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A105051 has offset 1).

The definition of A105051 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `254*a(n-2)-a(n-4)+126` (program `A105051.P14184223357306771013`, by `A105051.P14184223357306771013.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A105051.P4480706611897036414

`ogf((15x^2+96x^3+15x^4)/(1-x-254x^2+254x^3+x^4-x^5))`
-/

namespace A105051.P4480706611897036414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 15, 96, 15] [1, -1, -254, 254, 1, -1] n

end

end A105051.P4480706611897036414

namespace A105051

/-- `ogf((15x^2+96x^3+15x^4)/(1-x-254x^2+254x^3+x^4-x^5))` -/
def P4480706611897036414.Spec : Prop :=
  ∀ n, P4480706611897036414.a n = A105051 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4480706611897036414.correct : P4480706611897036414.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A105051, Nat.add_sub_cancel, A105051.P4480706611897036414.a, A105051.P14184223357306771013.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A105051

/-! ## A105051.P14184223357306771013

`254*a(n-2)-a(n-4)+126` with `a(0)=0, a(1)=0, a(2)=15, a(3)=111`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A105051

/-- `254*a(n-2)-a(n-4)+126` -/
def P14184223357306771013.Spec : Prop :=
  ∀ n, P14184223357306771013.a n = A105051 (n + 1)

theorem P14184223357306771013.correct : P14184223357306771013.Spec := by
  intro n
  simp only [A105051, Nat.add_sub_cancel]

end A105051

/-! ## A105051.P2013652703628781693

`A105040(round(sqrt(n²+1)))`
-/

namespace A105051.P2013652703628781693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105040 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

end

end A105051.P2013652703628781693

namespace A105051

/-- `A105040(round(sqrt(n²+1)))` -/
def P2013652703628781693.Spec : Prop :=
  ∀ n, P2013652703628781693.a n = A105051 (n + 1)

end A105051

/-! ## A105051.P6126874521273181057

`A253460(round(sqrt(n²+1)))-1`
-/

namespace A105051.P6126874521273181057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253460 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat - 1

end

end A105051.P6126874521273181057

namespace A105051

/-- `A253460(round(sqrt(n²+1)))-1` -/
def P6126874521273181057.Spec : Prop :=
  ∀ n, P6126874521273181057.a n = A105051 (n + 1)

end A105051

/-! ## A105051.P4552115893760188181

`floor(A294973(abs(1-n)+n-1)/2)`
-/

namespace A105051.P4552115893760188181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A294973 (|1 - (n : ℤ)| + ((n : ℤ) - 1)).toNat : ℚ) / 2⌋

end

end A105051.P4552115893760188181

namespace A105051

/-- `floor(A294973(abs(1-n)+n-1)/2)` -/
def P4552115893760188181.Spec : Prop :=
  ∀ n, P4552115893760188181.a n = A105051 (n + 1)

end A105051

/-!
# A105053: Least number k such that (1+1/k)^k yields n digits of e (A001113).

The programs for A105053, there is no canonical definition to state claims against.
-/

/-! ## A105053.P15970430521589516470

`A398156(a(A079262(n))/n^(-1))` with `a(0)=1`
-/

namespace A105053.P15970430521589516470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A398156 (SequenceMachineLib.roundAway ((a (A079262 n).toNat : ℚ) / (n : ℚ) ^ (-1 : ℤ))).toNat

end

end A105053.P15970430521589516470

/-!
# A105055: a(n) = bitwise AND operation applied between every term of the n-th row of Pascal's triangle, with the stipulation that all bits left of the last significant bit in each element are turned "on" until all elements of a row contain the same number of bits (see example). Results represented in decimal notation.

The programs for A105055, there is no canonical definition to state claims against.
-/

/-! ## A105055.P4471723293015124638

`and(A001405(n), A321046(A102484(n+1)))`
-/

namespace A105055.P4471723293015124638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001405 n) (A321046 (A102484 (n + 1)).toNat)

end

end A105055.P4471723293015124638

/-! ## A105055.P2651848284952496618

`A358024(A057925(n))`
-/

namespace A105055.P2651848284952496618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358024 (A057925 n).toNat

end

end A105055.P2651848284952496618

/-! ## A105055.P15020194925380931154

`and(A121526(3*n)+3, A178381(n))`
-/

namespace A105055.P15020194925380931154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A121526 (3 * n) + 3) (A178381 n)

end

end A105055.P15020194925380931154

/-! ## A105055.P7741724072630823983

`and(A001405(n), A056725(A017984(n)))`
-/

namespace A105055.P7741724072630823983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001405 n) (A056725 (A017984 n).toNat)

end

end A105055.P7741724072630823983

/-! ## A105055.P2648002833970923981

`and(A001405(n), A343987(A005802(n)))`
-/

namespace A105055.P2648002833970923981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001405 n) (A343987 (A005802 n).toNat)

end

end A105055.P2648002833970923981

/-!
# A105056: Triangle read by rows, based on the morphism f: 1->2, 2->3, 3->4, 4->{4,4,7,5}, 5->6, 6->7, 7->8, 8->{8,8,3,1}. First row is 1. If current row is a,b,c,..., then the next row is a,b,c,...,f(a),f(b),f(c),...

The programs for A105056, there is no canonical definition to state claims against.
-/

/-! ## A105056.P1573721634822125248

`A000120(record[A031285(n)-4])`
-/

namespace A105056.P1573721634822125248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031285 n - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A105056.P1573721634822125248

/-! ## A105056.P15876950665227846085

`A106487(∑[A034486(n+1)!])`
-/

namespace A105056.P15876950665227846085
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A034486 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106487 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A105056.P15876950665227846085

/-! ## A105056.P18039568021310131962

`A007088(A141213(n+2)-4)%9`
-/

namespace A105056.P18039568021310131962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007088 (A141213 (n + 2) - 4).toNat) 9

end

end A105056.P18039568021310131962

/-! ## A105056.P11005261195992654065

`A002376(A033045(n+1))`
-/

namespace A105056.P11005261195992654065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002376 (A033045 (n + 1)).toNat

end

end A105056.P11005261195992654065

/-! ## A105056.P13893610602126488484

`A090281(A033046(n+1))`
-/

namespace A105056.P13893610602126488484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090281 (A033046 (n + 1)).toNat

end

end A105056.P13893610602126488484

/-!
# A105058: Expansion of g.f. (1+8*x-x^2)/((1+x)*(1-6*x+x^2)).

The programs for A105058, the canonical program `A105058.P11104215766026663532` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A105058 has offset 0).

The definition of A105058 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+8x-x^2)/(1-5x-5x^2+x^3))` (program `A105058.P11104215766026663532`, by `A105058.P11104215766026663532.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A105058.P11104215766026663532

`ogf((1+8x-x^2)/(1-5x-5x^2+x^3))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A105058

/-- `ogf((1+8x-x^2)/(1-5x-5x^2+x^3))` -/
def P11104215766026663532.Spec : Prop :=
  ∀ n, P11104215766026663532.a n = A105058 n

theorem P11104215766026663532.correct : P11104215766026663532.Spec := by
  intro n
  simp only [A105058]

end A105058

/-! ## A105058.P1292088914196115128

`2*A001109(n+1)-(-1)^n`
-/

namespace A105058.P1292088914196115128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001109 (n + 1) - (-1) ^ n

end

end A105058.P1292088914196115128

namespace A105058

/-- `2*A001109(n+1)-(-1)^n` -/
def P1292088914196115128.Spec : Prop :=
  ∀ n, P1292088914196115128.a n = A105058 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1292088914196115128.correct : P1292088914196115128.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A105058, Nat.add_sub_cancel, A105058.P1292088914196115128.a, A105058.P11104215766026663532.a, A001109, A001109.P14455961844001046772.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 8, -1] [1, -5, -5, 1] [1] [1, -5, -5, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A105058

/-! ## A105058.P15884920337184979487

`A000129(2*n+2)-(-1)^n`
-/

namespace A105058.P15884920337184979487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (2 * n + 2) - (-1) ^ n

end

end A105058.P15884920337184979487

namespace A105058

/-- `A000129(2*n+2)-(-1)^n` -/
def P15884920337184979487.Spec : Prop :=
  ∀ n, P15884920337184979487.a n = A105058 n

end A105058

/-! ## A105058.P4822425305848264032

`Δ[A108475(n)]`
-/

namespace A105058.P4822425305848264032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108475 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A105058.P4822425305848264032

namespace A105058

/-- `Δ[A108475(n)]` -/
def P4822425305848264032.Spec : Prop :=
  ∀ n, P4822425305848264032.a n = A105058 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4822425305848264032.correct : P4822425305848264032.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A105058, Nat.add_sub_cancel, A105058.P4822425305848264032.f1, A105058.P4822425305848264032.a, A105058.P11104215766026663532.a, A108475, A108475.P14109542448400193643.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 8, -1] [1, -5, -5, 1] [1] [1, -5, -5, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -3] [1, -5, -5, 1] [1] [1, -5, -5, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -3] [1, -5, -5, 1] [1] [1, -5, -5, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A105058

/-! ## A105058.P15190245399936687771

`Δ[A116404(2*n)]`
-/

namespace A105058.P15190245399936687771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116404 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A105058.P15190245399936687771

namespace A105058

/-- `Δ[A116404(2*n)]` -/
def P15190245399936687771.Spec : Prop :=
  ∀ n, P15190245399936687771.a n = A105058 n

end A105058

/-! ## A105058.P17699578849019196755

`Δ[A011900(n)+gcd(2, n)]`
-/

namespace A105058.P17699578849019196755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011900 n + (Nat.gcd 2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A105058.P17699578849019196755

namespace A105058

/-- `Δ[A011900(n)+gcd(2, n)]` -/
def P17699578849019196755.Spec : Prop :=
  ∀ n, P17699578849019196755.a n = A105058 n

end A105058

/-! ## A105058.P11031529317495821957

`Δ[A053141(n)-and(1, n)]`
-/

namespace A105058.P11031529317495821957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053141 n - (Nat.land 1 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A105058.P11031529317495821957

namespace A105058

/-- `Δ[A053141(n)-and(1, n)]` -/
def P11031529317495821957.Spec : Prop :=
  ∀ n, P11031529317495821957.a n = A105058 n

end A105058

/-! ## A105058.P1532718122564996299

`or(2, A001542(n+1))-1`
-/

namespace A105058.P1532718122564996299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (A001542 (n + 1)) - 1

end

end A105058.P1532718122564996299

namespace A105058

/-- `or(2, A001542(n+1))-1` -/
def P1532718122564996299.Spec : Prop :=
  ∀ n, P1532718122564996299.a n = A105058 n

end A105058

/-! ## A105058.P3126631846929613694

`Δ[A001541(n)]-a(n-1)` with `a(0)=1`
-/

namespace A105058.P3126631846929613694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001541 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  f1 (n + 1) - f1 n - a (n - 1)

end

end A105058.P3126631846929613694

namespace A105058

/-- `Δ[A001541(n)]-a(n-1)` -/
def P3126631846929613694.Spec : Prop :=
  ∀ n, P3126631846929613694.a n = A105058 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3126631846929613694.correct : P3126631846929613694.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105058] [A105058.P3126631846929613694.f1, A105058.P3126631846929613694.a, A105058.P11104215766026663532.a] [A001541, A001541.P3730671586373433410.a]

end A105058

/-! ## A105058.P9450153510924675569

`or(2, A114647(2*n+1))-1`
-/

namespace A105058.P9450153510924675569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (A114647 (2 * n + 1)) - 1

end

end A105058.P9450153510924675569

namespace A105058

/-- `or(2, A114647(2*n+1))-1` -/
def P9450153510924675569.Spec : Prop :=
  ∀ n, P9450153510924675569.a n = A105058 n

end A105058

/-! ## A105058.P9845085433388305158

`or(2, A052937(2*n+1))-2`
-/

namespace A105058.P9845085433388305158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (A052937 (2 * n + 1)) - 2

end

end A105058.P9845085433388305158

namespace A105058

/-- `or(2, A052937(2*n+1))-2` -/
def P9845085433388305158.Spec : Prop :=
  ∀ n, P9845085433388305158.a n = A105058 n

end A105058

/-! ## A105058.P15657497646037041087

`A077444(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A105058.P15657497646037041087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A077444 (n + 1) - a (n - 1)

end

end A105058.P15657497646037041087

namespace A105058

/-- `A077444(n+1)-a(n-1)` -/
def P15657497646037041087.Spec : Prop :=
  ∀ n, P15657497646037041087.a n = A105058 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15657497646037041087.correct : P15657497646037041087.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105058] [A105058.P15657497646037041087.a, A105058.P11104215766026663532.a] [A077444, A077444.P16963848625483484455.a]

end A105058

/-! ## A105058.P5755817815821999660

`∑[A075870(n+1)]-(-1)^n`
-/

namespace A105058.P5755817815821999660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075870 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (-1) ^ n

end

end A105058.P5755817815821999660

namespace A105058

/-- `∑[A075870(n+1)]-(-1)^n` -/
def P5755817815821999660.Spec : Prop :=
  ∀ n, P5755817815821999660.a n = A105058 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5755817815821999660.correct : P5755817815821999660.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105058] [A105058.P5755817815821999660.f1, A105058.P5755817815821999660.a, A105058.P11104215766026663532.a] [A075870, A075870.P348426227771511766.a]

end A105058

/-! ## A105058.P2383430107505486139

`∑[A163271(2*(n+1))]-(-1)^n`
-/

namespace A105058.P2383430107505486139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163271 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (-1) ^ n

end

end A105058.P2383430107505486139

namespace A105058

/-- `∑[A163271(2*(n+1))]-(-1)^n` -/
def P2383430107505486139.Spec : Prop :=
  ∀ n, P2383430107505486139.a n = A105058 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P2383430107505486139.correct : P2383430107505486139.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A105058] [A105058.P2383430107505486139.f1, A105058.P2383430107505486139.a, A105058.P11104215766026663532.a] [A163271, A163271.P2867311970684229473.a]

end A105058

/-! ## A105058.P11240323896164131392

`Δ[A090390(n)+A001109(n)]`
-/

namespace A105058.P11240323896164131392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090390 n + A001109 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A105058.P11240323896164131392

namespace A105058

/-- `Δ[A090390(n)+A001109(n)]` -/
def P11240323896164131392.Spec : Prop :=
  ∀ n, P11240323896164131392.a n = A105058 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11240323896164131392.correct : P11240323896164131392.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A105058, Nat.add_sub_cancel, A105058.P11240323896164131392.f1, A105058.P11240323896164131392.a, A105058.P11104215766026663532.a, A001109, A001109.P14455961844001046772.a, A090390, A090390.P4279728042905661139.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 8, -1] [1, -5, -5, 1] [1] [1, -5, -5, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A105058

/-! ## A105058.P561572500239348169

`Δ[A011900(n)-A000034(n)]`
-/

namespace A105058.P561572500239348169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011900 n - A000034 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A105058.P561572500239348169

namespace A105058

/-- `Δ[A011900(n)-A000034(n)]` -/
def P561572500239348169.Spec : Prop :=
  ∀ n, P561572500239348169.a n = A105058 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P561572500239348169.correct : P561572500239348169.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105058] [A105058.P561572500239348169.f1, A105058.P561572500239348169.a, A105058.P11104215766026663532.a] [A000034, A000034.P10773112074177680709.a, A011900, A011900.P4302392934725593623.a]

end A105058

/-! ## A105058.P14627500573800111136

`Δ[A053141(n)-A000034(n)]`
-/

namespace A105058.P14627500573800111136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053141 n - A000034 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A105058.P14627500573800111136

namespace A105058

/-- `Δ[A053141(n)-A000034(n)]` -/
def P14627500573800111136.Spec : Prop :=
  ∀ n, P14627500573800111136.a n = A105058 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14627500573800111136.correct : P14627500573800111136.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105058] [A105058.P14627500573800111136.f1, A105058.P14627500573800111136.a, A105058.P11104215766026663532.a] [A000034, A000034.P10773112074177680709.a, A053141, A053141.P8046980471257932056.a]

end A105058

/-! ## A105058.P16413854165900227953

`Δ[lcm(A001333(n), A077985(n))]`
-/

namespace A105058.P16413854165900227953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A001333 n) (A077985 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A105058.P16413854165900227953

namespace A105058

/-- `Δ[lcm(A001333(n), A077985(n))]` -/
def P16413854165900227953.Spec : Prop :=
  ∀ n, P16413854165900227953.a n = A105058 n

end A105058

/-! ## A105058.P15366692702329972456

`A090390(n+1)+A046729(n)`
-/

namespace A105058.P15366692702329972456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090390 (n + 1) + A046729 n

end

end A105058.P15366692702329972456

namespace A105058

/-- `A090390(n+1)+A046729(n)` -/
def P15366692702329972456.Spec : Prop :=
  ∀ n, P15366692702329972456.a n = A105058 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15366692702329972456.correct : P15366692702329972456.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A105058, Nat.add_sub_cancel, A105058.P15366692702329972456.a, A105058.P11104215766026663532.a, A046729, A046729.P14746519959816745462.a, A090390, A090390.P4279728042905661139.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 8, -1] [1, -5, -5, 1] [1] [1, -5, -5, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 4] [1, -5, -5, 1] [1] [1, -5, -5, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A105058

/-! ## A105058.P7658800001183541132

`A001542(n+1)-A033999(n)`
-/

namespace A105058.P7658800001183541132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001542 (n + 1) - A033999 n

end

end A105058.P7658800001183541132

namespace A105058

/-- `A001542(n+1)-A033999(n)` -/
def P7658800001183541132.Spec : Prop :=
  ∀ n, P7658800001183541132.a n = A105058 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7658800001183541132.correct : P7658800001183541132.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A105058, Nat.add_sub_cancel, A105058.P7658800001183541132.a, A105058.P11104215766026663532.a, A001542, A001542.P12377176778292333708.a, A033999, A033999.P17703899380244199787.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 8, -1] [1, -5, -5, 1] [1] [1, -5, -5, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A105058

/-!
# A105059: Numbers n such that 100000n - 1 is prime.

The programs for A105059, there is no canonical definition to state claims against.
-/

/-! ## A105059.P17714321032483040250

`A102386(1+n)+1`
-/

namespace A105059.P17714321032483040250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102386 (1 + n) + 1

end

end A105059.P17714321032483040250

/-! ## A105059.P6993001297947441135

`A020725(A102386(n+1))`
-/

namespace A105059.P6993001297947441135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A102386 (n + 1)).toNat

end

end A105059.P6993001297947441135

/-!
# A105060: Triangle read by rows in which the n-th row consists of the first n nonzero terms of A033312.

The programs for A105060, the canonical program `A105060.P2917782636451001318` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A105060 has offset 1).

The definition of A105060 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A105060.P2917782636451001318

`T(n-1,k-1)+(col(n)+1)*(col(n)+1)!` with `a(0)=1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A105060

/-- `T(n-1,k-1)+(col(n)+1)*(col(n)+1)!` -/
def P2917782636451001318.Spec : Prop :=
  ∀ n, (P2917782636451001318.a n : ℤ) = A105060 (n + 1)

theorem P2917782636451001318.correct : P2917782636451001318.Spec := by
  intro n
  simp only [A105060, Nat.add_sub_cancel]

end A105060

/-! ## A105060.P2337244108835691544

`T(n,k-1)+(col(n)+1)*(col(n)+1)!` with `a(0)=1`
-/

namespace A105060.P2337244108835691544
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triLeft a n + (SequenceMachineLib.triCol n + 1) * Nat.factorial (SequenceMachineLib.triCol n + 1)

end

end A105060.P2337244108835691544

namespace A105060

/-- `T(n,k-1)+(col(n)+1)*(col(n)+1)!` -/
def P2337244108835691544.Spec : Prop :=
  ∀ n, (P2337244108835691544.a n : ℤ) = A105060 (n + 1)

end A105060

/-! ## A105060.P3579354418358292159

`(2+col(n))!-1`
-/

namespace A105060.P3579354418358292159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (2 + SequenceMachineLib.triCol n) : ℤ) - 1

end

end A105060.P3579354418358292159

namespace A105060

/-- `(2+col(n))!-1` -/
def P3579354418358292159.Spec : Prop :=
  ∀ n, P3579354418358292159.a n = A105060 (n + 1)

end A105060

/-! ## A105060.P18015841035722857331

`filter[col(n)!-1, #%2]`
-/

namespace A105060.P18015841035722857331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (SequenceMachineLib.triCol n) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.tmod (f1 j) 2 = 1) n)

end

end A105060.P18015841035722857331

namespace A105060

/-- `filter[col(n)!-1, #%2]` -/
def P18015841035722857331.Spec : Prop :=
  ∀ n, P18015841035722857331.a n = A105060 (n + 1)

end A105060

/-! ## A105060.P11818529422779035695

`(col(n)+2)*(T(n-1,k-1)+1)-1` with `a(0)=1`
-/

namespace A105060.P11818529422779035695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triCol n + 2 : ℤ) * (SequenceMachineLib.triUpLeft a n + 1) - 1

end

end A105060.P11818529422779035695

namespace A105060

/-- `(col(n)+2)*(T(n-1,k-1)+1)-1` -/
def P11818529422779035695.Spec : Prop :=
  ∀ n, P11818529422779035695.a n = A105060 (n + 1)

end A105060

/-! ## A105060.P16681043718923110551

`(col(n)+2)*(T(n,k-1)+1)-1` with `a(0)=1`
-/

namespace A105060.P16681043718923110551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triCol n + 2 : ℤ) * (SequenceMachineLib.triLeft a n + 1) - 1

end

end A105060.P16681043718923110551

namespace A105060

/-- `(col(n)+2)*(T(n,k-1)+1)-1` -/
def P16681043718923110551.Spec : Prop :=
  ∀ n, P16681043718923110551.a n = A105060 (n + 1)

end A105060

/-! ## A105060.P17745332123429056803

`T(n-1,k-1)+(col(n)+1)*(T(n-1,k-1)+1)` with `a(0)=1`
-/

namespace A105060.P17745332123429056803
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triCol n + 1) * (SequenceMachineLib.triUpLeft a n + 1)

end

end A105060.P17745332123429056803

namespace A105060

/-- `T(n-1,k-1)+(col(n)+1)*(T(n-1,k-1)+1)` -/
def P17745332123429056803.Spec : Prop :=
  ∀ n, (P17745332123429056803.a n : ℤ) = A105060 (n + 1)

end A105060

/-! ## A105060.P12239739172102103876

`T(n,k-1)+(col(n)+1)*(T(n,k-1)+1)` with `a(0)=1`
-/

namespace A105060.P12239739172102103876
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triLeft a n + (SequenceMachineLib.triCol n + 1) * (SequenceMachineLib.triLeft a n + 1)

end

end A105060.P12239739172102103876

namespace A105060

/-- `T(n,k-1)+(col(n)+1)*(T(n,k-1)+1)` -/
def P12239739172102103876.Spec : Prop :=
  ∀ n, (P12239739172102103876.a n : ℤ) = A105060 (n + 1)

end A105060

/-! ## A105060.P563352702878144271

`(2-C(∑[char[∑[n]]], 2)+n)!-1`
-/

namespace A105060.P563352702878144271
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (2 - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ) + (n : ℤ)).toNat : ℤ) - 1

end

end A105060.P563352702878144271

namespace A105060

/-- `(2-C(∑[char[∑[n]]], 2)+n)!-1` -/
def P563352702878144271.Spec : Prop :=
  ∀ n, P563352702878144271.a n = A105060 (n + 1)

end A105060

/-! ## A105060.P7749975189105000730

`(A002262(n)+2)!-1`
-/

namespace A105060.P7749975189105000730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A002262 n + 2).toNat : ℤ) - 1

end

end A105060.P7749975189105000730

namespace A105060

/-- `(A002262(n)+2)!-1` -/
def P7749975189105000730.Spec : Prop :=
  ∀ n, P7749975189105000730.a n = A105060 (n + 1)

end A105060

/-! ## A105060.P8187399389244352736

`A131818(n+2)!-1`
-/

namespace A105060.P8187399389244352736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A131818 (n + 2)).toNat : ℤ) - 1

end

end A105060.P8187399389244352736

namespace A105060

/-- `A131818(n+2)!-1` -/
def P8187399389244352736.Spec : Prop :=
  ∀ n, P8187399389244352736.a n = A105060 (n + 1)

end A105060

/-! ## A105060.P2264806778320041357

`(sqrt(A143844(n))+2)!-1`
-/

namespace A105060.P2264806778320041357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (SequenceMachineLib.roundAway (Real.sqrt (A143844 n : ℝ) + 2)).toNat : ℤ) - 1

end

end A105060.P2264806778320041357

namespace A105060

/-- `(sqrt(A143844(n))+2)!-1` -/
def P2264806778320041357.Spec : Prop :=
  ∀ n, P2264806778320041357.a n = A105060 (n + 1)

end A105060

/-! ## A105060.P13098302515726913754

`(log2(A059268(n))+2)!-1`
-/

namespace A105060.P13098302515726913754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (SequenceMachineLib.roundAway (Real.logb 2 (A059268 n : ℝ) + 2)).toNat : ℤ) - 1

end

end A105060.P13098302515726913754

namespace A105060

/-- `(log2(A059268(n))+2)!-1` -/
def P13098302515726913754.Spec : Prop :=
  ∀ n, P13098302515726913754.a n = A105060 (n + 1)

end A105060

/-! ## A105060.P10551163631771216035

`(A002260(n+1)+1)!-1`
-/

namespace A105060.P10551163631771216035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A002260 (n + 1) + 1).toNat : ℤ) - 1

end

end A105060.P10551163631771216035

namespace A105060

/-- `(A002260(n+1)+1)!-1` -/
def P10551163631771216035.Spec : Prop :=
  ∀ n, P10551163631771216035.a n = A105060 (n + 1)

end A105060

/-! ## A105060.P18417834317780213993

`A030494(A158405(n+1))`
-/

namespace A105060.P18417834317780213993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030494 (A158405 (n + 1)).toNat

end

end A105060.P18417834317780213993

namespace A105060

/-- `A030494(A158405(n+1))` -/
def P18417834317780213993.Spec : Prop :=
  ∀ n, P18417834317780213993.a n = A105060 (n + 1)

end A105060

/-! ## A105060.P17435764541887106189

`A033312(A002260(n+1)+1)`
-/

namespace A105060.P17435764541887106189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033312 (A002260 (n + 1) + 1).toNat

end

end A105060.P17435764541887106189

namespace A105060

/-- `A033312(A002260(n+1)+1)` -/
def P17435764541887106189.Spec : Prop :=
  ∀ n, P17435764541887106189.a n = A105060 (n + 1)

end A105060

/-! ## A105060.P7187174007461960154

`A166350(A132119(n+2))-1`
-/

namespace A105060.P7187174007461960154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166350 (A132119 (n + 2)).toNat - 1

end

end A105060.P7187174007461960154

namespace A105060

/-- `A166350(A132119(n+2))-1` -/
def P7187174007461960154.Spec : Prop :=
  ∀ n, P7187174007461960154.a n = A105060 (n + 1)

end A105060

/-!
# A105061: Triangle read by rows, based on the morphism f: 1->2, 2->3, 3->4, 4->5, 5->{5,5,9,6}, 6->7, 7->8, 8->9, 9->10, 10->{10,10,4,1}. First row is 1. If current row is a,b,c,..., then the next row is a,b,c,...,f(a),f(b),f(c),...

The programs for A105061, there is no canonical definition to state claims against.
-/

/-! ## A105061.P10344676923042429631

`ceil(sqrt(A341100(n+1)))`
-/

namespace A105061.P10344676923042429631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A341100 (n + 1) : ℝ)⌉

end

end A105061.P10344676923042429631

/-! ## A105061.P14261254073123453718

`A067693(A341100(1+n))`
-/

namespace A105061.P14261254073123453718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067693 (A341100 (1 + n)).toNat

end

end A105061.P14261254073123453718

/-! ## A105061.P1830180616519103233

`A280053(A093655(2+n))`
-/

namespace A105061.P1830180616519103233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280053 (A093655 (2 + n)).toNat

end

end A105061.P1830180616519103233

/-! ## A105061.P8395224402509211839

`A067029(A108951(A124859(A278159(n+1))))`
-/

namespace A105061.P8395224402509211839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067029 (A108951 (A124859 (A278159 (n + 1)).toNat).toNat).toNat

end

end A105061.P8395224402509211839

/-! ## A105061.P13479717553658182654

`A069010(A352782(A352783(A352783(n+1))))`
-/

namespace A105061.P13479717553658182654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069010 (A352782 (A352783 (A352783 (n + 1)).toNat).toNat).toNat

end

end A105061.P13479717553658182654

/-! ## A105061.P12589233191008636531

`val(A104098(n+2), 2)`
-/

namespace A105061.P12589233191008636531
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A104098 (n + 2)).toNat 2

end

end A105061.P12589233191008636531

/-! ## A105061.P9977447652741524824

`A285715(A244154(A245611(A244154(n+1))))`
-/

namespace A105061.P9977447652741524824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285715 (A244154 (A245611 (A244154 (n + 1)).toNat).toNat).toNat

end

end A105061.P9977447652741524824

/-! ## A105061.P907202583260683643

`val(A075225(n+1), 4)`
-/

namespace A105061.P907202583260683643
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A075225 (n + 1)).toNat 4

end

end A105061.P907202583260683643

/-!
# A105062: Triangle read by rows, based on the morphism f: 1->2, 2->3, 3->4, 4->5, 5->6, 6->{6,6,10,7}, 7->8, 8->9, 9->10, 10->11, 11->12, 12->{12,12,5,1}. First row is 1. If current row is a,b,c,..., then the next row is a,b,c,...,f(a),f(b),f(c),...

The programs for A105062, the canonical program `A105062.P5922688254969693888` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A105062 has offset 1).

The definition of A105062 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 126 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A105062.P8435477750498389807

`A000120(2*(n+1))-A130716(A271987(3*n+2))`
-/

namespace A105062.P8435477750498389807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (2 * (n + 1)) - A130716 (A271987 (3 * n + 2)).toNat

end

end A105062.P8435477750498389807

namespace A105062

/-- `A000120(2*(n+1))-A130716(A271987(3*n+2))` -/
def P8435477750498389807.Spec : Prop :=
  ∀ n, P8435477750498389807.a n = A105062 (n + 1)

end A105062

/-! ## A105062.P5922688254969693888

`A240857(∑[n])+1`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A105062

/-- `A240857(∑[n])+1` -/
def P5922688254969693888.Spec : Prop :=
  ∀ n, P5922688254969693888.a n = A105062 (n + 1)

theorem P5922688254969693888.correct : P5922688254969693888.Spec := by
  intro n
  simp only [A105062, Nat.add_sub_cancel]

end A105062

/-! ## A105062.P16715620532311069499

`∑{e}[A019565(n*gcd(2, n)+1), #]`
-/

namespace A105062.P16715620532311069499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 (n * Nat.gcd 2 n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A105062.P16715620532311069499

namespace A105062

/-- `∑{e}[A019565(n*gcd(2, n)+1), #]` -/
def P16715620532311069499.Spec : Prop :=
  ∀ n, (P16715620532311069499.a n : ℤ) = A105062 (n + 1)

end A105062

/-! ## A105062.P1502763128910551491

`A002654(5^(n-∑[val(n+1, 2)]))`
-/

namespace A105062.P1502763128910551491
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002654 (SequenceMachineLib.roundAway ((5 : ℚ) ^ ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) : ℤ))).toNat

end

end A105062.P1502763128910551491

namespace A105062

/-- `A002654(5^(n-∑[val(n+1, 2)]))` -/
def P1502763128910551491.Spec : Prop :=
  ∀ n, P1502763128910551491.a n = A105062 (n + 1)

end A105062

/-! ## A105062.P16746798863257558247

`A035171(5^(n-∑[val(n+1, 2)]))`
-/

namespace A105062.P16746798863257558247
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035171 (SequenceMachineLib.roundAway ((5 : ℚ) ^ ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) : ℤ))).toNat

end

end A105062.P16746798863257558247

namespace A105062

/-- `A035171(5^(n-∑[val(n+1, 2)]))` -/
def P16746798863257558247.Spec : Prop :=
  ∀ n, P16746798863257558247.a n = A105062 (n + 1)

end A105062

/-! ## A105062.P544260383885179062

`A112329(5^(n-∑[val(n+1, 2)]))`
-/

namespace A105062.P544260383885179062
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112329 (SequenceMachineLib.roundAway ((5 : ℚ) ^ ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) : ℤ))).toNat

end

end A105062.P544260383885179062

namespace A105062

/-- `A112329(5^(n-∑[val(n+1, 2)]))` -/
def P544260383885179062.Spec : Prop :=
  ∀ n, P544260383885179062.a n = A105062 (n + 1)

end A105062

/-! ## A105062.P404138592220814423

`A001511(6^(n-∑[val(n+1, 2)]))`
-/

namespace A105062.P404138592220814423
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (SequenceMachineLib.roundAway ((6 : ℚ) ^ ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) : ℤ))).toNat

end

end A105062.P404138592220814423

namespace A105062

/-- `A001511(6^(n-∑[val(n+1, 2)]))` -/
def P404138592220814423.Spec : Prop :=
  ∀ n, P404138592220814423.a n = A105062 (n + 1)

end A105062

/-! ## A105062.P14331252362699568078

`A035210(6^(n-∑[val(n+1, 2)]))`
-/

namespace A105062.P14331252362699568078
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035210 (SequenceMachineLib.roundAway ((6 : ℚ) ^ ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) : ℤ))).toNat

end

end A105062.P14331252362699568078

namespace A105062

/-- `A035210(6^(n-∑[val(n+1, 2)]))` -/
def P14331252362699568078.Spec : Prop :=
  ∀ n, P14331252362699568078.a n = A105062 (n + 1)

end A105062

/-! ## A105062.P16693692425467468932

`A000005(7^(n-∑[val(n+1, 2)]))`
-/

namespace A105062.P16693692425467468932
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway ((7 : ℚ) ^ ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) : ℤ))).toNat

end

end A105062.P16693692425467468932

namespace A105062

/-- `A000005(7^(n-∑[val(n+1, 2)]))` -/
def P16693692425467468932.Spec : Prop :=
  ∀ n, P16693692425467468932.a n = A105062 (n + 1)

end A105062

/-! ## A105062.P13945035028644427280

`A091954(5^(n-∑[val(n+1, 2)]))+1`
-/

namespace A105062.P13945035028644427280
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091954 (SequenceMachineLib.roundAway ((5 : ℚ) ^ ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) : ℤ))).toNat + 1

end

end A105062.P13945035028644427280

namespace A105062

/-- `A091954(5^(n-∑[val(n+1, 2)]))+1` -/
def P13945035028644427280.Spec : Prop :=
  ∀ n, P13945035028644427280.a n = A105062 (n + 1)

end A105062

/-! ## A105062.P15391489695600096025

`A212625(2*2^(n-∑[val(n+1, 2)]))`
-/

namespace A105062.P15391489695600096025
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212625 (SequenceMachineLib.roundAway (2 * (2 : ℚ) ^ ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) : ℤ))).toNat

end

end A105062.P15391489695600096025

namespace A105062

/-- `A212625(2*2^(n-∑[val(n+1, 2)]))` -/
def P15391489695600096025.Spec : Prop :=
  ∀ n, P15391489695600096025.a n = A105062 (n + 1)

end A105062

/-! ## A105062.P6354783991535208216

`A001222(7^(n-∑[val(n+1, 2)]))+1`
-/

namespace A105062.P6354783991535208216
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.roundAway ((7 : ℚ) ^ ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) : ℤ))).toNat + 1

end

end A105062.P6354783991535208216

namespace A105062

/-- `A001222(7^(n-∑[val(n+1, 2)]))+1` -/
def P6354783991535208216.Spec : Prop :=
  ∀ n, P6354783991535208216.a n = A105062 (n + 1)

end A105062

/-! ## A105062.P6242942180258621996

`A158378(7^(n-∑[val(n+1, 2)]))+1`
-/

namespace A105062.P6242942180258621996
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158378 (SequenceMachineLib.roundAway ((7 : ℚ) ^ ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) : ℤ))).toNat + 1

end

end A105062.P6242942180258621996

namespace A105062

/-- `A158378(7^(n-∑[val(n+1, 2)]))+1` -/
def P6242942180258621996.Spec : Prop :=
  ∀ n, P6242942180258621996.a n = A105062 (n + 1)

end A105062

/-! ## A105062.P3578989292943429983

`A257992(7^(n-∑[val(n+1, 2)]))+1`
-/

namespace A105062.P3578989292943429983
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257992 (SequenceMachineLib.roundAway ((7 : ℚ) ^ ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) : ℤ))).toNat + 1

end

end A105062.P3578989292943429983

namespace A105062

/-- `A257992(7^(n-∑[val(n+1, 2)]))+1` -/
def P3578989292943429983.Spec : Prop :=
  ∀ n, P3578989292943429983.a n = A105062 (n + 1)

end A105062

/-! ## A105062.P1025041289777492816

`A054844(7^(n-∑[val(n+1, 2)]))/2`
-/

namespace A105062.P1025041289777492816
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054844 (SequenceMachineLib.roundAway ((7 : ℚ) ^ ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) : ℤ))).toNat : ℚ) / 2

end

end A105062.P1025041289777492816

namespace A105062

/-- `A054844(7^(n-∑[val(n+1, 2)]))/2` -/
def P1025041289777492816.Spec : Prop :=
  ∀ n, P1025041289777492816.a n = (A105062 (n + 1) : ℚ)

end A105062

/-! ## A105062.P2743033549117588070

`A085787(5^(n-∑[val(n+1, 2)]))%(-8)`
-/

namespace A105062.P2743033549117588070
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A085787 (SequenceMachineLib.roundAway ((5 : ℚ) ^ ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) : ℤ))).toNat) (-8)

end

end A105062.P2743033549117588070

namespace A105062

/-- `A085787(5^(n-∑[val(n+1, 2)]))%(-8)` -/
def P2743033549117588070.Spec : Prop :=
  ∀ n, P2743033549117588070.a n = A105062 (n + 1)

end A105062

/-! ## A105062.P17688872558160408811

`A035179(A151780(n+1))`
-/

namespace A105062.P17688872558160408811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035179 (A151780 (n + 1)).toNat

end

end A105062.P17688872558160408811

namespace A105062

/-- `A035179(A151780(n+1))` -/
def P17688872558160408811.Spec : Prop :=
  ∀ n, P17688872558160408811.a n = A105062 (n + 1)

end A105062

/-! ## A105062.P525728147903086913

`A023416(A196168(n+1))`
-/

namespace A105062.P525728147903086913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 (A196168 (n + 1)).toNat

end

end A105062.P525728147903086913

namespace A105062

/-- `A023416(A196168(n+1))` -/
def P525728147903086913.Spec : Prop :=
  ∀ n, P525728147903086913.a n = A105062 (n + 1)

end A105062

/-! ## A105062.P13538038248282070084

`A067029(A246037(n+1))`
-/

namespace A105062.P13538038248282070084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067029 (A246037 (n + 1)).toNat

end

end A105062.P13538038248282070084

namespace A105062

/-- `A067029(A246037(n+1))` -/
def P13538038248282070084.Spec : Prop :=
  ∀ n, P13538038248282070084.a n = A105062 (n + 1)

end A105062

/-! ## A105062.P10784804958144054373

`A358371(A001316(n+1))`
-/

namespace A105062.P10784804958144054373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358371 (A001316 (n + 1)).toNat

end

end A105062.P10784804958144054373

namespace A105062

/-- `A358371(A001316(n+1))` -/
def P10784804958144054373.Spec : Prop :=
  ∀ n, P10784804958144054373.a n = A105062 (n + 1)

end A105062

/-! ## A105062.P6357115966191713076

`val(C(2*(n+1), n+1)², 4)`
-/

namespace A105062.P6357115966191713076
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (Nat.choose (2 * (n + 1)) (n + 1) ^ 2) 4

end

end A105062.P6357115966191713076

namespace A105062

/-- `val(C(2*(n+1), n+1)², 4)` -/
def P6357115966191713076.Spec : Prop :=
  ∀ n, (P6357115966191713076.a n : ℤ) = A105062 (n + 1)

end A105062

/-!
# A105063: a(1)=0, a(2)=0, a(3)=8, a(4)=24, a(n) = 32 + 66*a(n-2) - a(n-4) for n > 4.

The programs for A105063, the canonical program `A105063.P14280511210567110649` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A105063 has offset 1).

The definition of A105063 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `32+66*a(n-2)-a(n-4)` (program `A105063.P14280511210567110649`, by `A105063.P14280511210567110649.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A105063.P4828855470436615247

`ogf((8x^2+16x^3+8x^4)/(1-x-66x^2+66x^3+x^4-x^5))`
-/

namespace A105063.P4828855470436615247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 8, 16, 8] [1, -1, -66, 66, 1, -1] n

end

end A105063.P4828855470436615247

namespace A105063

/-- `ogf((8x^2+16x^3+8x^4)/(1-x-66x^2+66x^3+x^4-x^5))` -/
def P4828855470436615247.Spec : Prop :=
  ∀ n, P4828855470436615247.a n = A105063 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4828855470436615247.correct : P4828855470436615247.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A105063, Nat.add_sub_cancel, A105063.P4828855470436615247.a, A105063.P14280511210567110649.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A105063

/-! ## A105063.P14280511210567110649

`32+66*a(n-2)-a(n-4)` with `a(0)=0, a(1)=0, a(2)=8, a(3)=24`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A105063

/-- `32+66*a(n-2)-a(n-4)` -/
def P14280511210567110649.Spec : Prop :=
  ∀ n, P14280511210567110649.a n = A105063 (n + 1)

theorem P14280511210567110649.correct : P14280511210567110649.Spec := by
  intro n
  simp only [A105063, Nat.add_sub_cancel]

end A105063

/-!
# A105064: Triangle, read by rows, T(n, k) = T(n, k-1) + (k+1)*n!, T(n, 0) = 1.

The programs for A105064, there is no canonical definition to state claims against.
-/

/-! ## A105064.P4070805881770992308

`or(1, A089851(A193091(n)))`
-/

namespace A105064.P4070805881770992308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A089851 (A193091 n).toNat)

end

end A105064.P4070805881770992308

/-! ## A105064.P7042851108387204900

`A079168(A157399(n+1)²)+1`
-/

namespace A105064.P7042851108387204900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079168 (A157399 (n + 1) ^ 2).toNat + 1

end

end A105064.P7042851108387204900

/-! ## A105064.P8510941608065647488

`A085392(C(A141214(n), A002262(n)))`
-/

namespace A105064.P8510941608065647488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085392 (Nat.choose (A141214 n).toNat (A002262 n).toNat)

end

end A105064.P8510941608065647488

/-! ## A105064.P2645562679342744040

`A006530(C(A141214(n), A180662(n)))`
-/

namespace A105064.P2645562679342744040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (Nat.choose (A141214 n).toNat (A180662 n).toNat)

end

end A105064.P2645562679342744040

/-!
# A105066: Positive integers n such that n^8 + 1 is semiprime.

The programs for A105066, the canonical program `A105066.P14854898115589847885` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A105066 has offset 1).

The definition of A105066 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1467 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A105066.P14854898115589847885

`eq[2, A194003(n)]`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A105066

/-- `eq[2, A194003(n)]` -/
def P14854898115589847885.Spec : Prop :=
  ∀ n, (P14854898115589847885.a n : ℤ) = A105066 (n + 1)

theorem P14854898115589847885.correct : P14854898115589847885.Spec := by
  intro n
  simp only [A105066, Nat.add_sub_cancel]

end A105066

/-! ## A105066.P1982209589737364885

`lt[(2-A194003(n+1))², 1]+1`
-/

namespace A105066.P1982209589737364885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A194003 (n + 1)) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A105066.P1982209589737364885

namespace A105066

/-- `lt[(2-A194003(n+1))², 1]+1` -/
def P1982209589737364885.Spec : Prop :=
  ∀ n, (P1982209589737364885.a n : ℤ) = A105066 (n + 1)

end A105066

/-! ## A105066.P15590382331617954871

`lt[(A040000(n)-A194003(n))², 1]`
-/

namespace A105066.P15590382331617954871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A040000 n - A194003 n) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A105066.P15590382331617954871

namespace A105066

/-- `lt[(A040000(n)-A194003(n))², 1]` -/
def P15590382331617954871.Spec : Prop :=
  ∀ n, (P15590382331617954871.a n : ℤ) = A105066 (n + 1)

end A105066

/-! ## A105066.P13063474323089436066

`eq[2, A193929(n²)]`
-/

namespace A105066.P13063474323089436066
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193929 (n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A105066.P13063474323089436066

namespace A105066

/-- `eq[2, A193929(n²)]` -/
def P13063474323089436066.Spec : Prop :=
  ∀ n, (P13063474323089436066.a n : ℤ) = A105066 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13063474323089436066.correct : P13063474323089436066.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105066] [A105066.P13063474323089436066.f1, A105066.P13063474323089436066.f2, A105066.P13063474323089436066.a, A105066.P14854898115589847885.f1, A105066.P14854898115589847885.f2, A105066.P14854898115589847885.a] [A193929, A193929.P1130408973914528788.a, A194003, A194003.P749613088496176937.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a]

end A105066

/-! ## A105066.P673892716333764661

`eq[4, A193562(n²)]`
-/

namespace A105066.P673892716333764661
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193562 (n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A105066.P673892716333764661

namespace A105066

/-- `eq[4, A193562(n²)]` -/
def P673892716333764661.Spec : Prop :=
  ∀ n, (P673892716333764661.a n : ℤ) = A105066 (n + 1)

end A105066

/-!
# A105067: a(n) = Sum_{j=0..11} n^j.

The programs for A105067, the canonical program `A105067.P18223751870972131588` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A105067 has offset 0).

The definition of A105067 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[11, n^#]` (program `A105067.P18223751870972131588`, by `A105067.P18223751870972131588.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A105067.P18223751870972131588

`∑{#}[11, n^#]`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A105067

/-- `∑{#}[11, n^#]` -/
def P18223751870972131588.Spec : Prop :=
  ∀ n, (P18223751870972131588.a n : ℤ) = A105067 n

theorem P18223751870972131588.correct : P18223751870972131588.Spec := by
  intro n
  simp only [A105067]

end A105067

/-! ## A105067.P16107214246439632931

`(n+1)*(n²-n+1)*(n²+1)*(n²+n+1)*(n^4-n²+1)`
-/

namespace A105067.P16107214246439632931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * ((n ^ 2 : ℤ) - (n : ℤ) + 1) * (n ^ 2 + 1 : ℤ) * (n ^ 2 + n + 1 : ℤ) * ((n ^ 4 : ℤ) - (n ^ 2 : ℤ) + 1)

end

end A105067.P16107214246439632931

namespace A105067

/-- `(n+1)*(n²-n+1)*(n²+1)*(n²+n+1)*(n^4-n²+1)` -/
def P16107214246439632931.Spec : Prop :=
  ∀ n, P16107214246439632931.a n = A105067 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P16107214246439632931.correct : P16107214246439632931.Spec := by
  sequence_tactic Tactics.offset_window_closers [A105067] [A105067.P16107214246439632931.a, A105067.P18223751870972131588.f1, A105067.P18223751870972131588.a] []

end A105067

/-! ## A105067.P15137194632889640664

`1+n*A060885(n)`
-/

namespace A105067.P15137194632889640664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + (n : ℤ) * A060885 n

end

end A105067.P15137194632889640664

namespace A105067

/-- `1+n*A060885(n)` -/
def P15137194632889640664.Spec : Prop :=
  ∀ n, P15137194632889640664.a n = A105067 n

end A105067

/-! ## A105067.P1868595361332516386

`1+(A228294(n)+1)*n`
-/

namespace A105067.P1868595361332516386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + (A228294 n + 1) * (n : ℤ)

end

end A105067.P1868595361332516386

namespace A105067

/-- `1+(A228294(n)+1)*n` -/
def P1868595361332516386.Spec : Prop :=
  ∀ n, P1868595361332516386.a n = A105067 n

end A105067

/-! ## A105067.P11902561474496820996

`n*(n*A103623(n)+1)+1`
-/

namespace A105067.P11902561474496820996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((n : ℤ) * A103623 n + 1) + 1

end

end A105067.P11902561474496820996

namespace A105067

/-- `n*(n*A103623(n)+1)+1` -/
def P11902561474496820996.Spec : Prop :=
  ∀ n, P11902561474496820996.a n = A105067 n

end A105067

/-! ## A105067.P13977910505837800685

`((A228293(n)+1)*n+1)*n+1`
-/

namespace A105067.P13977910505837800685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((A228293 n + 1) * (n : ℤ) + 1) * (n : ℤ) + 1

end

end A105067.P13977910505837800685

namespace A105067

/-- `((A228293(n)+1)*n+1)*n+1` -/
def P13977910505837800685.Spec : Prop :=
  ∀ n, P13977910505837800685.a n = A105067 n

end A105067

/-! ## A105067.P7196530070784934200

`A060885(n)+A008455(n)`
-/

namespace A105067.P7196530070784934200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060885 n + A008455 n

end

end A105067.P7196530070784934200

namespace A105067

/-- `A060885(n)+A008455(n)` -/
def P7196530070784934200.Spec : Prop :=
  ∀ n, P7196530070784934200.a n = A105067 n

end A105067

/-! ## A105067.P7116666561322436917

`A060887(n)-A008456(n)`
-/

namespace A105067.P7116666561322436917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060887 n - A008456 n

end

end A105067.P7116666561322436917

namespace A105067

/-- `A060887(n)-A008456(n)` -/
def P7116666561322436917.Spec : Prop :=
  ∀ n, P7116666561322436917.a n = A105067 n

end A105067

/-! ## A105067.P13044245365339054164

`A060887(n)-A001014(n)²`
-/

namespace A105067.P13044245365339054164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060887 n - A001014 n ^ 2

end

end A105067.P13044245365339054164

namespace A105067

/-- `A060887(n)-A001014(n)²` -/
def P13044245365339054164.Spec : Prop :=
  ∀ n, P13044245365339054164.a n = A105067 n

end A105067

/-! ## A105067.P17410925273277478675

`round(A060887(n)²/A104376(n))`
-/

namespace A105067.P17410925273277478675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A060887 n ^ 2 : ℚ) / (A104376 n : ℚ))

end

end A105067.P17410925273277478675

namespace A105067

/-- `round(A060887(n)²/A104376(n))` -/
def P17410925273277478675.Spec : Prop :=
  ∀ n, P17410925273277478675.a n = A105067 n

end A105067

/-! ## A105067.P9377860314717978440

`A060887(n)-A001014(n²)`
-/

namespace A105067.P9377860314717978440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060887 n - A001014 (n ^ 2)

end

end A105067.P9377860314717978440

namespace A105067

/-- `A060887(n)-A001014(n²)` -/
def P9377860314717978440.Spec : Prop :=
  ∀ n, P9377860314717978440.a n = A105067 n

end A105067

/-!
# A105069: Number of distinct prime divisors of 100^n - 3.

The programs for A105069, there is no canonical definition to state claims against.
-/

/-! ## A105069.P14470675271411023119

`A105068(2*(n+1))`
-/

namespace A105069.P14470675271411023119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105068 (2 * (n + 1))

end

end A105069.P14470675271411023119

/-!
# A105070: T(n,k) = 2^k*binomial(n,2k+1), where 0 <= k <= floor((n-1)/2), n >= 1.

The programs for A105070, the canonical program `A105070.P11783947484136715617` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A105070 has offset 1).

The definition of A105070 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A105070.P554512781294962784

`2^A055087(n)*A034867(n)`
-/

namespace A105070.P554512781294962784
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A055087 n : ℤ) * (A034867 n : ℚ)

end

end A105070.P554512781294962784

namespace A105070

/-- `2^A055087(n)*A034867(n)` -/
def P554512781294962784.Spec : Prop :=
  ∀ n, P554512781294962784.a n = (A105070 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P554512781294962784.correct : P554512781294962784.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105070] [A105070.P554512781294962784.a, A105070.P11783947484136715617.a] [A000079, A000079.P10855139691139572931.a, A034867, A034867.P1058533388538657563.f1, A034867.P1058533388538657563.a, A055087, A055087.P7292023998189211287.a, A074909, A074909.P6402560185863182536.a, A169695, A169695.P2980267079696158606.a, A010052, A010052.P917763524850441347.f1, A010052.P917763524850441347.a]

end A105070

/-! ## A105070.P11783947484136715617

`A000079(A055087(n))*A034867(n)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A105070

/-- `A000079(A055087(n))*A034867(n)` -/
def P11783947484136715617.Spec : Prop :=
  ∀ n, P11783947484136715617.a n = A105070 (n + 1)

theorem P11783947484136715617.correct : P11783947484136715617.Spec := by
  intro n
  simp only [A105070, Nat.add_sub_cancel]

end A105070

/-! ## A105070.P7300741366345153854

`A034867(n)*A059268(A091018(n))`
-/

namespace A105070.P7300741366345153854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034867 n * A059268 (A091018 n).toNat

end

end A105070.P7300741366345153854

namespace A105070

/-- `A034867(n)*A059268(A091018(n))` -/
def P7300741366345153854.Spec : Prop :=
  ∀ n, P7300741366345153854.a n = A105070 (n + 1)

end A105070

/-! ## A105070.P11719669489149698109

`A117919(n+1+A000037(n+1))`
-/

namespace A105070.P11719669489149698109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117919 ((n + 1 : ℤ) + A000037 (n + 1)).toNat

end

end A105070.P11719669489149698109

namespace A105070

/-- `A117919(n+1+A000037(n+1))` -/
def P11719669489149698109.Spec : Prop :=
  ∀ n, P11719669489149698109.a n = A105070 (n + 1)

end A105070

/-!
# A105071: Primes in the triangle defined by T(0,c)=1, T(1,c)=c, T(r,1)=1 and T(r,c) = T(r,c-1) + c*(r-1)!.

The programs for A105071, there is no canonical definition to state claims against.
-/

/-! ## A105071.P12158097869199557677

`record[p?[A105064(A104414(n))]]`
-/

namespace A105071.P12158097869199557677
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105064 (A104414 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A105071.P12158097869199557677

/-! ## A105071.P7459992876864674799

`filter[A144755(n+2), A380419(#)]`
-/

namespace A105071.P7459992876864674799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144755 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380419 (f1 j).toNat = 1) n)

end

end A105071.P7459992876864674799

/-! ## A105071.P14550731973618230367

`p?[record[A105064(A097032(n+1))]]`
-/

namespace A105071.P14550731973618230367
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105064 (A097032 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A105071.P14550731973618230367

/-!
# A105072: Number of permutations on [n] whose local maxima are in ascending order.

The programs for A105072, there is no canonical definition to state claims against.
-/

/-! ## A105072.P13223000699835665829

`A355167(n)/2^n`
-/

namespace A105072.P13223000699835665829
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A355167 n : ℚ) / (2 ^ n : ℚ)

end

end A105072.P13223000699835665829

/-! ## A105072.P2149951250175874898

`∑{#}[n, C(n, #)*A187251(#)]`
-/

namespace A105072.P2149951250175874898
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A187251 k

end

end A105072.P2149951250175874898

/-! ## A105072.P17585873850668935299

`(A337040(n+1)+A337040(n))/A000079(n)`
-/

namespace A105072.P17585873850668935299
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A337040 (n + 1) + A337040 n : ℚ) / (A000079 n : ℚ)

end

end A105072.P17585873850668935299

/-! ## A105072.P5434642380451080159

`(A337040(n+1)+A337040(n))/Δ[A242475(n)]`
-/

namespace A105072.P5434642380451080159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242475 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A337040 (n + 1) + A337040 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A105072.P5434642380451080159

/-! ## A105072.P11704002659783416587

`(A337040(n+1)+A337040(n))/record[A059268(n)]`
-/

namespace A105072.P11704002659783416587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A337040 (n + 1) + A337040 n : ℚ) / (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ)

end

end A105072.P11704002659783416587

/-!
# A105073: Define a(1)=0, a(2)=2 then a(n) = 3*a(n-1) - a(n-2), a(n+1) = 3*a(n)-a(n-1) and a(n+2) = 3*a(n+1) - a(n) + 2.

The programs for A105073, the canonical program `A105073.P4637949737583558919` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A105073 has offset 1).

The definition of A105073 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A105073.P14906334292881443978

`ogf(2x/(1-3x+x^2-x^3+3x^4-x^5))`
-/

namespace A105073.P14906334292881443978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2] [1, -3, 1, -1, 3, -1] n

end

end A105073.P14906334292881443978

namespace A105073

/-- `ogf(2x/(1-3x+x^2-x^3+3x^4-x^5))` -/
def P14906334292881443978.Spec : Prop :=
  ∀ n, P14906334292881443978.a n = A105073 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14906334292881443978.correct : P14906334292881443978.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A105073, Nat.add_sub_cancel, A105073.P14906334292881443978.a, A105073.P4637949737583558919.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A105073

/-! ## A105073.P4637949737583558919

`3*a(n-1)-a(n-2)+a(n-3)-3*a(n-4)+a(n-5)` with `a(0)=0, a(1)=2, a(2)=6, a(3)=16, a(4)=44`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A105073

/-- `3*a(n-1)-a(n-2)+a(n-3)-3*a(n-4)+a(n-5)` -/
def P4637949737583558919.Spec : Prop :=
  ∀ n, P4637949737583558919.a n = A105073 (n + 1)

theorem P4637949737583558919.correct : P4637949737583558919.Spec := by
  intro n
  simp only [A105073, Nat.add_sub_cancel]

end A105073

/-! ## A105073.P1054252340156195718

`floor(A027941(n+1)/2)`
-/

namespace A105073.P1054252340156195718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A027941 (n + 1) : ℚ) / 2⌋

end

end A105073.P1054252340156195718

namespace A105073

/-- `floor(A027941(n+1)/2)` -/
def P1054252340156195718.Spec : Prop :=
  ∀ n, P1054252340156195718.a n = A105073 (n + 1)

end A105073

/-! ## A105073.P16814225435828031217

`A061347(n+3)/6+A001519(n+2)/2-2/3`
-/

namespace A105073.P16814225435828031217
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061347 (n + 3) : ℚ) / 6 + (A001519 (n + 2) : ℚ) / 2 - (2 : ℚ) / 3

end

end A105073.P16814225435828031217

namespace A105073

/-- `A061347(n+3)/6+A001519(n+2)/2-2/3` -/
def P16814225435828031217.Spec : Prop :=
  ∀ n, P16814225435828031217.a n = (A105073 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P16814225435828031217.correct : P16814225435828031217.Spec := by
  sequence_tactic Tactics.window7_closers_references [A105073] [A105073.P16814225435828031217.a, A105073.P4637949737583558919.a] [A001519, A001519.P3024448327137573148.a, A061347, A061347.P16495184045730708209.a]

end A105073

/-! ## A105073.P14547813804529934869

`1/6*(A000045(2*(n+1)+4)-2*A000045(2*(n+1))-2*cos((n+3)*2*π/3)-4)`
-/

namespace A105073.P14547813804529934869
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((1 : ℚ) / 6 : ℝ) * ((A000045 (2 * (n + 1) + 4) - 2 * A000045 (2 * (n + 1)) : ℝ) - 2 * Real.cos ((n + 3 : ℝ) * (2 * Real.pi / 3)) - 4)

end

end A105073.P14547813804529934869

namespace A105073

/-- `1/6*(A000045(2*(n+1)+4)-2*A000045(2*(n+1))-2*cos((n+3)*2*π/3)-4)` -/
def P14547813804529934869.Spec : Prop :=
  ∀ n, P14547813804529934869.a n = (A105073 (n + 1) : ℝ)

end A105073

/-! ## A105073.P13541915554297617478

`∑[2*A182890(n)]`
-/

namespace A105073.P13541915554297617478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A182890 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A105073.P13541915554297617478

namespace A105073

/-- `∑[2*A182890(n)]` -/
def P13541915554297617478.Spec : Prop :=
  ∀ n, P13541915554297617478.a n = A105073 (n + 1)

end A105073

/-! ## A105073.P13654328912730193915

`A087953(n+1)-1`
-/

namespace A105073.P13654328912730193915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087953 (n + 1) - 1

end

end A105073.P13654328912730193915

namespace A105073

/-- `A087953(n+1)-1` -/
def P13654328912730193915.Spec : Prop :=
  ∀ n, P13654328912730193915.a n = A105073 (n + 1)

end A105073

/-! ## A105073.P13297120532647554309

`A173434(2*n+3)`
-/

namespace A105073.P13297120532647554309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173434 (2 * n + 3)

end

end A105073.P13297120532647554309

namespace A105073

/-- `A173434(2*n+3)` -/
def P13297120532647554309.Spec : Prop :=
  ∀ n, P13297120532647554309.a n = A105073 (n + 1)

end A105073

/-! ## A105073.P11639142874913536781

`A201864(2*n+3)`
-/

namespace A105073.P11639142874913536781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201864 (2 * n + 3)

end

end A105073.P11639142874913536781

namespace A105073

/-- `A201864(2*n+3)` -/
def P11639142874913536781.Spec : Prop :=
  ∀ n, P11639142874913536781.a n = A105073 (n + 1)

end A105073

/-! ## A105073.P12793777790952048100

`∑[A094686(2*n+1)]`
-/

namespace A105073.P12793777790952048100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094686 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A105073.P12793777790952048100

namespace A105073

/-- `∑[A094686(2*n+1)]` -/
def P12793777790952048100.Spec : Prop :=
  ∀ n, P12793777790952048100.a n = A105073 (n + 1)

end A105073

/-! ## A105073.P7201530220881578564

`∑[A293505(2*(n+1))]`
-/

namespace A105073.P7201530220881578564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293505 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A105073.P7201530220881578564

namespace A105073

/-- `∑[A293505(2*(n+1))]` -/
def P7201530220881578564.Spec : Prop :=
  ∀ n, P7201530220881578564.a n = A105073 (n + 1)

end A105073

/-! ## A105073.P10332028450511503873

`∑[A174618(4*n+3)]`
-/

namespace A105073.P10332028450511503873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174618 (4 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A105073.P10332028450511503873

namespace A105073

/-- `∑[A174618(4*n+3)]` -/
def P10332028450511503873.Spec : Prop :=
  ∀ n, P10332028450511503873.a n = A105073 (n + 1)

end A105073

/-! ## A105073.P16742635979006923705

`A173173(2*n+3)-1`
-/

namespace A105073.P16742635979006923705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173173 (2 * n + 3) - 1

end

end A105073.P16742635979006923705

namespace A105073

/-- `A173173(2*n+3)-1` -/
def P16742635979006923705.Spec : Prop :=
  ∀ n, P16742635979006923705.a n = A105073 (n + 1)

end A105073

/-! ## A105073.P9866930071044909178

`2*A004697(2*n+3)`
-/

namespace A105073.P9866930071044909178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A004697 (2 * n + 3)

end

end A105073.P9866930071044909178

namespace A105073

/-- `2*A004697(2*n+3)` -/
def P9866930071044909178.Spec : Prop :=
  ∀ n, P9866930071044909178.a n = A105073 (n + 1)

end A105073

/-! ## A105073.P2422191764933508403

`2*A293553(2*n+3)`
-/

namespace A105073.P2422191764933508403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A293553 (2 * n + 3)

end

end A105073.P2422191764933508403

namespace A105073

/-- `2*A293553(2*n+3)` -/
def P2422191764933508403.Spec : Prop :=
  ∀ n, P2422191764933508403.a n = A105073 (n + 1)

end A105073

/-! ## A105073.P4883637649833760824

`or(1, A108479(n+1))-1`
-/

namespace A105073.P4883637649833760824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A108479 (n + 1)) - 1

end

end A105073.P4883637649833760824

namespace A105073

/-- `or(1, A108479(n+1))-1` -/
def P4883637649833760824.Spec : Prop :=
  ∀ n, P4883637649833760824.a n = A105073 (n + 1)

end A105073

/-! ## A105073.P1453464296473092702

`or(1, A109961(n+1))-1`
-/

namespace A105073.P1453464296473092702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A109961 (n + 1)) - 1

end

end A105073.P1453464296473092702

namespace A105073

/-- `or(1, A109961(n+1))-1` -/
def P1453464296473092702.Spec : Prop :=
  ∀ n, P1453464296473092702.a n = A105073 (n + 1)

end A105073

/-! ## A105073.P10039818133067395479

`floor(∑[A052952(2*n)/2])`
-/

namespace A105073.P10039818133067395479
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052952 (2 * n) : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A105073.P10039818133067395479

namespace A105073

/-- `floor(∑[A052952(2*n)/2])` -/
def P10039818133067395479.Spec : Prop :=
  ∀ n, P10039818133067395479.a n = A105073 (n + 1)

end A105073

/-! ## A105073.P10329808635823187378

`floor(∑[A000045(2*(n+1))/2])`
-/

namespace A105073.P10329808635823187378
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 (2 * (n + 1)) : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A105073.P10329808635823187378

namespace A105073

/-- `floor(∑[A000045(2*(n+1))/2])` -/
def P10329808635823187378.Spec : Prop :=
  ∀ n, P10329808635823187378.a n = A105073 (n + 1)

end A105073

/-! ## A105073.P7699845352744145514

`A071618(n)+A001906(n)`
-/

namespace A105073.P7699845352744145514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071618 n + A001906 n

end

end A105073.P7699845352744145514

namespace A105073

/-- `A071618(n)+A001906(n)` -/
def P7699845352744145514.Spec : Prop :=
  ∀ n, P7699845352744145514.a n = A105073 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7699845352744145514.correct : P7699845352744145514.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105073] [A105073.P7699845352744145514.a, A105073.P4637949737583558919.a] [A001906, A001906.P15149022156944616941.a, A071618, A071618.P16188959925876988417.a]

end A105073

/-!
# A105074: Number of ways to fill in an n X n grid such that the digits of each row and each column form a square number.

The programs for A105074, there is no canonical definition to state claims against.
-/

/-! ## A105074.P8137423478375514887

`A316857(A282005(n))+A283196(n+3)`
-/

namespace A105074.P8137423478375514887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316857 (A282005 n).toNat + A283196 (n + 3)

end

end A105074.P8137423478375514887

/-! ## A105074.P14142158503193800895

`A180887(2*n+1)+A138001(A289616(n))`
-/

namespace A105074.P14142158503193800895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180887 (2 * n + 1) + A138001 (A289616 n).toNat

end

end A105074.P14142158503193800895

/-!
# A105075: a(1) = 1; a(n) = Sum_{k=1..n-1} phi(a(k)*a(n-k)), where phi(m) is the totient function.

The programs for A105075, there is no canonical definition to state claims against.
-/

/-! ## A105075.P9554299736916891870

`A338283(A384829(n))`
-/

namespace A105075.P9554299736916891870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338283 (A384829 n).toNat

end

end A105075.P9554299736916891870

/-! ## A105075.P14590607407967118779

`A000055(n+2)-A089859(A115981(n))`
-/

namespace A105075.P14590607407967118779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000055 (n + 2) - A089859 (A115981 n).toNat

end

end A105075.P14590607407967118779

/-! ## A105075.P16929953468609972280

`A343040(A356937(n))-A083894(3*n+2)`
-/

namespace A105075.P16929953468609972280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343040 (A356937 n).toNat - A083894 (3 * n + 2)

end

end A105075.P16929953468609972280

/-! ## A105075.P8489021977916529037

`A229546(A238430(n))+A056556(A002212(n)+1)`
-/

namespace A105075.P8489021977916529037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229546 (A238430 n).toNat + A056556 (A002212 n + 1).toNat

end

end A105075.P8489021977916529037

/-!
# A105076: Numbers k such that 60*k^2 + 60*k + 1 is a square.

The programs for A105076, the canonical program `A105076.P8360830396209348555` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A105076 has offset 1).

The definition of A105076 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A105076.P10072920065766623289

`ogf((x+x^2+x^3)/(1-x-8x^2+8x^3+x^4-x^5))`
-/

namespace A105076.P10072920065766623289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 1] [1, -1, -8, 8, 1, -1] n

end

end A105076.P10072920065766623289

namespace A105076

/-- `ogf((x+x^2+x^3)/(1-x-8x^2+8x^3+x^4-x^5))` -/
def P10072920065766623289.Spec : Prop :=
  ∀ n, P10072920065766623289.a n = A105076 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10072920065766623289.correct : P10072920065766623289.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A105076, Nat.add_sub_cancel, A105076.P10072920065766623289.a, A105076.P8360830396209348555.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A105076

/-! ## A105076.P8360830396209348555

`a(n-1)+8*a(n-2)-8*a(n-3)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=11, a(4)=19`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A105076

/-- `a(n-1)+8*a(n-2)-8*a(n-3)-a(n-4)+a(n-5)` -/
def P8360830396209348555.Spec : Prop :=
  ∀ n, P8360830396209348555.a n = A105076 (n + 1)

theorem P8360830396209348555.correct : P8360830396209348555.Spec := by
  intro n
  simp only [A105076, Nat.add_sub_cancel]

end A105076

/-! ## A105076.P7994781192421682391

`∑[8*a(n-2)-a(n-4)]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=9, a(4)=8`
-/

namespace A105076.P7994781192421682391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1, 9, 8] fun n f1 =>
  8 * f1 (n - 2) - f1 (n - 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A105076.P7994781192421682391

namespace A105076

/-- `∑[8*a(n-2)-a(n-4)]` -/
def P7994781192421682391.Spec : Prop :=
  ∀ n, P7994781192421682391.a n = A105076 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7994781192421682391.correct : P7994781192421682391.Spec := by
  sequence_tactic Tactics.keepers_merged [A105076] [A105076.P7994781192421682391.f1, A105076.P7994781192421682391.a, A105076.P8360830396209348555.a] []

end A105076

/-! ## A105076.P4890595955130534623

`A105045(1+n)-1`
-/

namespace A105076.P4890595955130534623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105045 (1 + n) - 1

end

end A105076.P4890595955130534623

namespace A105076

/-- `A105045(1+n)-1` -/
def P4890595955130534623.Spec : Prop :=
  ∀ n, P4890595955130534623.a n = A105076 (n + 1)

end A105076

/-! ## A105076.P13537736667750960515

`∑[abs(Δ[A105045(n)])]-1`
-/

namespace A105076.P13537736667750960515
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105045 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A105076.P13537736667750960515

namespace A105076

/-- `∑[abs(Δ[A105045(n)])]-1` -/
def P13537736667750960515.Spec : Prop :=
  ∀ n, P13537736667750960515.a n = A105076 (n + 1)

end A105076

/-! ## A105076.P4394122176755339513

`floor(atan(n+1))*A103200(A028310(n))`
-/

namespace A105076.P4394122176755339513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.arctan (n + 1 : ℝ)⌋ * A103200 (A028310 n).toNat

end

end A105076.P4394122176755339513

namespace A105076

/-- `floor(atan(n+1))*A103200(A028310(n))` -/
def P4394122176755339513.Spec : Prop :=
  ∀ n, P4394122176755339513.a n = A105076 (n + 1)

end A105076

/-! ## A105076.P9024873087091475155

`A103200(A028310(n))-A000007(n)`
-/

namespace A105076.P9024873087091475155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103200 (A028310 n).toNat - A000007 n

end

end A105076.P9024873087091475155

namespace A105076

/-- `A103200(A028310(n))-A000007(n)` -/
def P9024873087091475155.Spec : Prop :=
  ∀ n, P9024873087091475155.a n = A105076 (n + 1)

end A105076

/-! ## A105076.P1186054800455736649

`A057427(n)*A103200(A028310(n))`
-/

namespace A105076.P1186054800455736649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A103200 (A028310 n).toNat

end

end A105076.P1186054800455736649

namespace A105076

/-- `A057427(n)*A103200(A028310(n))` -/
def P1186054800455736649.Spec : Prop :=
  ∀ n, P1186054800455736649.a n = A105076 (n + 1)

end A105076

/-! ## A105076.P4326188332386910244

`A103200(A000007(n)+n)-A000007(n)`
-/

namespace A105076.P4326188332386910244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103200 (A000007 n + (n : ℤ)).toNat - A000007 n

end

end A105076.P4326188332386910244

namespace A105076

/-- `A103200(A000007(n)+n)-A000007(n)` -/
def P4326188332386910244.Spec : Prop :=
  ∀ n, P4326188332386910244.a n = A105076 (n + 1)

end A105076

/-! ## A105076.P4164155786308231228

`Δ[∑[A105045(n)]-n]`
-/

namespace A105076.P4164155786308231228
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105045 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A105076.P4164155786308231228

namespace A105076

/-- `Δ[∑[A105045(n)]-n]` -/
def P4164155786308231228.Spec : Prop :=
  ∀ n, P4164155786308231228.a n = A105076 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4164155786308231228.correct : P4164155786308231228.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105076] [A105076.P4164155786308231228.f2, A105076.P4164155786308231228.f1, A105076.P4164155786308231228.a, A105076.P8360830396209348555.a] [A105045, A105045.P17727958157420858603.a]

end A105076

/-! ## A105076.P14523638788132700974

`floor(A199336(n+1)/2)`
-/

namespace A105076.P14523638788132700974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A199336 (n + 1) : ℚ) / 2⌋

end

end A105076.P14523638788132700974

namespace A105076

/-- `floor(A199336(n+1)/2)` -/
def P14523638788132700974.Spec : Prop :=
  ∀ n, P14523638788132700974.a n = A105076 (n + 1)

end A105076

/-! ## A105076.P10460819437614941224

`A103200(n+1)-A177187(n+1)`
-/

namespace A105076.P10460819437614941224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103200 (n + 1) - A177187 (n + 1)

end

end A105076.P10460819437614941224

namespace A105076

/-- `A103200(n+1)-A177187(n+1)` -/
def P10460819437614941224.Spec : Prop :=
  ∀ n, P10460819437614941224.a n = A105076 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10460819437614941224.correct : P10460819437614941224.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105076] [A105076.P10460819437614941224.a, A105076.P8360830396209348555.a] [A103200, A103200.P6274132736230566760.a, A177187, A177187.P13677224668051193303.a]

end A105076

/-! ## A105076.P15027159023051197197

`A103200(A028310(n))%A103200(n+1)`
-/

namespace A105076.P15027159023051197197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A103200 (A028310 n).toNat) (A103200 (n + 1))

end

end A105076.P15027159023051197197

namespace A105076

/-- `A103200(A028310(n))%A103200(n+1)` -/
def P15027159023051197197.Spec : Prop :=
  ∀ n, P15027159023051197197.a n = A105076 (n + 1)

end A105076

/-! ## A105076.P2801678671119485679

`A077248(n+1)-(A103200(n+2)+1)`
-/

namespace A105076.P2801678671119485679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077248 (n + 1) - (A103200 (n + 2) + 1)

end

end A105076.P2801678671119485679

namespace A105076

/-- `A077248(n+1)-(A103200(n+2)+1)` -/
def P2801678671119485679.Spec : Prop :=
  ∀ n, P2801678671119485679.a n = A105076 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2801678671119485679.correct : P2801678671119485679.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105076] [A105076.P2801678671119485679.a, A105076.P8360830396209348555.a] [A077248, A077248.P622280321494726667.a, A103200, A103200.P6274132736230566760.a]

end A105076

/-! ## A105076.P5356116407932294472

`A103200(n+4)-A103201(n+2)`
-/

namespace A105076.P5356116407932294472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103200 (n + 4) - A103201 (n + 2)

end

end A105076.P5356116407932294472

namespace A105076

/-- `A103200(n+4)-A103201(n+2)` -/
def P5356116407932294472.Spec : Prop :=
  ∀ n, P5356116407932294472.a n = A105076 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5356116407932294472.correct : P5356116407932294472.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105076] [A105076.P5356116407932294472.a, A105076.P8360830396209348555.a] [A103200, A103200.P6274132736230566760.a, A103201, A103201.P11590566735179264469.a]

end A105076

/-! ## A105076.P9619063778826362067

`A103200(n+4)-A199338(n+3)`
-/

namespace A105076.P9619063778826362067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103200 (n + 4) - A199338 (n + 3)

end

end A105076.P9619063778826362067

namespace A105076

/-- `A103200(n+4)-A199338(n+3)` -/
def P9619063778826362067.Spec : Prop :=
  ∀ n, P9619063778826362067.a n = A105076 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P9619063778826362067.correct : P9619063778826362067.Spec := by
  sequence_tactic Tactics.window7_closers_references [A105076] [A105076.P9619063778826362067.a, A105076.P8360830396209348555.a] [A103200, A103200.P6274132736230566760.a, A199338, A199338.P7413296579846047542.a]

end A105076

/-! ## A105076.P13206470795712130159

`∑[gcd(A145607(n+1), A145608(n))]`
-/

namespace A105076.P13206470795712130159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A145607 (n + 1)) (A145608 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A105076.P13206470795712130159

namespace A105076

/-- `∑[gcd(A145607(n+1), A145608(n))]` -/
def P13206470795712130159.Spec : Prop :=
  ∀ n, (P13206470795712130159.a n : ℤ) = A105076 (n + 1)

end A105076

/-!
# A105077: Expansion of g.f. -(x^3+5x+5)/((x^2-x+1)*(x+1)^2).

The programs for A105077, the canonical program `A105077.P10000187030813426907` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A105077 has offset 0).

The definition of A105077 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((-5-5x-x^3)/(1+x+x^3+x^4))` (program `A105077.P10000187030813426907`, by `A105077.P10000187030813426907.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A105077.P10000187030813426907

`ogf((-5-5x-x^3)/(1+x+x^3+x^4))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A105077

/-- `ogf((-5-5x-x^3)/(1+x+x^3+x^4))` -/
def P10000187030813426907.Spec : Prop :=
  ∀ n, P10000187030813426907.a n = A105077 n

theorem P10000187030813426907.correct : P10000187030813426907.Spec := by
  intro n
  simp only [A105077]

end A105077

/-! ## A105077.P16929942114565575812

`(-1)^n-a(n-3)` with `a(0)=-5, a(1)=0, a(2)=0`
-/

namespace A105077.P16929942114565575812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-5, 0, 0] fun n a =>
  (-1) ^ n - a (n - 3)

end

end A105077.P16929942114565575812

namespace A105077

/-- `(-1)^n-a(n-3)` -/
def P16929942114565575812.Spec : Prop :=
  ∀ n, P16929942114565575812.a n = A105077 n

/-- Found by the tactic `generating_function`. -/
theorem P16929942114565575812.correct : P16929942114565575812.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A105077, Nat.add_sub_cancel, A105077.P16929942114565575812.a, A105077.P10000187030813426907.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A105077

/-! ## A105077.P4508849379297732197

`Δ[and(1, n)-a(n-3)]` with `a(0)=3, a(1)=-2, a(2)=-2`
-/

namespace A105077.P4508849379297732197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, -2, -2] fun n f1 =>
  (Nat.land 1 n : ℤ) - f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A105077.P4508849379297732197

namespace A105077

/-- `Δ[and(1, n)-a(n-3)]` -/
def P4508849379297732197.Spec : Prop :=
  ∀ n, P4508849379297732197.a n = A105077 n

end A105077

/-! ## A105077.P12839119493155888876

`(A008620(n)-gcd(3, n)!)*A033999(n)`
-/

namespace A105077.P12839119493155888876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A008620 n - (Nat.factorial (Nat.gcd 3 n) : ℤ)) * A033999 n

end

end A105077.P12839119493155888876

namespace A105077

/-- `(A008620(n)-gcd(3, n)!)*A033999(n)` -/
def P12839119493155888876.Spec : Prop :=
  ∀ n, P12839119493155888876.a n = A105077 n

end A105077

/-!
# A105078: Positive integers n such that n^10 + 1 is semiprime.

The programs for A105078, there is no canonical definition to state claims against.
-/

/-! ## A105078.P11814706231787685203

`∩[A005574(n+1), A250176(n+1)]`
-/

namespace A105078.P11814706231787685203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005574 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250176 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A105078.P11814706231787685203

/-! ## A105078.P10193952164638662221

`∩[A089593(n+1)+1, A250176(n+1)]`
-/

namespace A105078.P10193952164638662221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089593 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250176 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A105078.P10193952164638662221

/-! ## A105078.P9757691144989204420

`∩[2*A001912(n+1), A250176(n+1)]`
-/

namespace A105078.P9757691144989204420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001912 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250176 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A105078.P9757691144989204420

/-! ## A105078.P4789209998092864506

`∩[A250176(n+1), A214516(n)+a(n-1)]` with `a(0)=1`
-/

namespace A105078.P4789209998092864506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250176 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  A214516 n + f2 (n - 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A105078.P4789209998092864506

/-! ## A105078.P15220627065479884792

`filter[A250176(n+1), A295405(#)]`
-/

namespace A105078.P15220627065479884792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250176 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A295405 (f1 j).toNat = 1) n)

end

end A105078.P15220627065479884792

/-! ## A105078.P3002219880476624023

`∩[A005843(A001912(n+1)), A250176(n+1)]`
-/

namespace A105078.P3002219880476624023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A001912 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250176 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A105078.P3002219880476624023

/-! ## A105078.P16408951550242591114

`∩[A181436(n+1), A250176(n+1)]`
-/

namespace A105078.P16408951550242591114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181436 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250176 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A105078.P16408951550242591114

/-! ## A105078.P10253007553703816789

`record[A247339(A250176(n+1))]`
-/

namespace A105078.P10253007553703816789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247339 (A250176 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A105078.P10253007553703816789

/-!
# A105079: Number of distinct prime divisors of 1000^n - 3 where n = 1,2,3,....

The programs for A105079, there is no canonical definition to state claims against.
-/

/-! ## A105079.P10616225804075653142

`A105068(3*(1+n))`
-/

namespace A105079.P10616225804075653142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105068 (3 * (1 + n))

end

end A105079.P10616225804075653142

/-! ## A105079.P16682337693879224864

`A182597(A107996(n+1)-n)`
-/

namespace A105079.P16682337693879224864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182597 (A107996 (n + 1) - (n : ℤ)).toNat

end

end A105079.P16682337693879224864

/-! ## A105079.P8277368313243355700

`A275806(A056210(n+1)+A056156(n+1))`
-/

namespace A105079.P8277368313243355700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275806 (A056210 (n + 1) + A056156 (n + 1)).toNat

end

end A105079.P8277368313243355700

/-!
# A105080: Number of distinct prime divisors of 10000^n - 3.

The programs for A105080, there is no canonical definition to state claims against.
-/

/-! ## A105080.P16826041838813265429

`A105069(2*(n+1))`
-/

namespace A105080.P16826041838813265429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105069 (2 * (n + 1))

end

end A105080.P16826041838813265429

/-! ## A105080.P16968645342848785837

`A105068(4*(n+1))`
-/

namespace A105080.P16968645342848785837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105068 (4 * (n + 1))

end

end A105080.P16968645342848785837

/-!
# A105081: a(n) = 1 + A003188(n - 1), n >= 1.

The programs for A105081, the canonical program `A105081.P13201815104131715710` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A105081 has offset 1).

The definition of A105081 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `1+A003188(n)` (program `A105081.P13201815104131715710`, by `A105081.P13201815104131715710.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A105081.P13201815104131715710

`1+A003188(n)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A105081

/-- `1+A003188(n)` -/
def P13201815104131715710.Spec : Prop :=
  ∀ n, P13201815104131715710.a n = A105081 (n + 1)

theorem P13201815104131715710.correct : P13201815104131715710.Spec := by
  intro n
  simp only [A105081, Nat.add_sub_cancel]

end A105081

/-! ## A105081.P12496856129129015922

`1+xor(floor(n/2), n)`
-/

namespace A105081.P12496856129129015922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + Int.xor ⌊(n : ℚ) / 2⌋ (n : ℤ)

end

end A105081.P12496856129129015922

namespace A105081

/-- `1+xor(floor(n/2), n)` -/
def P12496856129129015922.Spec : Prop :=
  ∀ n, P12496856129129015922.a n = A105081 (n + 1)

end A105081

/-! ## A105081.P14918707281344102615

`abs(xor(n, ∑[1-gcd(2, n)]))`
-/

namespace A105081.P14918707281344102615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (Nat.gcd 2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n : ℤ) (∑ j ∈ Finset.range (n + 1), f1 j)|

end

end A105081.P14918707281344102615

namespace A105081

/-- `abs(xor(n, ∑[1-gcd(2, n)]))` -/
def P14918707281344102615.Spec : Prop :=
  ∀ n, P14918707281344102615.a n = A105081 (n + 1)

end A105081

/-! ## A105081.P12435863966173541274

`abs(xor(n, ∑[n-or(1, n)]))`
-/

namespace A105081.P12435863966173541274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.lor 1 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n : ℤ) (∑ j ∈ Finset.range (n + 1), f1 j)|

end

end A105081.P12435863966173541274

namespace A105081

/-- `abs(xor(n, ∑[n-or(1, n)]))` -/
def P12435863966173541274.Spec : Prop :=
  ∀ n, P12435863966173541274.a n = A105081 (n + 1)

end A105081

/-! ## A105081.P18190711361496932403

`-xor(-∑[char[2*n]], n)`
-/

namespace A105081.P18190711361496932403
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (-((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)) (n : ℤ)

end

end A105081.P18190711361496932403

namespace A105081

/-- `-xor(-∑[char[2*n]], n)` -/
def P18190711361496932403.Spec : Prop :=
  ∀ n, P18190711361496932403.a n = A105081 (n + 1)

end A105081

/-! ## A105081.P7283800989186974110

`abs(xor(xor(floor(n/2), n), -1))`
-/

namespace A105081.P7283800989186974110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (Int.xor ⌊(n : ℚ) / 2⌋ (n : ℤ)) (-1)|

end

end A105081.P7283800989186974110

namespace A105081

/-- `abs(xor(xor(floor(n/2), n), -1))` -/
def P7283800989186974110.Spec : Prop :=
  ∀ n, P7283800989186974110.a n = A105081 (n + 1)

end A105081

/-! ## A105081.P3165226359525618459

`xor(ceil((n-1)/2), n)+1`
-/

namespace A105081.P3165226359525618459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ⌈((n : ℤ) - 1 : ℚ) / 2⌉ (n : ℤ) + 1

end

end A105081.P3165226359525618459

namespace A105081

/-- `xor(ceil((n-1)/2), n)+1` -/
def P3165226359525618459.Spec : Prop :=
  ∀ n, P3165226359525618459.a n = A105081 (n + 1)

end A105081

/-! ## A105081.P6233840162414789492

`ceil((xor(2*n, n)+1)/2)`
-/

namespace A105081.P6233840162414789492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.xor (2 * n) n + 1 : ℚ) / 2⌉

end

end A105081.P6233840162414789492

namespace A105081

/-- `ceil((xor(2*n, n)+1)/2)` -/
def P6233840162414789492.Spec : Prop :=
  ∀ n, P6233840162414789492.a n = A105081 (n + 1)

end A105081

/-! ## A105081.P17673068202163708827

`round((xor(n, 2*n)+1)/2)`
-/

namespace A105081.P17673068202163708827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.xor n (2 * n) + 1 : ℚ) / 2)

end

end A105081.P17673068202163708827

namespace A105081

/-- `round((xor(n, 2*n)+1)/2)` -/
def P17673068202163708827.Spec : Prop :=
  ∀ n, P17673068202163708827.a n = A105081 (n + 1)

end A105081

/-! ## A105081.P4180508885934389659

`ceil(cosh(log(xor(n, 2*n+1))))`
-/

namespace A105081.P4180508885934389659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cosh (Real.log (Nat.xor n (2 * n + 1) : ℝ))⌉

end

end A105081.P4180508885934389659

namespace A105081

/-- `ceil(cosh(log(xor(n, 2*n+1))))` -/
def P4180508885934389659.Spec : Prop :=
  ∀ n, P4180508885934389659.a n = A105081 (n + 1)

end A105081

/-! ## A105081.P8951122081120828522

`∑[2/a(n-1)]-and(n, 2*n+1)` with `a(0)=1`
-/

namespace A105081.P8951122081120828522
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  2 / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (Nat.land n (2 * n + 1) : ℚ)

end

end A105081.P8951122081120828522

namespace A105081

/-- `∑[2/a(n-1)]-and(n, 2*n+1)` -/
def P8951122081120828522.Spec : Prop :=
  ∀ n, P8951122081120828522.a n = (A105081 (n + 1) : ℚ)

end A105081

/-! ## A105081.P4152687177614870370

`A286548(n)+1+n`
-/

namespace A105081.P4152687177614870370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286548 n + 1 + (n : ℤ)

end

end A105081.P4152687177614870370

namespace A105081

/-- `A286548(n)+1+n` -/
def P4152687177614870370.Spec : Prop :=
  ∀ n, P4152687177614870370.a n = A105081 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4152687177614870370.correct : P4152687177614870370.Spec := by
  intro n
  simp only [A105081, Nat.add_sub_cancel, A105081.P4152687177614870370.a, A105081.P13201815104131715710.a, A003188, A003188.P10544524695508875182.a, A286548, A286548.P11712479418656410754.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A105081

/-! ## A105081.P15024696517069735389

`floor(A048724(n)/2)+1`
-/

namespace A105081.P15024696517069735389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A048724 n : ℚ) / 2⌋ + 1

end

end A105081.P15024696517069735389

namespace A105081

/-- `floor(A048724(n)/2)+1` -/
def P15024696517069735389.Spec : Prop :=
  ∀ n, P15024696517069735389.a n = A105081 (n + 1)

end A105081

/-! ## A105081.P7000928470554680208

`A055975(n)+a(n-1)` with `a(0)=1`
-/

namespace A105081.P7000928470554680208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A055975 n + a (n - 1)

end

end A105081.P7000928470554680208

namespace A105081

/-- `A055975(n)+a(n-1)` -/
def P7000928470554680208.Spec : Prop :=
  ∀ n, P7000928470554680208.a n = A105081 (n + 1)

end A105081

/-! ## A105081.P972546369390891959

`A064706(A006068(n))+1`
-/

namespace A105081.P972546369390891959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064706 (A006068 n).toNat + 1

end

end A105081.P972546369390891959

namespace A105081

/-- `A064706(A006068(n))+1` -/
def P972546369390891959.Spec : Prop :=
  ∀ n, P972546369390891959.a n = A105081 (n + 1)

end A105081

/-! ## A105081.P2657993784986971532

`A063946(A233280(n))+1`
-/

namespace A105081.P2657993784986971532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063946 (A233280 n).toNat + 1

end

end A105081.P2657993784986971532

namespace A105081

/-- `A063946(A233280(n))+1` -/
def P2657993784986971532.Spec : Prop :=
  ∀ n, P2657993784986971532.a n = A105081 (n + 1)

end A105081

/-! ## A105081.P16487466123142043579

`A057300(A300838(n))+1`
-/

namespace A105081.P16487466123142043579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057300 (A300838 n).toNat + 1

end

end A105081.P16487466123142043579

namespace A105081

/-- `A057300(A300838(n))+1` -/
def P16487466123142043579.Spec : Prop :=
  ∀ n, P16487466123142043579.a n = A105081 (n + 1)

end A105081

/-! ## A105081.P4051207366178314214

`A302844(A163355(n))+1`
-/

namespace A105081.P4051207366178314214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302844 (A163355 n).toNat + 1

end

end A105081.P4051207366178314214

namespace A105081

/-- `A302844(A163355(n))+1` -/
def P4051207366178314214.Spec : Prop :=
  ∀ n, P4051207366178314214.a n = A105081 (n + 1)

end A105081

/-! ## A105081.P17848004114897979285

`A302846(A302843(n))+1`
-/

namespace A105081.P17848004114897979285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302846 (A302843 n).toNat + 1

end

end A105081.P17848004114897979285

namespace A105081

/-- `A302846(A302843(n))+1` -/
def P17848004114897979285.Spec : Prop :=
  ∀ n, P17848004114897979285.a n = A105081 (n + 1)

end A105081

/-! ## A105081.P7117392964357376163

`A229763(n)+A008619(n)`
-/

namespace A105081.P7117392964357376163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229763 n + A008619 n

end

end A105081.P7117392964357376163

namespace A105081

/-- `A229763(n)+A008619(n)` -/
def P7117392964357376163.Spec : Prop :=
  ∀ n, P7117392964357376163.a n = A105081 (n + 1)

end A105081

/-!
# A105082: Expansion of (5+4x)/(1-2x-x^2).

The programs for A105082, the canonical program `A105082.P15403943590468091920` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A105082 has offset 0).

The definition of A105082 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((5+4x)/(1-2x-x^2))` (program `A105082.P15403943590468091920`, by `A105082.P15403943590468091920.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A105082.P15403943590468091920

`ogf((5+4x)/(1-2x-x^2))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A105082

/-- `ogf((5+4x)/(1-2x-x^2))` -/
def P15403943590468091920.Spec : Prop :=
  ∀ n, P15403943590468091920.a n = A105082 n

theorem P15403943590468091920.correct : P15403943590468091920.Spec := by
  intro n
  simp only [A105082]

end A105082

/-! ## A105082.P2120761273137320325

`2*A001333(n)+3*A048654(n)`
-/

namespace A105082.P2120761273137320325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001333 n + 3 * A048654 n

end

end A105082.P2120761273137320325

namespace A105082

/-- `2*A001333(n)+3*A048654(n)` -/
def P2120761273137320325.Spec : Prop :=
  ∀ n, P2120761273137320325.a n = A105082 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2120761273137320325.correct : P2120761273137320325.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105082] [A105082.P2120761273137320325.a, A105082.P15403943590468091920.a] [A001333, A001333.P7655660048620087713.a, A048654, A048654.P7288807868170625605.a]

end A105082

/-! ## A105082.P17677080800279251481

`2*a(n-1)+a(n-2)` with `a(0)=5, a(1)=14`
-/

namespace A105082.P17677080800279251481
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5, 14] fun n a =>
  2 * a (n - 1) + a (n - 2)

end

end A105082.P17677080800279251481

namespace A105082

/-- `2*a(n-1)+a(n-2)` -/
def P17677080800279251481.Spec : Prop :=
  ∀ n, (P17677080800279251481.a n : ℤ) = A105082 n

/-- Found by the tactic `generating_function`. -/
theorem P17677080800279251481.correct : P17677080800279251481.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A105082, Nat.add_sub_cancel, A105082.P17677080800279251481.a, A105082.P15403943590468091920.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A105082

/-! ## A105082.P235793094017083464

`a(n-1)+a(n-1)+a(n-2)` with `a(0)=5, a(1)=14`
-/

namespace A105082.P235793094017083464
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5, 14] fun n a =>
  a (n - 1) + (a (n - 1) + a (n - 2))

end

end A105082.P235793094017083464

namespace A105082

/-- `a(n-1)+a(n-1)+a(n-2)` -/
def P235793094017083464.Spec : Prop :=
  ∀ n, (P235793094017083464.a n : ℤ) = A105082 n

/-- Found by the tactic `generating_function`. -/
theorem P235793094017083464.correct : P235793094017083464.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A105082, Nat.add_sub_cancel, A105082.P235793094017083464.a, A105082.P15403943590468091920.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A105082

/-! ## A105082.P6257849321073218419

`a(n-2)-a(n-1)/(1/2-1)` with `a(0)=5, a(1)=14`
-/

namespace A105082.P6257849321073218419
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [5, 14] fun n a =>
  a (n - 2) - a (n - 1) / ((1 : ℚ) / 2 - 1)

end

end A105082.P6257849321073218419

namespace A105082

/-- `a(n-2)-a(n-1)/(1/2-1)` -/
def P6257849321073218419.Spec : Prop :=
  ∀ n, P6257849321073218419.a n = (A105082 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6257849321073218419.correct : P6257849321073218419.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A105082, Nat.add_sub_cancel, A105082.P6257849321073218419.a, A105082.P15403943590468091920.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A105082

/-! ## A105082.P1349075710669689488

`A221173(2+n)`
-/

namespace A105082.P1349075710669689488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221173 (2 + n)

end

end A105082.P1349075710669689488

namespace A105082

/-- `A221173(2+n)` -/
def P1349075710669689488.Spec : Prop :=
  ∀ n, P1349075710669689488.a n = A105082 n

end A105082

/-! ## A105082.P5378066185424181314

`A048772(n)+4`
-/

namespace A105082.P5378066185424181314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048772 n + 4

end

end A105082.P5378066185424181314

namespace A105082

/-- `A048772(n)+4` -/
def P5378066185424181314.Spec : Prop :=
  ∀ n, P5378066185424181314.a n = A105082 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5378066185424181314.correct : P5378066185424181314.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105082] [A105082.P5378066185424181314.a, A105082.P15403943590468091920.a] [A048772, A048772.P11156229129801561525.a]

end A105082

/-! ## A105082.P8722262347159606245

`∑[A048696(n)]+4`
-/

namespace A105082.P8722262347159606245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048696 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 4

end

end A105082.P8722262347159606245

namespace A105082

/-- `∑[A048696(n)]+4` -/
def P8722262347159606245.Spec : Prop :=
  ∀ n, P8722262347159606245.a n = A105082 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8722262347159606245.correct : P8722262347159606245.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105082] [A105082.P8722262347159606245.f1, A105082.P8722262347159606245.a, A105082.P15403943590468091920.a] [A048696, A048696.P9460989097753470199.a]

end A105082

/-! ## A105082.P11473508879113920960

`record[A221173(abs(2-n))]`
-/

namespace A105082.P11473508879113920960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221173 |2 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A105082.P11473508879113920960

namespace A105082

/-- `record[A221173(abs(2-n))]` -/
def P11473508879113920960.Spec : Prop :=
  ∀ n, P11473508879113920960.a n = A105082 n

end A105082

/-! ## A105082.P9338998228726333680

`∑{#}[n+1, C(n+1, #)*A112032(#)]`
-/

namespace A105082.P9338998228726333680
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A112032 k

end

end A105082.P9338998228726333680

namespace A105082

/-- `∑{#}[n+1, C(n+1, #)*A112032(#)]` -/
def P9338998228726333680.Spec : Prop :=
  ∀ n, P9338998228726333680.a n = A105082 n

end A105082

/-! ## A105082.P15860780102216562582

`A048655(n)+A048654(n+1)`
-/

namespace A105082.P15860780102216562582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048655 n + A048654 (n + 1)

end

end A105082.P15860780102216562582

namespace A105082

/-- `A048655(n)+A048654(n+1)` -/
def P15860780102216562582.Spec : Prop :=
  ∀ n, P15860780102216562582.a n = A105082 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15860780102216562582.correct : P15860780102216562582.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105082] [A105082.P15860780102216562582.a, A105082.P15403943590468091920.a] [A048654, A048654.P7288807868170625605.a, A048655, A048655.P1606543997500894648.a]

end A105082

/-! ## A105082.P416652926451628992

`A052542(n+2)+A048654(n)`
-/

namespace A105082.P416652926451628992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052542 (n + 2) + A048654 n

end

end A105082.P416652926451628992

namespace A105082

/-- `A052542(n+2)+A048654(n)` -/
def P416652926451628992.Spec : Prop :=
  ∀ n, P416652926451628992.a n = A105082 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P416652926451628992.correct : P416652926451628992.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105082] [A105082.P416652926451628992.a, A105082.P15403943590468091920.a] [A048654, A048654.P7288807868170625605.a, A052542, A052542.P15719751164566101536.a]

end A105082

/-! ## A105082.P2411767857493451343

`A135532(n+2)+A000129(n)`
-/

namespace A105082.P2411767857493451343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135532 (n + 2) + A000129 n

end

end A105082.P2411767857493451343

namespace A105082

/-- `A135532(n+2)+A000129(n)` -/
def P2411767857493451343.Spec : Prop :=
  ∀ n, P2411767857493451343.a n = A105082 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2411767857493451343.correct : P2411767857493451343.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105082] [A105082.P2411767857493451343.a, A105082.P15403943590468091920.a] [A000129, A000129.P3563729298025900801.a, A135532, A135532.P12657360719891866015.a]

end A105082

/-! ## A105082.P5535629562141816409

`2*A277369(n)-A276849(n)`
-/

namespace A105082.P5535629562141816409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A277369 n - A276849 n

end

end A105082.P5535629562141816409

namespace A105082

/-- `2*A277369(n)-A276849(n)` -/
def P5535629562141816409.Spec : Prop :=
  ∀ n, P5535629562141816409.a n = A105082 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5535629562141816409.correct : P5535629562141816409.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105082] [A105082.P5535629562141816409.a, A105082.P15403943590468091920.a] [A276849, A276849.P10707332101065188361.a, A277369, A277369.P4730007283509321833.a]

end A105082

/-! ## A105082.P15957928817576626382

`A069306(n+2)+Δ[A001333(n)]`
-/

namespace A105082.P15957928817576626382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069306 (n + 2) + (f1 (n + 1) - f1 n)

end

end A105082.P15957928817576626382

namespace A105082

/-- `A069306(n+2)+Δ[A001333(n)]` -/
def P15957928817576626382.Spec : Prop :=
  ∀ n, P15957928817576626382.a n = A105082 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15957928817576626382.correct : P15957928817576626382.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105082] [A105082.P15957928817576626382.f1, A105082.P15957928817576626382.a, A105082.P15403943590468091920.a] [A001333, A001333.P7655660048620087713.a, A069306, A069306.P14559750050030937555.a]

end A105082

/-! ## A105082.P13533804822280809143

`A215928(n+3)+Δ[A001333(n)]`
-/

namespace A105082.P13533804822280809143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215928 (n + 3) + (f1 (n + 1) - f1 n)

end

end A105082.P13533804822280809143

namespace A105082

/-- `A215928(n+3)+Δ[A001333(n)]` -/
def P13533804822280809143.Spec : Prop :=
  ∀ n, P13533804822280809143.a n = A105082 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13533804822280809143.correct : P13533804822280809143.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105082] [A105082.P13533804822280809143.f1, A105082.P13533804822280809143.a, A105082.P15403943590468091920.a] [A001333, A001333.P7655660048620087713.a, A215928, A215928.P9292469542158918024.a]

end A105082

/-! ## A105082.P987717263426685678

`A078343(n+2)+A002203(n+1)`
-/

namespace A105082.P987717263426685678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078343 (n + 2) + A002203 (n + 1)

end

end A105082.P987717263426685678

namespace A105082

/-- `A078343(n+2)+A002203(n+1)` -/
def P987717263426685678.Spec : Prop :=
  ∀ n, P987717263426685678.a n = A105082 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P987717263426685678.correct : P987717263426685678.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105082] [A105082.P987717263426685678.a, A105082.P15403943590468091920.a] [A002203, A002203.P17775519618444720850.a, A078343, A078343.P1646667795740139049.a]

end A105082

/-! ## A105082.P5720650490477827249

`A111955(n+2)+A051927(n+1)`
-/

namespace A105082.P5720650490477827249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111955 (n + 2) + A051927 (n + 1)

end

end A105082.P5720650490477827249

namespace A105082

/-- `A111955(n+2)+A051927(n+1)` -/
def P5720650490477827249.Spec : Prop :=
  ∀ n, P5720650490477827249.a n = A105082 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5720650490477827249.correct : P5720650490477827249.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105082] [A105082.P5720650490477827249.a, A105082.P15403943590468091920.a] [A051927, A051927.P9074890548432425938.a, A111955, A111955.P17725153685513830976.a, A078343, A078343.P1646667795740139049.a]

end A105082

/-! ## A105082.P11137355173094929832

`A221172(n+2)+A001333(n+1)`
-/

namespace A105082.P11137355173094929832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221172 (n + 2) + A001333 (n + 1)

end

end A105082.P11137355173094929832

namespace A105082

/-- `A221172(n+2)+A001333(n+1)` -/
def P11137355173094929832.Spec : Prop :=
  ∀ n, P11137355173094929832.a n = A105082 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11137355173094929832.correct : P11137355173094929832.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105082] [A105082.P11137355173094929832.a, A105082.P15403943590468091920.a] [A001333, A001333.P7655660048620087713.a, A221172, A221172.P17748078903909291642.a]

end A105082

/-! ## A105082.P6226778272992806562

`A163271(n+1)+A069306(n+2)`
-/

namespace A105082.P6226778272992806562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163271 (n + 1) + A069306 (n + 2)

end

end A105082.P6226778272992806562

namespace A105082

/-- `A163271(n+1)+A069306(n+2)` -/
def P6226778272992806562.Spec : Prop :=
  ∀ n, P6226778272992806562.a n = A105082 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6226778272992806562.correct : P6226778272992806562.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A105082] [A105082.P6226778272992806562.a, A105082.P15403943590468091920.a] [A069306, A069306.P14559750050030937555.a, A163271, A163271.P2867311970684229473.a]

end A105082

/-!
# A105083: Trajectory of 1 under the morphism 1 -> 12, 2 -> 3, 3 -> 1.

The programs for A105083, the canonical program `A105083.P6544863876120215470` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A105083 has offset 0).

The definition of A105083 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A202340, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A105083.P6544863876120215470

`A005374(n+1)-A005374(n)-2*(A202340(n+1)-2)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A105083

/-- `A005374(n+1)-A005374(n)-2*(A202340(n+1)-2)` -/
def P6544863876120215470.Spec : Prop :=
  ∀ n, P6544863876120215470.a n = A105083 n

theorem P6544863876120215470.correct : P6544863876120215470.Spec := by
  intro n
  simp only [A105083]

end A105083

/-! ## A105083.P14168798053161342696

`A002828(Δ[A020942(n+1)])`
-/

namespace A105083.P14168798053161342696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002828 (f1 (n + 1) - f1 n).toNat

end

end A105083.P14168798053161342696

namespace A105083

/-- `A002828(Δ[A020942(n+1)])` -/
def P14168798053161342696.Spec : Prop :=
  ∀ n, P14168798053161342696.a n = A105083 n

end A105083

/-! ## A105083.P11460021912024238260

`A323071(Δ[A020942(n+1)])`
-/

namespace A105083.P11460021912024238260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323071 (f1 (n + 1) - f1 n).toNat

end

end A105083.P11460021912024238260

namespace A105083

/-- `A323071(Δ[A020942(n+1)])` -/
def P11460021912024238260.Spec : Prop :=
  ∀ n, P11460021912024238260.a n = A105083 n

end A105083

/-! ## A105083.P11141474057410962380

`A006336((2-A202340(n+1))*a(n-1)+1)` with `a(0)=1`
-/

namespace A105083.P11141474057410962380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A006336 ((2 - A202340 (n + 1)) * a (n - 1) + 1).toNat

end

end A105083.P11141474057410962380

namespace A105083

/-- `A006336((2-A202340(n+1))*a(n-1)+1)` -/
def P11141474057410962380.Spec : Prop :=
  ∀ n, P11141474057410962380.a n = A105083 n

end A105083

/-! ## A105083.P93998450999953736

`A001511(a(n-1)+a(n-1)-A202340(n+1)+1)` with `a(0)=1`
-/

namespace A105083.P93998450999953736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001511 (a (n - 1) + (a (n - 1) - A202340 (n + 1)) + 1).toNat

end

end A105083.P93998450999953736

namespace A105083

/-- `A001511(a(n-1)+a(n-1)-A202340(n+1)+1)` -/
def P93998450999953736.Spec : Prop :=
  ∀ n, P93998450999953736.a n = A105083 n

end A105083

/-! ## A105083.P2927629666068909254

`n+2-A202342(A005374(A005374(n+1)))`
-/

namespace A105083.P2927629666068909254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - A202342 (A005374 (A005374 (n + 1)).toNat).toNat

end

end A105083.P2927629666068909254

namespace A105083

/-- `n+2-A202342(A005374(A005374(n+1)))` -/
def P2927629666068909254.Spec : Prop :=
  ∀ n, P2927629666068909254.a n = A105083 n

end A105083

/-! ## A105083.P3598186609680728081

`A007318(A202340(n+1)+A006530(A315834(a(n-1))))` with `a(0)=1`
-/

namespace A105083.P3598186609680728081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A007318 (A202340 (n + 1) + A006530 (A315834 (a (n - 1)).toNat).toNat).toNat

end

end A105083.P3598186609680728081

namespace A105083

/-- `A007318(A202340(n+1)+A006530(A315834(a(n-1))))` -/
def P3598186609680728081.Spec : Prop :=
  ∀ n, P3598186609680728081.a n = A105083 n

end A105083

/-! ## A105083.P3055933289250542176

`a(Δ[A202342(n+1)])` with `a(0)=1, a(1)=2, a(2)=3, a(3)=1`
-/

namespace A105083.P3055933289250542176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202342 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 3, 1] fun n a =>
  a (f1 (n + 1) - f1 n).toNat

end

end A105083.P3055933289250542176

namespace A105083

/-- `a(Δ[A202342(n+1)])` -/
def P3055933289250542176.Spec : Prop :=
  ∀ n, (P3055933289250542176.a n : ℤ) = A105083 n

end A105083

/-! ## A105083.P15111752590617326209

`(2+Δ[A136496(n+1)])%3+1`
-/

namespace A105083.P15111752590617326209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136496 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (2 + (f1 (n + 1) - f1 n)) 3 + 1

end

end A105083.P15111752590617326209

namespace A105083

/-- `(2+Δ[A136496(n+1)])%3+1` -/
def P15111752590617326209.Spec : Prop :=
  ∀ n, P15111752590617326209.a n = A105083 n

end A105083

/-! ## A105083.P827884789131805970

`A001222(10-Δ[A202342(n+1)])`
-/

namespace A105083.P827884789131805970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202342 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (10 - (f1 (n + 1) - f1 n)).toNat

end

end A105083.P827884789131805970

namespace A105083

/-- `A001222(10-Δ[A202342(n+1)])` -/
def P827884789131805970.Spec : Prop :=
  ∀ n, P827884789131805970.a n = A105083 n

end A105083

/-! ## A105083.P16721753496265663521

`(A048715(n)+1)%4`
-/

namespace A105083.P16721753496265663521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A048715 n + 1) 4

end

end A105083.P16721753496265663521

namespace A105083

/-- `(A048715(n)+1)%4` -/
def P16721753496265663521.Spec : Prop :=
  ∀ n, P16721753496265663521.a n = A105083 n

end A105083

/-! ## A105083.P7548802649163148982

`(A350215(n)+1)%4`
-/

namespace A105083.P7548802649163148982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A350215 n + 1) 4

end

end A105083.P7548802649163148982

namespace A105083

/-- `(A350215(n)+1)%4` -/
def P7548802649163148982.Spec : Prop :=
  ∀ n, P7548802649163148982.a n = A105083 n

end A105083

/-! ## A105083.P16753114364788066217

`A288724(Δ[A288696(Δ[n²])])`
-/

namespace A105083.P16753114364788066217
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288696 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288724 (f1 (n + 1) - f1 n).toNat

end

end A105083.P16753114364788066217

namespace A105083

/-- `A288724(Δ[A288696(Δ[n²])])` -/
def P16753114364788066217.Spec : Prop :=
  ∀ n, P16753114364788066217.a n = A105083 n

end A105083

/-! ## A105083.P16074655198605193280

`A078734(A048715(n+1))`
-/

namespace A105083.P16074655198605193280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078734 (A048715 (n + 1)).toNat

end

end A105083.P16074655198605193280

namespace A105083

/-- `A078734(A048715(n+1))` -/
def P16074655198605193280.Spec : Prop :=
  ∀ n, P16074655198605193280.a n = A105083 n

end A105083

/-! ## A105083.P17888391811059145639

`A007880(A048715(n))`
-/

namespace A105083.P17888391811059145639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007880 (A048715 n).toNat

end

end A105083.P17888391811059145639

namespace A105083

/-- `A007880(A048715(n))` -/
def P17888391811059145639.Spec : Prop :=
  ∀ n, P17888391811059145639.a n = A105083 n

end A105083

/-! ## A105083.P6528669351975296665

`A003324(A048715(n)+1)`
-/

namespace A105083.P6528669351975296665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003324 (A048715 n + 1).toNat

end

end A105083.P6528669351975296665

namespace A105083

/-- `A003324(A048715(n)+1)` -/
def P6528669351975296665.Spec : Prop :=
  ∀ n, P6528669351975296665.a n = A105083 n

end A105083

/-! ## A105083.P13084232369578984983

`(record[A003188(record[A003188(4*n)])]+1)%4`
-/

namespace A105083.P13084232369578984983
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003188 (4 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003188 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1) 4

end

end A105083.P13084232369578984983

namespace A105083

/-- `(record[A003188(record[A003188(4*n)])]+1)%4` -/
def P13084232369578984983.Spec : Prop :=
  ∀ n, P13084232369578984983.a n = A105083 n

end A105083

/-! ## A105083.P5313039778606978841

`A166238(n+1)%3+1`
-/

namespace A105083.P5313039778606978841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A166238 (n + 1)) 3 + 1

end

end A105083.P5313039778606978841

namespace A105083

/-- `A166238(n+1)%3+1` -/
def P5313039778606978841.Spec : Prop :=
  ∀ n, P5313039778606978841.a n = A105083 n

end A105083

/-! ## A105083.P8377204516053961759

`A010882(A166238(n+1))`
-/

namespace A105083.P8377204516053961759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010882 (A166238 (n + 1)).toNat

end

end A105083.P8377204516053961759

namespace A105083

/-- `A010882(A166238(n+1))` -/
def P8377204516053961759.Spec : Prop :=
  ∀ n, P8377204516053961759.a n = A105083 n

end A105083

/-!
# A105084: Triangle read by rows: a[n, m] = a[n - 1, m] + binomial[n, m]; n <=m.

The programs for A105084, there is no canonical definition to state claims against.
-/

/-! ## A105084.P2964202237057309266

`and(1, char[∑[n]]+1)*A104712(n+2)+1`
-/

namespace A105084.P2964202237057309266
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.land 1 ((if ∃ j, f1 j = n then 1 else 0) + 1) : ℤ) * A104712 (n + 2) + 1

end

end A105084.P2964202237057309266

/-! ## A105084.P3467496209224811413

`A104712(2+n)%A167883(n)+1`
-/

namespace A105084.P3467496209224811413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A104712 (2 + n)) (A167883 n) + 1

end

end A105084.P3467496209224811413

/-! ## A105084.P3594295422253245009

`A153861(comp[∑[n]])%A019538(n+1)+1`
-/

namespace A105084.P3594295422253245009
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A153861 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)) (A019538 (n + 1)) + 1

end

end A105084.P3594295422253245009

/-! ## A105084.P15635028162165701194

`ceil(ceil(A025668(n+1)/6)/6)*A104712(n+2)+1`
-/

namespace A105084.P15635028162165701194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(⌈(A025668 (n + 1) : ℚ) / 6⌉ : ℚ) / 6⌉ * A104712 (n + 2) + 1

end

end A105084.P15635028162165701194

/-! ## A105084.P10611972940046308419

`A206735(A080036(A080036(n)))+1`
-/

namespace A105084.P10611972940046308419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206735 (A080036 (A080036 n).toNat).toNat + 1

end

end A105084.P10611972940046308419

/-! ## A105084.P16668918999033743945

`A167407(n)+A153861(A080036(n))`
-/

namespace A105084.P16668918999033743945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167407 n + A153861 (A080036 n).toNat

end

end A105084.P16668918999033743945

/-! ## A105084.P17137809954787299969

`A263017(eq[A079071(n), A324640(n+1)])`
-/

namespace A105084.P17137809954787299969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079071 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324640 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263017 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A105084.P17137809954787299969

/-! ## A105084.P8494392407571684394

`A184049(A080036(n))+A001221(A059268(n))`
-/

namespace A105084.P8494392407571684394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184049 (A080036 n).toNat + A001221 (A059268 n).toNat

end

end A105084.P8494392407571684394

/-!
# A105085: Write the terms of A102370 in base 2, read by upward-sloping diagonals and convert to base 10.

The programs for A105085, there is no canonical definition to state claims against.
-/

/-! ## A105085.P8721477305451256946

`4*A103185(floor((sqrt(5)+n)/2))+n+2`
-/

namespace A105085.P8721477305451256946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A103185 ⌊(Real.sqrt (5 : ℝ) + (n : ℝ)) / 2⌋.toNat + (n : ℤ) + 2

end

end A105085.P8721477305451256946

/-! ## A105085.P5962643337967948870

`A016825(A103185(floor(n/2)+1))+n`
-/

namespace A105085.P5962643337967948870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016825 (A103185 (⌊(n : ℚ) / 2⌋ + 1).toNat).toNat + (n : ℤ)

end

end A105085.P5962643337967948870

/-!
# A105086: Sum of the divisors of n minus the least nontrivial proper divisor of n.

The programs for A105086, the canonical program `A105086.P17420154800361200588` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A105086 has offset 2).

The definition of A105086 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A105086.P17420154800361200588

`A000203(n+2)-A020639(n+2)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A105086

/-- `A000203(n+2)-A020639(n+2)` -/
def P17420154800361200588.Spec : Prop :=
  ∀ n, P17420154800361200588.a n = A105086 (n + 2)

theorem P17420154800361200588.correct : P17420154800361200588.Spec := by
  intro n
  simp only [A105086, Nat.add_sub_cancel]

end A105086

/-! ## A105086.P15556205194385007852

`A326146(2+n)+2+n`
-/

namespace A105086.P15556205194385007852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326146 (2 + n) + 2 + (n : ℤ)

end

end A105086.P15556205194385007852

namespace A105086

/-- `A326146(2+n)+2+n` -/
def P15556205194385007852.Spec : Prop :=
  ∀ n, P15556205194385007852.a n = A105086 (n + 2)

end A105086

/-! ## A105086.P16995582196399368246

`∑{d}[n+2, #%#²]+1-A020639(n+2)`
-/

namespace A105086.P16995582196399368246
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d % d ^ 2 + 1 : ℕ) : ℤ) - A020639 (n + 2)

end

end A105086.P16995582196399368246

namespace A105086

/-- `∑{d}[n+2, #%#²]+1-A020639(n+2)` -/
def P16995582196399368246.Spec : Prop :=
  ∀ n, P16995582196399368246.a n = A105086 (n + 2)

end A105086

/-! ## A105086.P6053356579432901131

`A000203(2+n)-A092067(n+1)`
-/

namespace A105086.P6053356579432901131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (2 + n) - A092067 (n + 1)

end

end A105086.P6053356579432901131

namespace A105086

/-- `A000203(2+n)-A092067(n+1)` -/
def P6053356579432901131.Spec : Prop :=
  ∀ n, P6053356579432901131.a n = A105086 (n + 2)

end A105086

/-! ## A105086.P11936218749369547919

`A000203(n+2)-(A057237(n+2)+1)`
-/

namespace A105086.P11936218749369547919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 2) - (A057237 (n + 2) + 1)

end

end A105086.P11936218749369547919

namespace A105086

/-- `A000203(n+2)-(A057237(n+2)+1)` -/
def P11936218749369547919.Spec : Prop :=
  ∀ n, P11936218749369547919.a n = A105086 (n + 2)

end A105086

/-! ## A105086.P14008042618893922810

`A074400(n+2)/2-A020639(n+2)`
-/

namespace A105086.P14008042618893922810
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074400 (n + 2) : ℚ) / 2 - (A020639 (n + 2) : ℚ)

end

end A105086.P14008042618893922810

namespace A105086

/-- `A074400(n+2)/2-A020639(n+2)` -/
def P14008042618893922810.Spec : Prop :=
  ∀ n, P14008042618893922810.a n = (A105086 (n + 2) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14008042618893922810.correct : P14008042618893922810.Spec := by
  intro n
  simp only [A105086, Nat.add_sub_cancel, A105086.P14008042618893922810.a, A105086.P17420154800361200588.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A074400, A074400.P16312391460013478761.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A105086

/-! ## A105086.P4530187660812576083

`A007947(n+2)+A326142(n+2)-A020639(n+2)`
-/

namespace A105086.P4530187660812576083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 2) + (A326142 (n + 2) - A020639 (n + 2))

end

end A105086.P4530187660812576083

namespace A105086

/-- `A007947(n+2)+A326142(n+2)-A020639(n+2)` -/
def P4530187660812576083.Spec : Prop :=
  ∀ n, P4530187660812576083.a n = A105086 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P4530187660812576083.correct : P4530187660812576083.Spec := by
  intro n
  simp only [A105086, Nat.add_sub_cancel, A105086.P4530187660812576083.a, A105086.P17420154800361200588.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A326142, A326142.P15415912859726343761.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A105086

/-! ## A105086.P268639858384574200

`A325817(n+2)+A325818(n+2)-A020639(n+2)`
-/

namespace A105086.P268639858384574200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325817 (n + 2) + (A325818 (n + 2) - A020639 (n + 2))

end

end A105086.P268639858384574200

namespace A105086

/-- `A325817(n+2)+A325818(n+2)-A020639(n+2)` -/
def P268639858384574200.Spec : Prop :=
  ∀ n, P268639858384574200.a n = A105086 (n + 2)

end A105086

/-! ## A105086.P10685621642646112647

`A325965(n+2)+A325966(n+2)-A020639(n+2)`
-/

namespace A105086.P10685621642646112647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325965 (n + 2) + (A325966 (n + 2) - A020639 (n + 2))

end

end A105086.P10685621642646112647

namespace A105086

/-- `A325965(n+2)+A325966(n+2)-A020639(n+2)` -/
def P10685621642646112647.Spec : Prop :=
  ∀ n, P10685621642646112647.a n = A105086 (n + 2)

end A105086

/-! ## A105086.P3134616548085965393

`A326065(n+2)+A326066(n+2)-A020639(n+2)`
-/

namespace A105086.P3134616548085965393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326065 (n + 2) + (A326066 (n + 2) - A020639 (n + 2))

end

end A105086.P3134616548085965393

namespace A105086

/-- `A326065(n+2)+A326066(n+2)-A020639(n+2)` -/
def P3134616548085965393.Spec : Prop :=
  ∀ n, P3134616548085965393.a n = A105086 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P3134616548085965393.correct : P3134616548085965393.Spec := by
  intro n
  simp only [A105086, Nat.add_sub_cancel, A105086.P3134616548085965393.a, A105086.P17420154800361200588.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A326065, A326065.P10914025200384499643.a, A326066, A326066.P5852705597693000256.a, A032742, A032742.P14489579072839730134.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A105086

/-! ## A105086.P13844568942444708337

`A326135(n+2)+A326136(n+2)-A020639(n+2)`
-/

namespace A105086.P13844568942444708337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326135 (n + 2) + (A326136 (n + 2) - A020639 (n + 2))

end

end A105086.P13844568942444708337

namespace A105086

/-- `A326135(n+2)+A326136(n+2)-A020639(n+2)` -/
def P13844568942444708337.Spec : Prop :=
  ∀ n, P13844568942444708337.a n = A105086 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P13844568942444708337.correct : P13844568942444708337.Spec := by
  intro n
  simp only [A105086, Nat.add_sub_cancel, A105086.P13844568942444708337.a, A105086.P17420154800361200588.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A326135, A326135.P16806921798019372248.a, A326136, A326136.P11506757993366939969.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A105086

/-! ## A105086.P8480350389270055412

`A046666(n+2)+A325972(n+2)-A325970(n+2)`
-/

namespace A105086.P8480350389270055412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046666 (n + 2) + (A325972 (n + 2) - A325970 (n + 2))

end

end A105086.P8480350389270055412

namespace A105086

/-- `A046666(n+2)+A325972(n+2)-A325970(n+2)` -/
def P8480350389270055412.Spec : Prop :=
  ∀ n, P8480350389270055412.a n = A105086 (n + 2)

end A105086

/-! ## A105086.P14755164230082561305

`A000203(n+2)-(A374197(n+2)+A374196(n+2))`
-/

namespace A105086.P14755164230082561305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 2) - (A374197 (n + 2) + A374196 (n + 2))

end

end A105086.P14755164230082561305

namespace A105086

/-- `A000203(n+2)-(A374197(n+2)+A374196(n+2))` -/
def P14755164230082561305.Spec : Prop :=
  ∀ n, P14755164230082561305.a n = A105086 (n + 2)

end A105086

/-! ## A105086.P11445741355287003001

`A000203(n+2)-A326136(n+2)/A326065(n+2)`
-/

namespace A105086.P11445741355287003001
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 2) : ℚ) - (A326136 (n + 2) : ℚ) / (A326065 (n + 2) : ℚ)

end

end A105086.P11445741355287003001

namespace A105086

/-- `A000203(n+2)-A326136(n+2)/A326065(n+2)` -/
def P11445741355287003001.Spec : Prop :=
  ∀ n, P11445741355287003001.a n = (A105086 (n + 2) : ℚ)

end A105086

/-! ## A105086.P17382512805722260512

`A046666(n+2)+A001065(n+2)`
-/

namespace A105086.P17382512805722260512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046666 (n + 2) + A001065 (n + 2)

end

end A105086.P17382512805722260512

namespace A105086

/-- `A046666(n+2)+A001065(n+2)` -/
def P17382512805722260512.Spec : Prop :=
  ∀ n, P17382512805722260512.a n = A105086 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P17382512805722260512.correct : P17382512805722260512.Spec := by
  intro n
  simp only [A105086, Nat.add_sub_cancel, A105086.P17382512805722260512.a, A105086.P17420154800361200588.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001065, A001065.P4097147489331274860.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A046666, A046666.P977647153724462194.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A105086

/-! ## A105086.P6231421125871849785

`abs(A143348(n+2))-A020639(n+2)`
-/

namespace A105086.P6231421125871849785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A143348 (n + 2)| - A020639 (n + 2)

end

end A105086.P6231421125871849785

namespace A105086

/-- `abs(A143348(n+2))-A020639(n+2)` -/
def P6231421125871849785.Spec : Prop :=
  ∀ n, P6231421125871849785.a n = A105086 (n + 2)

end A105086

/-! ## A105086.P5865549152797810536

`Δ[A160664(n+1)]-A020639(n+2)`
-/

namespace A105086.P5865549152797810536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A020639 (n + 2)

end

end A105086.P5865549152797810536

namespace A105086

/-- `Δ[A160664(n+1)]-A020639(n+2)` -/
def P5865549152797810536.Spec : Prop :=
  ∀ n, P5865549152797810536.a n = A105086 (n + 2)

end A105086

/-! ## A105086.P12918600645892035735

`A088580(n+2)-(A020639(n+2)+1)`
-/

namespace A105086.P12918600645892035735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088580 (n + 2) - (A020639 (n + 2) + 1)

end

end A105086.P12918600645892035735

namespace A105086

/-- `A088580(n+2)-(A020639(n+2)+1)` -/
def P12918600645892035735.Spec : Prop :=
  ∀ n, P12918600645892035735.a n = A105086 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P12918600645892035735.correct : P12918600645892035735.Spec := by
  intro n
  simp only [A105086, Nat.add_sub_cancel, A105086.P12918600645892035735.a, A105086.P17420154800361200588.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A088580, A088580.P3089093194242277422.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A105086

/-! ## A105086.P1095253505692208610

`A117003(n+2)-(A079667(n+2)+A020639(n+2))`
-/

namespace A105086.P1095253505692208610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117003 (n + 2) - (A079667 (n + 2) + A020639 (n + 2))

end

end A105086.P1095253505692208610

namespace A105086

/-- `A117003(n+2)-(A079667(n+2)+A020639(n+2))` -/
def P1095253505692208610.Spec : Prop :=
  ∀ n, P1095253505692208610.a n = A105086 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P1095253505692208610.correct : P1095253505692208610.Spec := by
  intro n
  simp only [A105086, Nat.add_sub_cancel, A105086.P1095253505692208610.a, A105086.P17420154800361200588.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A079667, A079667.P14511190976572101937.a, A117003, A117003.P17752190121858811071.a, A038548, A038548.P12593795823109361725.a, A357259, A357259.P10940546597892317752.f1, A357259.P10940546597892317752.a, A000005, A000005.P16091521709108585461.a, A056924, A056924.P8846060015044098494.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A105086

/-! ## A105086.P18084988715036223157

`A079667(n+2)+A117004(n+2)-A020639(n+2)`
-/

namespace A105086.P18084988715036223157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079667 (n + 2) + (A117004 (n + 2) - A020639 (n + 2))

end

end A105086.P18084988715036223157

namespace A105086

/-- `A079667(n+2)+A117004(n+2)-A020639(n+2)` -/
def P18084988715036223157.Spec : Prop :=
  ∀ n, P18084988715036223157.a n = A105086 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P18084988715036223157.correct : P18084988715036223157.Spec := by
  intro n
  simp only [A105086, Nat.add_sub_cancel, A105086.P18084988715036223157.a, A105086.P17420154800361200588.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A079667, A079667.P14511190976572101937.a, A117004, A117004.P4665019715661931704.a, A038548, A038548.P12593795823109361725.a, A357259, A357259.P10940546597892317752.f1, A357259.P10940546597892317752.a, A000005, A000005.P16091521709108585461.a, A056924, A056924.P8846060015044098494.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A105086

/-!
# A105087: Absolute difference between the sums of the left and right diagonals of ordered 2 X 2 prime squares.

The programs for A105087, there is no canonical definition to state claims against.
-/

/-! ## A105087.P8299724968796780901

`abs(A110854(Δ[n²]))`
-/

namespace A105087.P8299724968796780901
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A110854 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat|

end

end A105087.P8299724968796780901

/-! ## A105087.P15230476895300339719

`abs(A261470(4*n+1))`
-/

namespace A105087.P15230476895300339719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A261470 (4 * n + 1)|

end

end A105087.P15230476895300339719

/-! ## A105087.P7747592421232562550

`abs(A110854(1+2*n)%45)`
-/

namespace A105087.P7747592421232562550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.tmod (A110854 (1 + 2 * n)) 45|

end

end A105087.P7747592421232562550

/-! ## A105087.P383036025320479811

`A000196(A110854(2*n+1)²)`
-/

namespace A105087.P383036025320479811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A110854 (2 * n + 1) ^ 2).toNat

end

end A105087.P383036025320479811

/-! ## A105087.P11719656789197601108

`A053615(A261470(4*n+1)²)`
-/

namespace A105087.P11719656789197601108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053615 (A261470 (4 * n + 1) ^ 2).toNat

end

end A105087.P11719656789197601108

/-! ## A105087.P10550212139668678710

`gcd(A000038(n), A110854(2*n+1))`
-/

namespace A105087.P10550212139668678710
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A110854 (2 * n + 1))

end

end A105087.P10550212139668678710

/-! ## A105087.P16993494954531844945

`lcm(A000034(n), A110854(2*n+1))`
-/

namespace A105087.P16993494954531844945
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000034 n) (A110854 (2 * n + 1))

end

end A105087.P16993494954531844945

/-! ## A105087.P7386411490204959890

`∑{d}[A110854(2*n+1), A000010(#)]`
-/

namespace A105087.P7386411490204959890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110854 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A000010 d

end

end A105087.P7386411490204959890

/-! ## A105087.P10402575889242900244

`∑{d}[A261470(4*n+1), A000010(#)]`
-/

namespace A105087.P10402575889242900244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261470 (4 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A000010 d

end

end A105087.P10402575889242900244

/-!
# A105088: Sum of the sides of ordered 2 X 2 prime squares.

The programs for A105088, there is no canonical definition to state claims against.
-/

/-! ## A105088.P16963629399865175758

`2*A094207(n+1)`
-/

namespace A105088.P16963629399865175758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A094207 (n + 1)

end

end A105088.P16963629399865175758

/-! ## A105088.P12210596495111872398

`Δ[2*A109722(2*n)]`
-/

namespace A105088.P12210596495111872398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A109722 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A105088.P12210596495111872398

/-! ## A105088.P17167279592073228326

`Δ[2*A007504(4*n)]`
-/

namespace A105088.P17167279592073228326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007504 (4 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A105088.P17167279592073228326

/-! ## A105088.P15813911697610755265

`Δ[2*A262392(4*n)]`
-/

namespace A105088.P15813911697610755265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A262392 (4 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A105088.P15813911697610755265

/-! ## A105088.P10545650656444113097

`2*A034963(1+4*n)`
-/

namespace A105088.P10545650656444113097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A034963 (1 + 4 * n)

end

end A105088.P10545650656444113097

/-!
# A105089: Sum of the primes in ordered 3 X 3 prime squares.

The programs for A105089, the canonical program `A105089.P15788366358881064948` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A105089 has offset 1).

The definition of A105089 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A105089.P6893753963837294984

`Δ[A007504(9*n)]`
-/

namespace A105089.P6893753963837294984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (9 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A105089.P6893753963837294984

namespace A105089

/-- `Δ[A007504(9*n)]` -/
def P6893753963837294984.Spec : Prop :=
  ∀ n, P6893753963837294984.a n = A105089 (n + 1)

end A105089

/-! ## A105089.P1847274117804209458

`A127336(9*n+1)`
-/

namespace A105089.P1847274117804209458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127336 (9 * n + 1)

end

end A105089.P1847274117804209458

namespace A105089

/-- `A127336(9*n+1)` -/
def P1847274117804209458.Spec : Prop :=
  ∀ n, P1847274117804209458.a n = A105089 (n + 1)

end A105089

/-! ## A105089.P12008392663511096383

`Δ[A014284(9*n+1)]`
-/

namespace A105089.P12008392663511096383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014284 (9 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A105089.P12008392663511096383

namespace A105089

/-- `Δ[A014284(9*n+1)]` -/
def P12008392663511096383.Spec : Prop :=
  ∀ n, P12008392663511096383.a n = A105089 (n + 1)

end A105089

/-! ## A105089.P9128804241589832028

`Δ[A175965(9*n+2)]`
-/

namespace A105089.P9128804241589832028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175965 (9 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A105089.P9128804241589832028

namespace A105089

/-- `Δ[A175965(9*n+2)]` -/
def P9128804241589832028.Spec : Prop :=
  ∀ n, P9128804241589832028.a n = A105089 (n + 1)

end A105089

/-! ## A105089.P15788366358881064948

`Δ[A036439(A016777(3*n))]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A105089

/-- `Δ[A036439(A016777(3*n))]` -/
def P15788366358881064948.Spec : Prop :=
  ∀ n, P15788366358881064948.a n = A105089 (n + 1)

theorem P15788366358881064948.correct : P15788366358881064948.Spec := by
  intro n
  simp only [A105089, Nat.add_sub_cancel]

end A105089

/-!
# A105091: Sum of the right diagonal in ordered 3 X 3 prime squares.

The programs for A105091, the canonical program `A105091.P13248065940832064055` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A105091 has offset 1).

The definition of A105091 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A105091.P13248065940832064055

`A000040(9*(n+1)-6)+A000040(9*(n+1)-4)+A000040(9*(n+1)-2)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A105091

/-- `A000040(9*(n+1)-6)+A000040(9*(n+1)-4)+A000040(9*(n+1)-2)` -/
def P13248065940832064055.Spec : Prop :=
  ∀ n, P13248065940832064055.a n = A105091 (n + 1)

theorem P13248065940832064055.correct : P13248065940832064055.Spec := by
  intro n
  simp only [A105091, Nat.add_sub_cancel]

end A105091

/-!
# A105092: Sum of the sides of ordered 2 prime sided prime triangles.

The programs for A105092, there is no canonical definition to state claims against.
-/

/-! ## A105092.P138424110762482689

`A100500(1+n)*2`
-/

namespace A105092.P138424110762482689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100500 (1 + n) * 2

end

end A105092.P138424110762482689

/-! ## A105092.P11217802951424890266

`Δ[2*A007504(3*n)]`
-/

namespace A105092.P11217802951424890266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007504 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A105092.P11217802951424890266

/-! ## A105092.P11275257777417064970

`2*A034961(1+3*n)`
-/

namespace A105092.P11275257777417064970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A034961 (1 + 3 * n)

end

end A105092.P11275257777417064970

/-! ## A105092.P5021729354595542573

`Δ[2*A014284(3*n+1)]`
-/

namespace A105092.P5021729354595542573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A014284 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A105092.P5021729354595542573

/-! ## A105092.P9189915458879737950

`Δ[2*A036439(3*n+1)]`
-/

namespace A105092.P9189915458879737950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A036439 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A105092.P9189915458879737950

/-!
# A105093: Numbers n such that n = prime(k) + prime(k+3) = prime(k+1) + prime(k+2) for some k.

The programs for A105093, there is no canonical definition to state claims against.
-/

/-! ## A105093.P10850292611114708874

`2*A263674(1+n)`
-/

namespace A105093.P10850292611114708874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A263674 (1 + n)

end

end A105093.P10850292611114708874

/-! ## A105093.P5494928257092526762

`A263674(n+1)+A263674(n+1)`
-/

namespace A105093.P5494928257092526762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263674 (n + 1) + A263674 (n + 1)

end

end A105093.P5494928257092526762

/-! ## A105093.P4514648763414427790

`A001043(A022884(n+1)+1)`
-/

namespace A105093.P4514648763414427790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001043 (A022884 (n + 1) + 1).toNat

end

end A105093.P4514648763414427790

/-! ## A105093.P5815962075074788917

`∩[A001043(n+1), A131019(n+1)]`
-/

namespace A105093.P5815962075074788917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001043 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131019 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A105093.P5815962075074788917

/-! ## A105093.P3346541294948976436

`∩[A011974(n+1), A131019(n+1)]`
-/

namespace A105093.P3346541294948976436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011974 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131019 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A105093.P3346541294948976436

/-! ## A105093.P4321125045217332262

`∩[A131019(n+1), A164653(n+1)]`
-/

namespace A105093.P4321125045217332262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131019 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164653 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A105093.P4321125045217332262

/-! ## A105093.P7630336971785300334

`A022885(n+1)+A000040(A022884(n+1)+3)`
-/

namespace A105093.P7630336971785300334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022885 (n + 1) + A000040 (A022884 (n + 1) + 3).toNat

end

end A105093.P7630336971785300334

/-! ## A105093.P13644335153783998976

`A004277(A263674(n+1))`
-/

namespace A105093.P13644335153783998976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A263674 (n + 1)).toNat

end

end A105093.P13644335153783998976

/-! ## A105093.P5730282595642785564

`A013634(A373299(n+1))`
-/

namespace A105093.P5730282595642785564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013634 (A373299 (n + 1)).toNat

end

end A105093.P5730282595642785564

/-!
# A105094: Expansion of 8 * (eta(q^2) / eta(q)^2)^8 in powers of q.

The programs for A105094, there is no canonical definition to state claims against.
-/

/-! ## A105094.P6265307734287463519

`8*A319553(n)`
-/

namespace A105094.P6265307734287463519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A319553 n

end

end A105094.P6265307734287463519

/-! ## A105094.P15933708761967463196

`abs(8*A004409(n))`
-/

namespace A105094.P15933708761967463196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |8 * A004409 n|

end

end A105094.P15933708761967463196

/-! ## A105094.P1483689189085081655

`8*A004409(n)*A033999(n)`
-/

namespace A105094.P1483689189085081655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * (A004409 n * A033999 n)

end

end A105094.P1483689189085081655

/-! ## A105094.P1823919228796796561

`8*gcd(A000038(n), A004409(n))`
-/

namespace A105094.P1823919228796796561
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * Int.gcd (A000038 n) (A004409 n)

end

end A105094.P1823919228796796561

/-! ## A105094.P7761679658253212084

`abs(A034998(Δ[n²]))`
-/

namespace A105094.P7761679658253212084
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A034998 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat|

end

end A105094.P7761679658253212084

/-! ## A105094.P1564223396559777332

`record[-A034998(n+1)]`
-/

namespace A105094.P1564223396559777332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A034998 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A105094.P1564223396559777332

/-! ## A105094.P17530712717318260511

`lcm(A034998(A005843(n)+1), A234959(n+1))`
-/

namespace A105094.P17530712717318260511
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A034998 (A005843 n + 1).toNat) (A234959 (n + 1))

end

end A105094.P17530712717318260511

/-!
# A105095: Expansion of 8*eta(2*tau)^8/eta(tau)^16 + eta(tau/2)^8/eta(tau)^16.

The programs for A105095, there is no canonical definition to state claims against.
-/

/-! ## A105095.P7835420989435604247

`record[A034998(n)]`
-/

namespace A105095.P7835420989435604247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034998 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A105095.P7835420989435604247

/-! ## A105095.P10801351888972998283

`A034998(2*n)`
-/

namespace A105095.P10801351888972998283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034998 (2 * n)

end

end A105095.P10801351888972998283

/-!
# A105096: Length of shortest Lucas chain for n.

The programs for A105096, there is no canonical definition to state claims against.
-/

/-! ## A105096.P771044338406473679

`A266143(A069530(3*n+1))+A064097(n+1)`
-/

namespace A105096.P771044338406473679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266143 (A069530 (3 * n + 1)).toNat + A064097 (n + 1)

end

end A105096.P771044338406473679

/-! ## A105096.P15007472313310782235

`A240328(A065666(2*n+5))+A064097(n+1)`
-/

namespace A105096.P15007472313310782235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240328 (A065666 (2 * n + 5)).toNat + A064097 (n + 1)

end

end A105096.P15007472313310782235

/-! ## A105096.P7236297985035970963

`A353627(A312849(2*(n+2))²)+A064097(n+1)`
-/

namespace A105096.P7236297985035970963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353627 (A312849 (2 * (n + 2)) ^ 2).toNat + A064097 (n + 1)

end

end A105096.P7236297985035970963

/-! ## A105096.P13208893215968282597

`A173419(A029744(n+1))`
-/

namespace A105096.P13208893215968282597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173419 (A029744 (n + 1)).toNat

end

end A105096.P13208893215968282597

/-!
# A105098: Minimum number of squares (repeated adjacent nonempty subwords) in a binary string of length n.

The programs for A105098, there is no canonical definition to state claims against.
-/

/-! ## A105098.P10161071623551499490

`floor(A056738(n+1)/(n+9))`
-/

namespace A105098.P10161071623551499490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A056738 (n + 1) : ℚ) / (n + 9 : ℚ)⌋

end

end A105098.P10161071623551499490

/-! ## A105098.P4062023170275488997

`round(A175777(3*n)/(n+2)²)`
-/

namespace A105098.P4062023170275488997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A175777 (3 * n) : ℚ) / ((n + 2) ^ 2 : ℚ))

end

end A105098.P4062023170275488997

/-! ## A105098.P6787682057667651387

`A135661(xor(2, A024513(n+1)))`
-/

namespace A105098.P6787682057667651387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135661 (Int.xor 2 (A024513 (n + 1))).toNat

end

end A105098.P6787682057667651387

/-! ## A105098.P3859040785170880714

`floor(A034887(record[A316020(n)])/4)`
-/

namespace A105098.P3859040785170880714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316020 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A034887 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat : ℚ) / 4⌋

end

end A105098.P3859040785170880714

/-! ## A105098.P9849866662069085100

`round(A017177(n)/A017164(2*(n+1)))`
-/

namespace A105098.P9849866662069085100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A017177 n : ℚ) / (A017164 (2 * (n + 1)) : ℚ))

end

end A105098.P9849866662069085100

