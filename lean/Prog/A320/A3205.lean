import SequenceMachineLib.Basic
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C004
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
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
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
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
import SequenceMachineLib.Triangle
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.offset_window_closers
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A320501: Main diagonal of array in A320500.

The programs for A320501, there is no canonical definition to state claims against.
-/

/-! ## A320501.P13996429596064157171

`A320500(∑[4*n]+1)`
-/

namespace A320501.P13996429596064157171
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320500 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A320501.P13996429596064157171

/-!
# A320502: a(n) = Sum_{k=0..n} (k!)^2 * abs(Stirling1(n,k)).

The programs for A320502, there is no canonical definition to state claims against.
-/

/-! ## A320502.P620093081014793168

`A145391(n!²)`
-/

namespace A320502.P620093081014793168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145391 (Nat.factorial n ^ 2)

end

end A320502.P620093081014793168

/-!
# A320503: Lexicographically earliest sequence of distinct positive terms such that a(1) = 1, a(2) = 2, and for any n > 2, the least prime factor of a(n) does not exceed the prime next to the least prime factor of a(n-1).

The programs for A320503, there is no canonical definition to state claims against.
-/

/-! ## A320503.P6401885493798701500

`fo[A320504(n+1)-1]+1`
-/

namespace A320503.P6401885493798701500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320504 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A320503.P6401885493798701500

/-!
# A320504: Inverse permutation to A320503.

The programs for A320504, there is no canonical definition to state claims against.
-/

/-! ## A320504.P4746318538574224618

`fo[A320503(n+1)-1]+1`
-/

namespace A320504.P4746318538574224618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320503 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A320504.P4746318538574224618

/-!
# A320506: First ionization energy (in kJ/mol) of the chemical elements, rounded to the nearest integer.

The programs for A320506, there is no canonical definition to state claims against.
-/

/-! ## A320506.P2390532354504090891

`A322834(∑[n]+1)`
-/

namespace A320506.P2390532354504090891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322834 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A320506.P2390532354504090891

/-!
# A320508: T(n,k) = binomial(n - k - 1, k), 0 <= k < n, and T(n,n) = (-1)^n, triangle read by rows.

The programs for A320508, the canonical program `A320508.P14803978397340880745` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A320508 has offset 0).

The definition of A320508 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A320508.P5290491717561104497

`C(row(n)-col(n), col(n))-T(n-1,k-1)` with `a(0)=1`
-/

namespace A320508.P5290491717561104497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Nat.choose ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat (SequenceMachineLib.triCol n) : ℤ) - SequenceMachineLib.triUpLeft a n

end

end A320508.P5290491717561104497

namespace A320508

/-- `C(row(n)-col(n), col(n))-T(n-1,k-1)` -/
def P5290491717561104497.Spec : Prop :=
  ∀ n, P5290491717561104497.a n = A320508 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P5290491717561104497.correct : P5290491717561104497.Spec := by
  sequence_tactic Tactics.offset_window_closers [A320508] [A320508.P5290491717561104497.a, A320508.P14803978397340880745.a] []

end A320508

/-! ## A320508.P14803978397340880745

`A052553(n)-T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A320508

/-- `A052553(n)-T(n-1,k-1)` -/
def P14803978397340880745.Spec : Prop :=
  ∀ n, P14803978397340880745.a n = A320508 n

theorem P14803978397340880745.correct : P14803978397340880745.Spec := by
  intro n
  simp only [A320508]

end A320508

/-! ## A320508.P2511041914834088398

`A055017(A164899(n+1))`
-/

namespace A320508.P2511041914834088398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055017 (A164899 (n + 1)).toNat

end

end A320508.P2511041914834088398

namespace A320508

/-- `A055017(A164899(n+1))` -/
def P2511041914834088398.Spec : Prop :=
  ∀ n, P2511041914834088398.a n = A320508 n

end A320508

/-! ## A320508.P9782597167885316375

`A108561(n)%A356601(A007318(3*n))`
-/

namespace A320508.P9782597167885316375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A108561 n) (A356601 (A007318 (3 * n)).toNat)

end

end A320508.P9782597167885316375

namespace A320508

/-- `A108561(n)%A356601(A007318(3*n))` -/
def P9782597167885316375.Spec : Prop :=
  ∀ n, P9782597167885316375.a n = A320508 n

end A320508

/-!
# A320509: Number of partitions of n such that the successive differences of consecutive parts are nonincreasing, and first difference <= first part.

The programs for A320509, there is no canonical definition to state claims against.
-/

/-! ## A320509.P13872094412945441574

`A343378(2*n)-A102683(A241170(n+3))`
-/

namespace A320509.P13872094412945441574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343378 (2 * n) - A102683 (A241170 (n + 3)).toNat

end

end A320509.P13872094412945441574

/-! ## A320509.P13049683720072947037

`A343378(A064222(n)+A004907(n+1))`
-/

namespace A320509.P13049683720072947037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343378 (A064222 n + A004907 (n + 1)).toNat

end

end A320509.P13049683720072947037

/-!
# A320510: Number of partitions of n such that the successive differences of consecutive parts are decreasing, and first difference < first part.

The programs for A320510, there is no canonical definition to state claims against.
-/

/-! ## A320510.P17869024856950561774

`A257062(A000120(record[A207391(n+1)]))`
-/

namespace A320510.P17869024856950561774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207391 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257062 (A000120 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat).toNat

end

end A320510.P17869024856950561774

/-! ## A320510.P17387252423319207445

`A001227(A018382(n+1)%A018382(n+3))`
-/

namespace A320510.P17387252423319207445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (Int.tmod (A018382 (n + 1)) (A018382 (n + 3))).toNat

end

end A320510.P17387252423319207445

/-! ## A320510.P1363305850695100481

`A064547(Δ[A000322(n+4)])`
-/

namespace A320510.P1363305850695100481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000322 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064547 (f1 (n + 1) - f1 n).toNat

end

end A320510.P1363305850695100481

/-! ## A320510.P9557680969924788631

`A069288((n+1)*A348433(n+1))`
-/

namespace A320510.P9557680969924788631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069288 ((n + 1 : ℤ) * A348433 (n + 1)).toNat

end

end A320510.P9557680969924788631

/-! ## A320510.P14716151541432781946

`A385970(A039843(n))`
-/

namespace A320510.P14716151541432781946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385970 (A039843 n).toNat

end

end A320510.P14716151541432781946

/-!
# A320511: Numbers k with the property that the symmetric representation of sigma(k) has six parts.

The programs for A320511, there is no canonical definition to state claims against.
-/

/-! ## A320511.P17255829491531385574

`eq[6, A237271(n+1)]+1`
-/

namespace A320511.P17255829491531385574
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237271 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A320511.P17255829491531385574

/-! ## A320511.P8492409159929645438

`eq[6, A237271(-xor(n, C(n, n²)-2))]`
-/

namespace A320511.P8492409159929645438
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237271 (-Int.xor (n : ℤ) ((Nat.choose n (n ^ 2) : ℤ) - 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A320511.P8492409159929645438

/-! ## A320511.P16910443868288408262

`eq[6, A237271(A028310(n))]`
-/

namespace A320511.P16910443868288408262
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237271 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A320511.P16910443868288408262

/-! ## A320511.P3374159359789899870

`eq[6, A237271(A093178(n))]`
-/

namespace A320511.P3374159359789899870
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237271 (A093178 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A320511.P3374159359789899870

/-! ## A320511.P2023370369870238658

`eq[6, A237271(A257088(n))]`
-/

namespace A320511.P2023370369870238658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237271 (A257088 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A320511.P2023370369870238658

/-! ## A320511.P7342224728734936634

`A004442(eq[6, A237271(n+1)])`
-/

namespace A320511.P7342224728734936634
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237271 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A320511.P7342224728734936634

/-! ## A320511.P10084342791904125255

`A007535(eq[6, A237271(n+1)])`
-/

namespace A320511.P10084342791904125255
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237271 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007535 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A320511.P10084342791904125255

/-! ## A320511.P8394224391917941618

`A020725(eq[6, A237271(n+1)])`
-/

namespace A320511.P8394224391917941618
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237271 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A320511.P8394224391917941618

/-! ## A320511.P1110563274516298475

`A065190(eq[6, A237271(n+1)])`
-/

namespace A320511.P1110563274516298475
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237271 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065190 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A320511.P1110563274516298475

/-! ## A320511.P12401245474948793403

`A141310(eq[6, A237271(n+1)])`
-/

namespace A320511.P12401245474948793403
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237271 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A320511.P12401245474948793403

/-!
# A320512: Total number of nodes summed over all self-avoiding planar walks starting at (0,0), ending at (n,0), remaining in the first quadrant and using steps (0,1), (1,0), (1,1), (-1,1), and (1,-1) such that (0,1) is never used directly before or after (1,0) or (1,1).

The programs for A320512, there is no canonical definition to state claims against.
-/

/-! ## A320512.P4528154740037960213

`A007957(or(A008486(n), A155666(n)))`
-/

namespace A320512.P4528154740037960213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007957 (Int.lor (A008486 n) (A155666 n)).toNat

end

end A320512.P4528154740037960213

/-!
# A320514: Numbers k such that sigma(sigma(k)) < 2*k + 1.

The programs for A320514, the canonical program `A320514.P1932751579605928193` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A320514 has offset 1).

The definition of A320514 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 495 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A320514.P1932751579605928193

`lt[∑{d}[∑{d}[n, #], #], A001969(n+1)]`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A320514

/-- `lt[∑{d}[∑{d}[n, #], #], A001969(n+1)]` -/
def P1932751579605928193.Spec : Prop :=
  ∀ n, (P1932751579605928193.a n : ℤ) = A320514 (n + 1)

theorem P1932751579605928193.correct : P1932751579605928193.Spec := by
  intro n
  simp only [A320514, Nat.add_sub_cancel]

end A320514

/-! ## A320514.P13600102164235721226

`lt[A051027(n+1)-n-n, 3]+1`
-/

namespace A320514.P13600102164235721226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051027 (n + 1) - (n : ℤ) - (n : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A320514.P13600102164235721226

namespace A320514

/-- `lt[A051027(n+1)-n-n, 3]+1` -/
def P13600102164235721226.Spec : Prop :=
  ∀ n, (P13600102164235721226.a n : ℤ) = A320514 (n + 1)

end A320514

/-! ## A320514.P6696785003212714414

`lt[A051027(C(2, n+2)+n), 2*n+1]`
-/

namespace A320514.P6696785003212714414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051027 (Nat.choose 2 (n + 2) + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A320514.P6696785003212714414

namespace A320514

/-- `lt[A051027(C(2, n+2)+n), 2*n+1]` -/
def P6696785003212714414.Spec : Prop :=
  ∀ n, (P6696785003212714414.a n : ℤ) = A320514 (n + 1)

end A320514

/-! ## A320514.P5016782929959538804

`lt[A051027(A028310(n)), 2*n+1]`
-/

namespace A320514.P5016782929959538804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051027 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A320514.P5016782929959538804

namespace A320514

/-- `lt[A051027(A028310(n)), 2*n+1]` -/
def P5016782929959538804.Spec : Prop :=
  ∀ n, (P5016782929959538804.a n : ℤ) = A320514 (n + 1)

end A320514

/-! ## A320514.P3489759631960158868

`lt[A000203(A000203(n+1)), A285307(n+1)+2]+1`
-/

namespace A320514.P3489759631960158868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A000203 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285307 (n + 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A320514.P3489759631960158868

namespace A320514

/-- `lt[A000203(A000203(n+1)), A285307(n+1)+2]+1` -/
def P3489759631960158868.Spec : Prop :=
  ∀ n, (P3489759631960158868.a n : ℤ) = A320514 (n + 1)

end A320514

/-! ## A320514.P17109420156170225426

`lt[A039653(A039653(n)+1), 2*n]`
-/

namespace A320514.P17109420156170225426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039653 (A039653 n + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A320514.P17109420156170225426

namespace A320514

/-- `lt[A039653(A039653(n)+1), 2*n]` -/
def P17109420156170225426.Spec : Prop :=
  ∀ n, (P17109420156170225426.a n : ℤ) = A320514 (n + 1)

end A320514

/-!
# A320515: Squarefree k > 1 with sigma(sigma(k)) < 2*k + 1.

The programs for A320515, the canonical program `A320515.P18259950122241920025` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A320515 has offset 1).

The definition of A320515 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3608 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A320515.P18259950122241920025

`record[A007913(A320514(2+n))]`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A320515

/-- `record[A007913(A320514(2+n))]` -/
def P18259950122241920025.Spec : Prop :=
  ∀ n, P18259950122241920025.a n = A320515 (n + 1)

theorem P18259950122241920025.correct : P18259950122241920025.Spec := by
  intro n
  simp only [A320515, Nat.add_sub_cancel]

end A320515

/-! ## A320515.P4146912052457113269

`filter[A320514(2+n), A008966(#)]`
-/

namespace A320515.P4146912052457113269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320514 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A320515.P4146912052457113269

namespace A320515

/-- `filter[A320514(2+n), A008966(#)]` -/
def P4146912052457113269.Spec : Prop :=
  ∀ n, P4146912052457113269.a n = A320515 (n + 1)

end A320515

/-! ## A320515.P11902405599626502469

`filter[A320514(1+n), A353471(#)]`
-/

namespace A320515.P11902405599626502469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320514 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353471 (f1 j).toNat = 1) n)

end

end A320515.P11902405599626502469

namespace A320515

/-- `filter[A320514(1+n), A353471(#)]` -/
def P11902405599626502469.Spec : Prop :=
  ∀ n, P11902405599626502469.a n = A320515 (n + 1)

end A320515

/-! ## A320515.P3996890895515069410

`filter[A320514(n+1), A353788(#)]`
-/

namespace A320515.P3996890895515069410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320514 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353788 (f1 j).toNat = 1) n)

end

end A320515.P3996890895515069410

namespace A320515

/-- `filter[A320514(n+1), A353788(#)]` -/
def P3996890895515069410.Spec : Prop :=
  ∀ n, P3996890895515069410.a n = A320515 (n + 1)

end A320515

/-! ## A320515.P13359777342305148617

`filter[A320514(n+2), A295316(#)]`
-/

namespace A320515.P13359777342305148617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320514 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A295316 (f1 j).toNat = 1) n)

end

end A320515.P13359777342305148617

namespace A320515

/-- `filter[A320514(n+2), A295316(#)]` -/
def P13359777342305148617.Spec : Prop :=
  ∀ n, P13359777342305148617.a n = A320515 (n + 1)

end A320515

/-! ## A320515.P11663721275545827786

`∩[A167171(n+1), A320514(n+1)]`
-/

namespace A320515.P11663721275545827786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167171 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320514 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320515.P11663721275545827786

namespace A320515

/-- `∩[A167171(n+1), A320514(n+1)]` -/
def P11663721275545827786.Spec : Prop :=
  ∀ n, (P11663721275545827786.a n : ℤ) = A320515 (n + 1)

end A320515

/-! ## A320515.P7299064132658208977

`∩[A084116(n+1), A320514(n+1)]`
-/

namespace A320515.P7299064132658208977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084116 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320514 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320515.P7299064132658208977

namespace A320515

/-- `∩[A084116(n+1), A320514(n+1)]` -/
def P7299064132658208977.Spec : Prop :=
  ∀ n, (P7299064132658208977.a n : ℤ) = A320515 (n + 1)

end A320515

/-! ## A320515.P1888898364938850156

`∩[A072697(n+1), A320514(n+1)]`
-/

namespace A320515.P1888898364938850156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072697 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320514 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320515.P1888898364938850156

namespace A320515

/-- `∩[A072697(n+1), A320514(n+1)]` -/
def P1888898364938850156.Spec : Prop :=
  ∀ n, (P1888898364938850156.a n : ℤ) = A320515 (n + 1)

end A320515

/-! ## A320515.P9657983536416594792

`∩[A144338(n+1), A320514(n+1)]`
-/

namespace A320515.P9657983536416594792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144338 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320514 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320515.P9657983536416594792

namespace A320515

/-- `∩[A144338(n+1), A320514(n+1)]` -/
def P9657983536416594792.Spec : Prop :=
  ∀ n, (P9657983536416594792.a n : ℤ) = A320515 (n + 1)

end A320515

/-! ## A320515.P16312547725531920232

`∩[A320514(n+1), A394256(n+1)]`
-/

namespace A320515.P16312547725531920232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320514 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394256 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320515.P16312547725531920232

namespace A320515

/-- `∩[A320514(n+1), A394256(n+1)]` -/
def P16312547725531920232.Spec : Prop :=
  ∀ n, (P16312547725531920232.a n : ℤ) = A320515 (n + 1)

end A320515

/-! ## A320515.P6491474596667300839

`∩[A002035(n+1), A320514(n+1)]`
-/

namespace A320515.P6491474596667300839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002035 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320514 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320515.P6491474596667300839

namespace A320515

/-- `∩[A002035(n+1), A320514(n+1)]` -/
def P6491474596667300839.Spec : Prop :=
  ∀ n, (P6491474596667300839.a n : ℤ) = A320515 (n + 1)

end A320515

/-! ## A320515.P2949377059627889033

`∩[A109423(n+1), A320514(n+1)]`
-/

namespace A320515.P2949377059627889033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109423 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320514 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320515.P2949377059627889033

namespace A320515

/-- `∩[A109423(n+1), A320514(n+1)]` -/
def P2949377059627889033.Spec : Prop :=
  ∀ n, (P2949377059627889033.a n : ℤ) = A320515 (n + 1)

end A320515

/-! ## A320515.P2480830157145731839

`filter[A320514(n+2), A297086(#)]`
-/

namespace A320515.P2480830157145731839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320514 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A297086 (f1 j).toNat = 1) n)

end

end A320515.P2480830157145731839

namespace A320515

/-- `filter[A320514(n+2), A297086(#)]` -/
def P2480830157145731839.Spec : Prop :=
  ∀ n, P2480830157145731839.a n = A320515 (n + 1)

end A320515

/-! ## A320515.P230205700003566683

`eq[A341702(n), A378550(n+1)]`
-/

namespace A320515.P230205700003566683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341702 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378550 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A320515.P230205700003566683

namespace A320515

/-- `eq[A341702(n), A378550(n+1)]` -/
def P230205700003566683.Spec : Prop :=
  ∀ n, (P230205700003566683.a n : ℤ) = A320515 (n + 1)

end A320515

/-!
# A320517: Prime k with sigma(sigma(sigma(k))) < 3*k + 1.

The programs for A320517, there is no canonical definition to state claims against.
-/

/-! ## A320517.P14550494000777890830

`∩[A256917(n+1), A320513(n+1)]`
-/

namespace A320517.P14550494000777890830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256917 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320513 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320517.P14550494000777890830

/-! ## A320517.P16271414753437525423

`∩[A320513(n+1), A128223(n)]`
-/

namespace A320517.P16271414753437525423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320513 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128223 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320517.P16271414753437525423

/-! ## A320517.P9756387516465320995

`∩[A320513(n+1), A047838(n+2)]`
-/

namespace A320517.P9756387516465320995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320513 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047838 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320517.P9756387516465320995

/-! ## A320517.P16997776784337114333

`∩[A171886(n+1), A320513(n+1)]`
-/

namespace A320517.P16997776784337114333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171886 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320513 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320517.P16997776784337114333

/-! ## A320517.P8195380820374357481

`∩[A188551(n+1), A320513(n+1)]`
-/

namespace A320517.P8195380820374357481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188551 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320513 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320517.P8195380820374357481

/-! ## A320517.P4585548435973025509

`∩[A320513(n+1), A374482(n+1)]`
-/

namespace A320517.P4585548435973025509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320513 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374482 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320517.P4585548435973025509

/-! ## A320517.P6032835900902407215

`p?[A320513(n+1)]`
-/

namespace A320517.P6032835900902407215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320513 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A320517.P6032835900902407215

/-! ## A320517.P1515560513688315115

`p?[record[A320513(A133310(n))]]`
-/

namespace A320517.P1515560513688315115
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320513 (A133310 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A320517.P1515560513688315115

/-! ## A320517.P7428212091149652401

`p?[record[A320513(A158416(n))]]`
-/

namespace A320517.P7428212091149652401
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320513 (A158416 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A320517.P7428212091149652401

/-! ## A320517.P11366116677275897536

`p?[record[A320513(A291769(n))]]`
-/

namespace A320517.P11366116677275897536
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320513 (A291769 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A320517.P11366116677275897536

/-!
# A320518: Zumkeller primes: k is prime and k + 1 is Zumkeller.

The programs for A320518, there is no canonical definition to state claims against.
-/

/-! ## A320518.P10518228269360649686

`p?[A246198(n+1)-1]`
-/

namespace A320518.P10518228269360649686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246198 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A320518.P10518228269360649686

/-! ## A320518.P7485874527275108840

`p?[A083207(n+1)-1]`
-/

namespace A320518.P7485874527275108840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083207 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A320518.P7485874527275108840

/-! ## A320518.P370541271513445225

`p?[A337399(n+1)]`
-/

namespace A320518.P370541271513445225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337399 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A320518.P370541271513445225

/-! ## A320518.P14656664448744050930

`filter[A337399(n+1), A010051(#)]`
-/

namespace A320518.P14656664448744050930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337399 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A320518.P14656664448744050930

/-! ## A320518.P17012695439095418200

`filter[A337399(n+1), A302777(#)]`
-/

namespace A320518.P17012695439095418200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337399 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A302777 (f1 j).toNat = 1) n)

end

end A320518.P17012695439095418200

/-! ## A320518.P2237318261720378218

`filter[A337399(n+1), A355937(#)]`
-/

namespace A320518.P2237318261720378218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337399 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355937 (f1 j).toNat = 1) n)

end

end A320518.P2237318261720378218

/-! ## A320518.P13558252489812464211

`∩[A000040(n+1), A337399(n+1)]`
-/

namespace A320518.P13558252489812464211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337399 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320518.P13558252489812464211

/-! ## A320518.P2951201945182625682

`∩[A000430(n+1), A337399(n+1)]`
-/

namespace A320518.P2951201945182625682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337399 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320518.P2951201945182625682

/-! ## A320518.P7959752771609650462

`∩[A006005(n+1), A337399(n+1)]`
-/

namespace A320518.P7959752771609650462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337399 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320518.P7959752771609650462

/-! ## A320518.P2365500991265705308

`∩[A008578(n+1), A337399(n+1)]`
-/

namespace A320518.P2365500991265705308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337399 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320518.P2365500991265705308

/-! ## A320518.P17433356631175134319

`∩[A009087(n+1), A337399(n+1)]`
-/

namespace A320518.P17433356631175134319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009087 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337399 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320518.P17433356631175134319

/-! ## A320518.P13454793238398320966

`∩[A033946(n+1), A337399(n+1)]`
-/

namespace A320518.P13454793238398320966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337399 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320518.P13454793238398320966

/-! ## A320518.P11504327317388147198

`∩[A045344(n+1), A337399(n+1)]`
-/

namespace A320518.P11504327317388147198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337399 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320518.P11504327317388147198

/-! ## A320518.P9188290550902081302

`∩[A046022(n+1), A337399(n+1)]`
-/

namespace A320518.P9188290550902081302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337399 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320518.P9188290550902081302

/-! ## A320518.P2209627442710998911

`∩[A050150(n+1), A337399(n+1)]`
-/

namespace A320518.P2209627442710998911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050150 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337399 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320518.P2209627442710998911

/-! ## A320518.P5551724303633327304

`∩[A050376(n+1), A337399(n+1)]`
-/

namespace A320518.P5551724303633327304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050376 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337399 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320518.P5551724303633327304

/-! ## A320518.P6076223883425035491

`∩[A062090(n+1), A337399(n+1)]`
-/

namespace A320518.P6076223883425035491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062090 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337399 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320518.P6076223883425035491

/-! ## A320518.P944680016747831190

`∩[A065091(n+1), A337399(n+1)]`
-/

namespace A320518.P944680016747831190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337399 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320518.P944680016747831190

/-! ## A320518.P10103315860513965148

`∩[A065396(n+1), A337399(n+1)]`
-/

namespace A320518.P10103315860513965148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065396 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337399 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320518.P10103315860513965148

/-! ## A320518.P3029694382745749863

`∩[A066050(n+1), A337399(n+1)]`
-/

namespace A320518.P3029694382745749863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066050 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337399 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320518.P3029694382745749863

/-!
# A320521: a(n) is the smallest even number k such that the symmetric representation of sigma(k) has n parts.

The programs for A320521, there is no canonical definition to state claims against.
-/

/-! ## A320521.P8928402103075463313

`A320537(∑[1+n])`
-/

namespace A320521.P8928402103075463313
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320537 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A320521.P8928402103075463313

/-! ## A320521.P6147135135853490844

`record[A320537(comp[∑[n-1]])]`
-/

namespace A320521.P6147135135853490844
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320537 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320521.P6147135135853490844

/-! ## A320521.P13302650643879635909

`record[A023531(n)*A320537(n+1)]`
-/

namespace A320521.P13302650643879635909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 n * A320537 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320521.P13302650643879635909

/-! ## A320521.P17111966463128304799

`record[A049310(n)*A320537(n+1)]`
-/

namespace A320521.P17111966463128304799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049310 n * A320537 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320521.P17111966463128304799

/-!
# A320522: Numbers k such that k^10 divides 10^k.

The programs for A320522, there is no canonical definition to state claims against.
-/

/-! ## A320522.P14262217047536588561

`record[A003592(n+4)%A051627(2*(n+1))]`
-/

namespace A320522.P14262217047536588561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003592 (n + 4)) (A051627 (2 * (n + 1)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320522.P14262217047536588561

/-! ## A320522.P9076152876892292751

`∩[A003592(n+1), A075775(n+1)]`
-/

namespace A320522.P9076152876892292751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003592 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075775 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320522.P9076152876892292751

/-! ## A320522.P10570141005642732705

`record[gcd(n, A011557(A059995(n)))]`
-/

namespace A320522.P10570141005642732705
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A011557 (A059995 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320522.P10570141005642732705

/-! ## A320522.P1933877497436866046

`record[gcd(A010785(n-dr(n))+1, n-1)]`
-/

namespace A320522.P1933877497436866046
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A010785 (n - SequenceMachineLib.digitalRoot (n : ℤ)) + 1) ((n : ℤ) - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320522.P1933877497436866046

/-! ## A320522.P7653783018769306439

`record[gcd(1-n, A011557(A179051(n)))]`
-/

namespace A320522.P7653783018769306439
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 - (n : ℤ)) (A011557 (A179051 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320522.P7653783018769306439

/-!
# A320524: Number of chiral pairs of a row of n colors using 6 or fewer colors.

The programs for A320524, the canonical program `A320524.P17637620607097104473` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A320524 has offset 1).

The definition of A320524 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A320524.P9011440849562782741

`(6^(n+1)-6^ceil((n+1)/2))/2`
-/

namespace A320524.P9011440849562782741
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((6 ^ (n + 1) : ℚ) - (6 : ℚ) ^ (⌈(n + 1 : ℚ) / 2⌉ : ℤ)) / 2

end

end A320524.P9011440849562782741

namespace A320524

/-- `(6^(n+1)-6^ceil((n+1)/2))/2` -/
def P9011440849562782741.Spec : Prop :=
  ∀ n, P9011440849562782741.a n = (A320524 (n + 1) : ℚ)

end A320524

/-! ## A320524.P17637620607097104473

`A000400(n+1)-A056308(n+1)`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A320524

/-- `A000400(n+1)-A056308(n+1)` -/
def P17637620607097104473.Spec : Prop :=
  ∀ n, P17637620607097104473.a n = A320524 (n + 1)

theorem P17637620607097104473.correct : P17637620607097104473.Spec := by
  intro n
  simp only [A320524, Nat.add_sub_cancel]

end A320524

/-! ## A320524.P7003277904196965843

`A056308(n+1)-A056452(n+1)`
-/

namespace A320524.P7003277904196965843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056308 (n + 1) - A056452 (n + 1)

end

end A320524.P7003277904196965843

namespace A320524

/-- `A056308(n+1)-A056452(n+1)` -/
def P7003277904196965843.Spec : Prop :=
  ∀ n, P7003277904196965843.a n = A320524 (n + 1)

end A320524

/-! ## A320524.P1105468782905227485

`record[Δ[A081341(A117910(n))]]`
-/

namespace A320524.P1105468782905227485
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081341 (A117910 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320524.P1105468782905227485

namespace A320524

/-- `record[Δ[A081341(A117910(n))]]` -/
def P1105468782905227485.Spec : Prop :=
  ∀ n, P1105468782905227485.a n = A320524 (n + 1)

end A320524

/-! ## A320524.P7877402723828063819

`A169604(n)-A169604(floor(n/2))`
-/

namespace A320524.P7877402723828063819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169604 n - A169604 ⌊(n : ℚ) / 2⌋.toNat

end

end A320524.P7877402723828063819

namespace A320524

/-- `A169604(n)-A169604(floor(n/2))` -/
def P7877402723828063819.Spec : Prop :=
  ∀ n, P7877402723828063819.a n = A320524 (n + 1)

end A320524

/-! ## A320524.P9423244248408512646

`A198796(n)-A198796(floor(n/2))`
-/

namespace A320524.P9423244248408512646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198796 n - A198796 ⌊(n : ℚ) / 2⌋.toNat

end

end A320524.P9423244248408512646

namespace A320524

/-- `A198796(n)-A198796(floor(n/2))` -/
def P9423244248408512646.Spec : Prop :=
  ∀ n, P9423244248408512646.a n = A320524 (n + 1)

end A320524

/-! ## A320524.P1681701738624283601

`A056488(2*n+1)-A056308(n+1)`
-/

namespace A320524.P1681701738624283601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056488 (2 * n + 1) - A056308 (n + 1)

end

end A320524.P1681701738624283601

namespace A320524

/-- `A056488(2*n+1)-A056308(n+1)` -/
def P1681701738624283601.Spec : Prop :=
  ∀ n, P1681701738624283601.a n = A320524 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1681701738624283601.correct : P1681701738624283601.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A320524] [A320524.P1681701738624283601.a, A320524.P17637620607097104473.a] [A000400, A000400.P10889281521385558416.a, A056308, A056308.P5326903351242616596.a, A056488, A056488.P15460708360106429628.a]

end A320524

/-! ## A320524.P17173904717239680813

`A166023(2*n+3)-A056308(n+1)`
-/

namespace A320524.P17173904717239680813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166023 (2 * n + 3) - A056308 (n + 1)

end

end A320524.P17173904717239680813

namespace A320524

/-- `A166023(2*n+3)-A056308(n+1)` -/
def P17173904717239680813.Spec : Prop :=
  ∀ n, P17173904717239680813.a n = A320524 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17173904717239680813.correct : P17173904717239680813.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A320524] [A320524.P17173904717239680813.a, A320524.P17637620607097104473.a] [A000400, A000400.P10889281521385558416.a, A056308, A056308.P5326903351242616596.a, A166023, A166023.P16099367301674105979.a]

end A320524

/-! ## A320524.P1693608884021691688

`A199318(n)-A199318(A004526(n))`
-/

namespace A320524.P1693608884021691688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199318 n - A199318 (A004526 n).toNat

end

end A320524.P1693608884021691688

namespace A320524

/-- `A199318(n)-A199318(A004526(n))` -/
def P1693608884021691688.Spec : Prop :=
  ∀ n, P1693608884021691688.a n = A320524 (n + 1)

end A320524

/-! ## A320524.P10557001780369567973

`A081341(n+1)-A081341(A004526(n)+1)`
-/

namespace A320524.P10557001780369567973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081341 (n + 1) - A081341 (A004526 n + 1).toNat

end

end A320524.P10557001780369567973

namespace A320524

/-- `A081341(n+1)-A081341(A004526(n)+1)` -/
def P10557001780369567973.Spec : Prop :=
  ∀ n, P10557001780369567973.a n = A320524 (n + 1)

end A320524

/-! ## A320524.P9239982345065947438

`A166027(2*(n+2))-A056308(n+1)`
-/

namespace A320524.P9239982345065947438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166027 (2 * (n + 2)) - A056308 (n + 1)

end

end A320524.P9239982345065947438

namespace A320524

/-- `A166027(2*(n+2))-A056308(n+1)` -/
def P9239982345065947438.Spec : Prop :=
  ∀ n, P9239982345065947438.a n = A320524 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9239982345065947438.correct : P9239982345065947438.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A320524] [A320524.P9239982345065947438.a, A320524.P17637620607097104473.a] [A000400, A000400.P10889281521385558416.a, A056308, A056308.P5326903351242616596.a, A166027, A166027.P6883810811267819966.a]

end A320524

/-!
# A320525: Triangle read by rows: T(n,k) = number of chiral pairs of color patterns (set partitions) in a row of length n using exactly k colors (subsets).

The programs for A320525, there is no canonical definition to state claims against.
-/

/-! ## A320525.P2413887068238353405

`A008277(C(row(n)+1, 2)+col(n)+1)-A284949(C(row(n)+1, 2)+col(n)+1)`
-/

namespace A320525.P2413887068238353405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008277 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + (SequenceMachineLib.triCol n + 1)) - A284949 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + (SequenceMachineLib.triCol n + 1))

end

end A320525.P2413887068238353405

/-! ## A320525.P9403971681972683926

`A284949(C(row(n)+1, 2)+col(n)+1)-A304972(C(row(n)+1, 2)+col(n)+1)`
-/

namespace A320525.P9403971681972683926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284949 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n + 1) - A304972 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n + 1)

end

end A320525.P9403971681972683926

/-! ## A320525.P17739912124349300554

`(A008277(C(row(n)+1, 2)+col(n)+1)-A304972(C(row(n)+1, 2)+col(n)+1))/2`
-/

namespace A320525.P17739912124349300554
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008277 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + (SequenceMachineLib.triCol n + 1)) - A304972 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + (SequenceMachineLib.triCol n + 1)) : ℚ) / 2

end

end A320525.P17739912124349300554

/-! ## A320525.P1277138832874301145

`A008277(n+1)-A284949(n+1)`
-/

namespace A320525.P1277138832874301145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008277 (n + 1) - A284949 (n + 1)

end

end A320525.P1277138832874301145

/-! ## A320525.P4404952438267645670

`A284949(n+1)-A304972(n+1)`
-/

namespace A320525.P4404952438267645670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284949 (n + 1) - A304972 (n + 1)

end

end A320525.P4404952438267645670

/-! ## A320525.P16048802035989845174

`(A008277(n+1)-A304972(n+1))/2`
-/

namespace A320525.P16048802035989845174
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008277 (n + 1) - A304972 (n + 1) : ℚ) / 2

end

end A320525.P16048802035989845174

/-! ## A320525.P1081829673258256797

`A008278(A038722(n+1))-A284949(n+1)`
-/

namespace A320525.P1081829673258256797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008278 (A038722 (n + 1)).toNat - A284949 (n + 1)

end

end A320525.P1081829673258256797

/-! ## A320525.P1904074158871407657

`A048993(A014132(n+1))-A284949(n+1)`
-/

namespace A320525.P1904074158871407657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048993 (A014132 (n + 1)).toNat - A284949 (n + 1)

end

end A320525.P1904074158871407657

/-! ## A320525.P9085900755508927978

`A136011(A056537(n+1))-A284949(n+1)`
-/

namespace A320525.P9085900755508927978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136011 (A056537 (n + 1)).toNat - A284949 (n + 1)

end

end A320525.P9085900755508927978

/-! ## A320525.P818785680356091143

`gcd(A075502(n+1), A075504(n+1))-A284949(n+1)`
-/

namespace A320525.P818785680356091143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A075502 (n + 1)) (A075504 (n + 1)) : ℤ) - A284949 (n + 1)

end

end A320525.P818785680356091143

/-!
# A320526: a(n) is the number of chiral pairs of color patterns (set partitions) in a row of length n using exactly 3 colors (subsets).

The programs for A320526, the canonical program `A320526.P9336775028650900254` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A320526 has offset 1).

The definition of A320526 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A320526.P9336775028650900254

`A000392(n+1)-A056327(n+1)`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A320526

/-- `A000392(n+1)-A056327(n+1)` -/
def P9336775028650900254.Spec : Prop :=
  ∀ n, P9336775028650900254.a n = A320526 (n + 1)

theorem P9336775028650900254.correct : P9336775028650900254.Spec := by
  intro n
  simp only [A320526, Nat.add_sub_cancel]

end A320526

/-! ## A320526.P2279586432677531032

`A056327(n+1)-A304973(n+1)`
-/

namespace A320526.P2279586432677531032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056327 (n + 1) - A304973 (n + 1)

end

end A320526.P2279586432677531032

namespace A320526

/-- `A056327(n+1)-A304973(n+1)` -/
def P2279586432677531032.Spec : Prop :=
  ∀ n, P2279586432677531032.a n = A320526 (n + 1)

end A320526

/-! ## A320526.P10619848895755948465

`(A000392(n+1)-A304973(n+1))/2`
-/

namespace A320526.P10619848895755948465
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000392 (n + 1) - A304973 (n + 1) : ℚ) / 2

end

end A320526.P10619848895755948465

namespace A320526

/-- `(A000392(n+1)-A304973(n+1))/2` -/
def P10619848895755948465.Spec : Prop :=
  ∀ n, P10619848895755948465.a n = (A320526 (n + 1) : ℚ)

end A320526

/-! ## A320526.P10342045572734725213

`A056509(2*n+1)-A056327(n+1)`
-/

namespace A320526.P10342045572734725213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056509 (2 * n + 1) - A056327 (n + 1)

end

end A320526.P10342045572734725213

namespace A320526

/-- `A056509(2*n+1)-A056327(n+1)` -/
def P10342045572734725213.Spec : Prop :=
  ∀ n, P10342045572734725213.a n = A320526 (n + 1)

end A320526

/-! ## A320526.P4109956962013824624

`A003462(n)-(A056327(n+1)+A000225(n))`
-/

namespace A320526.P4109956962013824624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 n - (A056327 (n + 1) + A000225 n)

end

end A320526.P4109956962013824624

namespace A320526

/-- `A003462(n)-(A056327(n+1)+A000225(n))` -/
def P4109956962013824624.Spec : Prop :=
  ∀ n, P4109956962013824624.a n = A320526 (n + 1)

end A320526

/-! ## A320526.P4834629905079006719

`A320525(∑[n]+3)`
-/

namespace A320526.P4834629905079006719
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320525 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A320526.P4834629905079006719

namespace A320526

/-- `A320525(∑[n]+3)` -/
def P4834629905079006719.Spec : Prop :=
  ∀ n, P4834629905079006719.a n = A320526 (n + 1)

end A320526

/-!
# A320527: Number of chiral pairs of color patterns (set partitions) in a row of length n using exactly 4 colors (subsets).

The programs for A320527, the canonical program `A320527.P1973516301187565761` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A320527 has offset 1).

The definition of A320527 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A304974, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A320527.P1973516301187565761

`A056328(n+1)-A304974(n+1)`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A320527

/-- `A056328(n+1)-A304974(n+1)` -/
def P1973516301187565761.Spec : Prop :=
  ∀ n, P1973516301187565761.a n = A320527 (n + 1)

theorem P1973516301187565761.correct : P1973516301187565761.Spec := by
  intro n
  simp only [A320527, Nat.add_sub_cancel]

end A320527

/-! ## A320527.P18172009389262273101

`A320934(1+n)-∑[A167993(n)]`
-/

namespace A320527.P18172009389262273101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167993 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320934 (1 + n) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A320527.P18172009389262273101

namespace A320527

/-- `A320934(1+n)-∑[A167993(n)]` -/
def P18172009389262273101.Spec : Prop :=
  ∀ n, P18172009389262273101.a n = A320527 (n + 1)

end A320527

/-! ## A320527.P6864532963935049339

`A320525(A077169(n+1)-1)`
-/

namespace A320527.P6864532963935049339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320525 (A077169 (n + 1) - 1).toNat

end

end A320527.P6864532963935049339

namespace A320527

/-- `A320525(A077169(n+1)-1)` -/
def P6864532963935049339.Spec : Prop :=
  ∀ n, P6864532963935049339.a n = A320527 (n + 1)

end A320527

/-!
# A320528: Number of chiral pairs of color patterns (set partitions) in a row of length n using exactly 5 colors (subsets).

The programs for A320528, the canonical program `A320528.P16363146703979691685` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A320528 has offset 1).

The definition of A320528 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A304975, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A320528.P16363146703979691685

`A056329(n+1)-A304975(n+1)`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A320528

/-- `A056329(n+1)-A304975(n+1)` -/
def P16363146703979691685.Spec : Prop :=
  ∀ n, P16363146703979691685.a n = A320528 (n + 1)

theorem P16363146703979691685.correct : P16363146703979691685.Spec := by
  intro n
  simp only [A320528, Nat.add_sub_cancel]

end A320528

/-! ## A320528.P13545064823437544846

`A320935(1+n)-A320934(n+1)`
-/

namespace A320528.P13545064823437544846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320935 (1 + n) - A320934 (n + 1)

end

end A320528.P13545064823437544846

namespace A320528

/-- `A320935(1+n)-A320934(n+1)` -/
def P13545064823437544846.Spec : Prop :=
  ∀ n, P13545064823437544846.a n = A320528 (n + 1)

end A320528

/-! ## A320528.P14304579142791337412

`A320525(A077169(n+1))`
-/

namespace A320528.P14304579142791337412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320525 (A077169 (n + 1)).toNat

end

end A320528.P14304579142791337412

namespace A320528

/-- `A320525(A077169(n+1))` -/
def P14304579142791337412.Spec : Prop :=
  ∀ n, P14304579142791337412.a n = A320528 (n + 1)

end A320528

/-!
# A320529: Number of chiral pairs of color patterns (set partitions) in a row of length n using exactly 6 colors (subsets).

The programs for A320529, the canonical program `A320529.P15127051391972276130` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A320529 has offset 1).

The definition of A320529 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A304976, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A320529.P15127051391972276130

`A056330(n+1)-A304976(n+1)`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A320529

/-- `A056330(n+1)-A304976(n+1)` -/
def P15127051391972276130.Spec : Prop :=
  ∀ n, P15127051391972276130.a n = A320529 (n + 1)

theorem P15127051391972276130.correct : P15127051391972276130.Spec := by
  intro n
  simp only [A320529, Nat.add_sub_cancel]

end A320529

/-! ## A320529.P5074859188154254888

`A320936(n+1)-A320935(n+1)`
-/

namespace A320529.P5074859188154254888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320936 (n + 1) - A320935 (n + 1)

end

end A320529.P5074859188154254888

namespace A320529

/-- `A320936(n+1)-A320935(n+1)` -/
def P5074859188154254888.Spec : Prop :=
  ∀ n, P5074859188154254888.a n = A320529 (n + 1)

end A320529

/-! ## A320529.P2957301949159037973

`A056475(2*(n+1))-A056330(n+1)`
-/

namespace A320529.P2957301949159037973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056475 (2 * (n + 1)) - A056330 (n + 1)

end

end A320529.P2957301949159037973

namespace A320529

/-- `A056475(2*(n+1))-A056330(n+1)` -/
def P2957301949159037973.Spec : Prop :=
  ∀ n, P2957301949159037973.a n = A320529 (n + 1)

end A320529

/-! ## A320529.P4493513206013837688

`A056512(2*n+1)-A056330(n+1)`
-/

namespace A320529.P4493513206013837688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056512 (2 * n + 1) - A056330 (n + 1)

end

end A320529.P4493513206013837688

namespace A320529

/-- `A056512(2*n+1)-A056330(n+1)` -/
def P4493513206013837688.Spec : Prop :=
  ∀ n, P4493513206013837688.a n = A320529 (n + 1)

end A320529

/-! ## A320529.P12864511135150458536

`A320936(n+1)-(A056324(n+1)-A305751(n+1))`
-/

namespace A320529.P12864511135150458536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320936 (n + 1) - (A056324 (n + 1) - A305751 (n + 1))

end

end A320529.P12864511135150458536

namespace A320529

/-- `A320936(n+1)-(A056324(n+1)-A305751(n+1))` -/
def P12864511135150458536.Spec : Prop :=
  ∀ n, P12864511135150458536.a n = A320529 (n + 1)

end A320529

/-! ## A320529.P13735079527760068213

`A320525(A184218(n+1)+7)`
-/

namespace A320529.P13735079527760068213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320525 (A184218 (n + 1) + 7).toNat

end

end A320529.P13735079527760068213

namespace A320529

/-- `A320525(A184218(n+1)+7)` -/
def P13735079527760068213.Spec : Prop :=
  ∀ n, P13735079527760068213.a n = A320529 (n + 1)

end A320529

/-!
# A320530: T(n,k) = k^n + k^(n - 2)*n*(n - 1)*(k*(k - 1) + 1)/2 for 0 < k <= n and T(n,0) = A154272(n+1), square array read by antidiagonals upwards.

The programs for A320530, there is no canonical definition to state claims against.
-/

/-! ## A320530.P513649002209545482

`A075172(lcm(A316674(n), A331277(n)))`
-/

namespace A320530.P513649002209545482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075172 (Int.lcm (A316674 n) (A331277 n))

end

end A320530.P513649002209545482

/-! ## A320530.P13455913508998770146

`A117707(A090981(n))-A008624(A129687(n))`
-/

namespace A320530.P13455913508998770146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117707 (A090981 n).toNat - A008624 (A129687 n).toNat

end

end A320530.P13455913508998770146

/-! ## A320530.P13386779529347995717

`A005811(A084938(n)^∑{p}[A056239(n+1), #])`
-/

namespace A320530.P13386779529347995717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005811 (A084938 n ^ (∑ p ∈ Nat.primeFactors (f1 n).natAbs, p)).toNat

end

end A320530.P13386779529347995717

/-!
# A320531: T(n,k) = n*k^(n - 1), k > 0, with T(n,0) = A063524(n), square array read by antidiagonals upwards.

The programs for A320531, the canonical program `A320531.P5647903169487094477` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A320531 has offset 0).

The definition of A320531 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4772 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A320531.P10238394558554338374

`(C(comp[∑[n]]-n, 2)-(n+1))*A004248(A083920(n))`
-/

namespace A320531.P10238394558554338374
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n + 1 : ℤ)) * A004248 (A083920 n).toNat

end

end A320531.P10238394558554338374

namespace A320531

/-- `(C(comp[∑[n]]-n, 2)-(n+1))*A004248(A083920(n))` -/
def P10238394558554338374.Spec : Prop :=
  ∀ n, P10238394558554338374.a n = A320531 n

end A320531

/-! ## A320531.P5647903169487094477

`A004248(A083920(n))*A025581(n)`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A320531

/-- `A004248(A083920(n))*A025581(n)` -/
def P5647903169487094477.Spec : Prop :=
  ∀ n, P5647903169487094477.a n = A320531 n

theorem P5647903169487094477.correct : P5647903169487094477.Spec := by
  intro n
  simp only [A320531]

end A320531

/-! ## A320531.P2303765325040060823

`A003992(A056943(1+n))*A025581(n)`
-/

namespace A320531.P2303765325040060823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003992 (A056943 (1 + n)).toNat * A025581 n

end

end A320531.P2303765325040060823

namespace A320531

/-- `A003992(A056943(1+n))*A025581(n)` -/
def P2303765325040060823.Spec : Prop :=
  ∀ n, P2303765325040060823.a n = A320531 n

end A320531

/-! ## A320531.P13780620212192125280

`A004248(∑[1-A010054(n)])*A025581(n)`
-/

namespace A320531.P13780620212192125280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A010054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004248 (∑ j ∈ Finset.range (n + 1), f1 j).toNat * A025581 n

end

end A320531.P13780620212192125280

namespace A320531

/-- `A004248(∑[1-A010054(n)])*A025581(n)` -/
def P13780620212192125280.Spec : Prop :=
  ∀ n, P13780620212192125280.a n = A320531 n

end A320531

/-! ## A320531.P8421336050976128267

`A002262(n)^A025581(n+1)*A025581(n)`
-/

namespace A320531.P8421336050976128267
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002262 n : ℚ) ^ (A025581 (n + 1) : ℤ) * (A025581 n : ℚ)

end

end A320531.P8421336050976128267

namespace A320531

/-- `A002262(n)^A025581(n+1)*A025581(n)` -/
def P8421336050976128267.Spec : Prop :=
  ∀ n, P8421336050976128267.a n = (A320531 n : ℚ)

end A320531

/-! ## A320531.P13048569324684197685

`A001222(A130321(n))*A004248(A083920(n))`
-/

namespace A320531.P13048569324684197685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A130321 n).toNat * A004248 (A083920 n).toNat

end

end A320531.P13048569324684197685

namespace A320531

/-- `A001222(A130321(n))*A004248(A083920(n))` -/
def P13048569324684197685.Spec : Prop :=
  ∀ n, P13048569324684197685.a n = A320531 n

end A320531

/-! ## A320531.P16794585914008886803

`A001222(A130321(n))*A003992(A056943(n+1))`
-/

namespace A320531.P16794585914008886803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A130321 n).toNat * A003992 (A056943 (n + 1)).toNat

end

end A320531.P16794585914008886803

namespace A320531

/-- `A001222(A130321(n))*A003992(A056943(n+1))` -/
def P16794585914008886803.Spec : Prop :=
  ∀ n, P16794585914008886803.a n = A320531 n

end A320531

/-!
# A320532: MM-numbers of labeled hypergraphs with multiset edges and no singletons spanning an initial interval of positive integers.

The programs for A320532, the canonical program `A320532.P3844940927952609749` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A320532 has offset 1).

The definition of A320532 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7700 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A320532.P3844940927952609749

`record[∏{p}[A320533(n+1), #]]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A320532

/-- `record[∏{p}[A320533(n+1), #]]` -/
def P3844940927952609749.Spec : Prop :=
  ∀ n, (P3844940927952609749.a n : ℤ) = A320532 (n + 1)

theorem P3844940927952609749.correct : P3844940927952609749.Spec := by
  intro n
  simp only [A320532, Nat.add_sub_cancel]

end A320532

/-! ## A320532.P14363575679250238505

`record[A007913(A320533(n+1))]`
-/

namespace A320532.P14363575679250238505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A320533 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320532.P14363575679250238505

namespace A320532

/-- `record[A007913(A320533(n+1))]` -/
def P14363575679250238505.Spec : Prop :=
  ∀ n, P14363575679250238505.a n = A320532 (n + 1)

end A320532

/-! ## A320532.P15927093139907804179

`filter[A320533(n+1), A008966(#)]`
-/

namespace A320532.P15927093139907804179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320533 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A320532.P15927093139907804179

namespace A320532

/-- `filter[A320533(n+1), A008966(#)]` -/
def P15927093139907804179.Spec : Prop :=
  ∀ n, P15927093139907804179.a n = A320532 (n + 1)

end A320532

/-! ## A320532.P5115254551431926711

`filter[A320533(n+1), A359377(#)]`
-/

namespace A320532.P5115254551431926711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320533 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359377 (f1 j).toNat = 1) n)

end

end A320532.P5115254551431926711

namespace A320532

/-- `filter[A320533(n+1), A359377(#)]` -/
def P5115254551431926711.Spec : Prop :=
  ∀ n, P5115254551431926711.a n = A320532 (n + 1)

end A320532

/-! ## A320532.P12779755630852933492

`filter[A320533(n+1), A359590(#)]`
-/

namespace A320532.P12779755630852933492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320533 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359590 (f1 j).toNat = 1) n)

end

end A320532.P12779755630852933492

namespace A320532

/-- `filter[A320533(n+1), A359590(#)]` -/
def P12779755630852933492.Spec : Prop :=
  ∀ n, P12779755630852933492.a n = A320532 (n + 1)

end A320532

/-! ## A320532.P6963721249317336941

`filter[A320533(n+1), A359592(#)]`
-/

namespace A320532.P6963721249317336941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320533 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359592 (f1 j).toNat = 1) n)

end

end A320532.P6963721249317336941

namespace A320532

/-- `filter[A320533(n+1), A359592(#)]` -/
def P6963721249317336941.Spec : Prop :=
  ∀ n, P6963721249317336941.a n = A320532 (n + 1)

end A320532

/-! ## A320532.P12658626544243212649

`filter[A320533(n+1), A359834(#)]`
-/

namespace A320532.P12658626544243212649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320533 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359834 (f1 j).toNat = 1) n)

end

end A320532.P12658626544243212649

namespace A320532

/-- `filter[A320533(n+1), A359834(#)]` -/
def P12658626544243212649.Spec : Prop :=
  ∀ n, P12658626544243212649.a n = A320532 (n + 1)

end A320532

/-! ## A320532.P2591125044048634666

`filter[A320533(n+1), A373154(#)]`
-/

namespace A320532.P2591125044048634666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320533 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373154 (f1 j).toNat = 1) n)

end

end A320532.P2591125044048634666

namespace A320532

/-- `filter[A320533(n+1), A373154(#)]` -/
def P2591125044048634666.Spec : Prop :=
  ∀ n, P2591125044048634666.a n = A320532 (n + 1)

end A320532

/-! ## A320532.P8483728090957295009

`∩[A005117(n+1), A320533(n+1)]`
-/

namespace A320532.P8483728090957295009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320533 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320532.P8483728090957295009

namespace A320532

/-- `∩[A005117(n+1), A320533(n+1)]` -/
def P8483728090957295009.Spec : Prop :=
  ∀ n, (P8483728090957295009.a n : ℤ) = A320532 (n + 1)

end A320532

/-! ## A320532.P1783450715354582184

`filter[A320533(n+1), A323154(#)]`
-/

namespace A320532.P1783450715354582184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320533 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323154 (f1 j).toNat = 1) n)

end

end A320532.P1783450715354582184

namespace A320532

/-- `filter[A320533(n+1), A323154(#)]` -/
def P1783450715354582184.Spec : Prop :=
  ∀ n, P1783450715354582184.a n = A320532 (n + 1)

end A320532

/-! ## A320532.P5586087736760552326

`filter[A320533(n+1), A323239(#)]`
-/

namespace A320532.P5586087736760552326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320533 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323239 (f1 j).toNat = 1) n)

end

end A320532.P5586087736760552326

namespace A320532

/-- `filter[A320533(n+1), A323239(#)]` -/
def P5586087736760552326.Spec : Prop :=
  ∀ n, P5586087736760552326.a n = A320532 (n + 1)

end A320532

/-! ## A320532.P13526894458080822810

`filter[A320533(n+1), A353559(#)]`
-/

namespace A320532.P13526894458080822810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320533 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353559 (f1 j).toNat = 1) n)

end

end A320532.P13526894458080822810

namespace A320532

/-- `filter[A320533(n+1), A353559(#)]` -/
def P13526894458080822810.Spec : Prop :=
  ∀ n, P13526894458080822810.a n = A320532 (n + 1)

end A320532

/-! ## A320532.P14829293153574387417

`filter[A320533(n+1), A353627(#)]`
-/

namespace A320532.P14829293153574387417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320533 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353627 (f1 j).toNat = 1) n)

end

end A320532.P14829293153574387417

namespace A320532

/-- `filter[A320533(n+1), A353627(#)]` -/
def P14829293153574387417.Spec : Prop :=
  ∀ n, P14829293153574387417.a n = A320532 (n + 1)

end A320532

/-! ## A320532.P6953747720031751996

`filter[A320533(n+1), A364250(#)]`
-/

namespace A320532.P6953747720031751996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320533 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A364250 (f1 j).toNat = 1) n)

end

end A320532.P6953747720031751996

namespace A320532

/-- `filter[A320533(n+1), A364250(#)]` -/
def P6953747720031751996.Spec : Prop :=
  ∀ n, P6953747720031751996.a n = A320532 (n + 1)

end A320532

/-! ## A320532.P13541228148771001065

`filter[A320533(n+1), A401714(#)]`
-/

namespace A320532.P13541228148771001065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320533 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A401714 (f1 j).toNat = 1) n)

end

end A320532.P13541228148771001065

namespace A320532

/-- `filter[A320533(n+1), A401714(#)]` -/
def P13541228148771001065.Spec : Prop :=
  ∀ n, P13541228148771001065.a n = A320532 (n + 1)

end A320532

/-! ## A320532.P27241385142075743

`filter[A320533(n+1), A401715(#)]`
-/

namespace A320532.P27241385142075743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320533 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A401715 (f1 j).toNat = 1) n)

end

end A320532.P27241385142075743

namespace A320532

/-- `filter[A320533(n+1), A401715(#)]` -/
def P27241385142075743.Spec : Prop :=
  ∀ n, P27241385142075743.a n = A320532 (n + 1)

end A320532

/-! ## A320532.P11603973037506898272

`filter[A320533(n+1), A402591(#)]`
-/

namespace A320532.P11603973037506898272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320533 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402591 (f1 j).toNat = 1) n)

end

end A320532.P11603973037506898272

namespace A320532

/-- `filter[A320533(n+1), A402591(#)]` -/
def P11603973037506898272.Spec : Prop :=
  ∀ n, P11603973037506898272.a n = A320532 (n + 1)

end A320532

/-! ## A320532.P14379549367920872580

`∩[A320533(n+1), A340105(n+1)]`
-/

namespace A320532.P14379549367920872580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320533 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340105 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320532.P14379549367920872580

namespace A320532

/-- `∩[A320533(n+1), A340105(n+1)]` -/
def P14379549367920872580.Spec : Prop :=
  ∀ n, (P14379549367920872580.a n : ℤ) = A320532 (n + 1)

end A320532

/-! ## A320532.P10932201636834175280

`∩[A320634(n+1), A340105(n+1)]`
-/

namespace A320532.P10932201636834175280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320634 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340105 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320532.P10932201636834175280

namespace A320532

/-- `∩[A320634(n+1), A340105(n+1)]` -/
def P10932201636834175280.Spec : Prop :=
  ∀ n, (P10932201636834175280.a n : ℤ) = A320532 (n + 1)

end A320532

/-! ## A320532.P16702428668006221560

`∩[A320456(n+1), A340105(n+1)]`
-/

namespace A320532.P16702428668006221560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320456 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340105 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320532.P16702428668006221560

namespace A320532

/-- `∩[A320456(n+1), A340105(n+1)]` -/
def P16702428668006221560.Spec : Prop :=
  ∀ n, (P16702428668006221560.a n : ℤ) = A320532 (n + 1)

end A320532

/-!
# A320533: MM-numbers of labeled multi-hypergraphs with multiset edges and no singletons spanning an initial interval of positive integers.

The programs for A320533, the canonical program `A320533.P9319171312117183985` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A320533 has offset 1).

The definition of A320533 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1124 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A320533.P9319171312117183985

`∩[A320456(n+1), A320629(n+1)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A320533

/-- `∩[A320456(n+1), A320629(n+1)]` -/
def P9319171312117183985.Spec : Prop :=
  ∀ n, (P9319171312117183985.a n : ℤ) = A320533 (n + 1)

theorem P9319171312117183985.correct : P9319171312117183985.Spec := by
  intro n
  simp only [A320533, Nat.add_sub_cancel]

end A320533

/-! ## A320533.P6491092949768826005

`∩[A320629(n+1), A320634(n+1)]`
-/

namespace A320533.P6491092949768826005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320629 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320634 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320533.P6491092949768826005

namespace A320533

/-- `∩[A320629(n+1), A320634(n+1)]` -/
def P6491092949768826005.Spec : Prop :=
  ∀ n, (P6491092949768826005.a n : ℤ) = A320533 (n + 1)

end A320533

/-! ## A320533.P15911669873759875827

`∩[A320628(n+1), A320634(n+1)]`
-/

namespace A320533.P15911669873759875827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320628 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320634 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320533.P15911669873759875827

namespace A320533

/-- `∩[A320628(n+1), A320634(n+1)]` -/
def P15911669873759875827.Spec : Prop :=
  ∀ n, (P15911669873759875827.a n : ℤ) = A320533 (n + 1)

end A320533

/-! ## A320533.P1876566990209651744

`record[A360329(A320634(n+1))]`
-/

namespace A320533.P1876566990209651744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360329 (A320634 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320533.P1876566990209651744

namespace A320533

/-- `record[A360329(A320634(n+1))]` -/
def P1876566990209651744.Spec : Prop :=
  ∀ n, P1876566990209651744.a n = A320533 (n + 1)

end A320533

/-!
# A320534: a(n) = ((1 + sqrt(4*n^2 + 1))^n + (1 - sqrt(4*n^2 + 1))^n)/2^n.

The programs for A320534, the canonical program `A320534.P6666006208391968301` is in `Seq.B000.C046`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A320534 has offset 0).

The definition of A320534 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A320534.P3833331058078873444

`2^(1-n)*∑{#}[floor(n/2), C(n, 2*#)*(4*n²+1)^#]`
-/

namespace A320534.P3833331058078873444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (1 - (n : ℤ) : ℤ) * ((∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose n (2 * k) * (4 * n ^ 2 + 1) ^ k : ℕ) : ℚ)

end

end A320534.P3833331058078873444

namespace A320534

/-- `2^(1-n)*∑{#}[floor(n/2), C(n, 2*#)*(4*n²+1)^#]` -/
def P3833331058078873444.Spec : Prop :=
  ∀ n, P3833331058078873444.a n = (A320534 n : ℚ)

end A320534

/-! ## A320534.P6666006208391968301

`((1+sqrt(4*n²+1))^n+(1-sqrt(4*n²+1))^n)/2^n`

The canonical program, it is in `Seq.B000.C046`.
-/

namespace A320534

/-- `((1+sqrt(4*n²+1))^n+(1-sqrt(4*n²+1))^n)/2^n` -/
def P6666006208391968301.Spec : Prop :=
  ∀ n, P6666006208391968301.a n = (A320534 n : ℝ)

end A320534

/-!
# A320535: Number of solutions to (x+1)^p - x^p == 1 (mod p^2) in the range 1 <= x <= p - 2, p = prime(n).

The programs for A320535, there is no canonical definition to state claims against.
-/

/-! ## A320535.P2035511416461170484

`A036690(n+1)%A135399(A283666(n+1))`
-/

namespace A320535.P2035511416461170484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A036690 (n + 1)) (A135399 (A283666 (n + 1)).toNat)

end

end A320535.P2035511416461170484

/-! ## A320535.P6606791117055359481

`val(∏[(6*n+1)^4], p?[round(8*n/7)]²)`
-/

namespace A320535.P6606791117055359481
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (6 * n + 1) ^ 4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (∏ j ∈ Finset.range (n + 1), f1 j) (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) ^ 2).toNat

end

end A320535.P6606791117055359481

/-! ## A320535.P13608030011059237556

`2%p?[A216817(n)]`
-/

namespace A320535.P13608030011059237556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216817 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 2 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A320535.P13608030011059237556

/-! ## A320535.P13958728837138233006

`and(2, col(A118098(n+1)))`
-/

namespace A320535.P13958728837138233006
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 2 (SequenceMachineLib.triCol (A118098 (n + 1)).toNat)

end

end A320535.P13958728837138233006

/-! ## A320535.P5165140692298329770

`and(2, A396187(ceil(2^(n-1))))`
-/

namespace A320535.P5165140692298329770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 (A396187 ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉.toNat)

end

end A320535.P5165140692298329770

/-!
# A320536: a(n) is the least cardinal of a partition of {1..n} into simple paths of its divisorial graph.

The programs for A320536, there is no canonical definition to state claims against.
-/

/-! ## A320536.P14081845979138617324

`A185284(A151799(n+3))+A008679(2*(n+2))`
-/

namespace A320536.P14081845979138617324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 (A151799 (n + 3)).toNat + A008679 (2 * (n + 2))

end

end A320536.P14081845979138617324

/-! ## A320536.P14165422870653517426

`∑[A115360(A031285(n)+1)]`
-/

namespace A320536.P14165422870653517426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115360 (A031285 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A320536.P14165422870653517426

/-! ## A320536.P14291488196525722520

`A103221(lt[A111332(n), 2^n-2])`
-/

namespace A320536.P14291488196525722520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111332 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103221 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A320536.P14291488196525722520

/-! ## A320536.P17605059550257345511

`or(A008615(n+4), A037011(A085030(3*n+5)!))`
-/

namespace A320536.P17605059550257345511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A008615 (n + 4)) (A037011 (Nat.factorial (A085030 (3 * n + 5)).toNat))

end

end A320536.P17605059550257345511

/-! ## A320536.P13239448821752278130

`A294893(A358033(n+1))`
-/

namespace A320536.P13239448821752278130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294893 (A358033 (n + 1)).toNat

end

end A320536.P13239448821752278130

/-!
# A320539: (1/2) * number of ways to select 3 distinct collinear points from a rectangle of grid points with side lengths j and k, written as triangle T(j,k), j<=k.

The programs for A320539, there is no canonical definition to state claims against.
-/

/-! ## A320539.P17718334692935447949

`A004526(A334704(comp[∑[n]]+1))`
-/

namespace A320539.P17718334692935447949
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A334704 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1)).toNat

end

end A320539.P17718334692935447949

/-!
# A320540: (1/4) * number of ways to select 3 distinct collinear points from a square of grid points with side length n.

The programs for A320540, there is no canonical definition to state claims against.
-/

/-! ## A320540.P8078369557661620719

`A000938(2+n)/4`
-/

namespace A320540.P8078369557661620719
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000938 (2 + n) : ℚ) / 4

end

end A320540.P8078369557661620719

/-! ## A320540.P14948524505590912746

`record[A000938(A133310(n))/4]`
-/

namespace A320540.P14948524505590912746
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000938 (A133310 n).toNat : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320540.P14948524505590912746

/-! ## A320540.P14164783378344544102

`record[A000938(A193592(n))/4]`
-/

namespace A320540.P14164783378344544102
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000938 (A193592 n).toNat : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320540.P14164783378344544102

/-! ## A320540.P7719141272538837003

`record[A000938(A080513(n)-A101402(n))/4]`
-/

namespace A320540.P7719141272538837003
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000938 (A080513 n - A101402 n).toNat : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320540.P7719141272538837003

/-! ## A320540.P17185677138624942452

`record[A000938(A137734(n))/4]`
-/

namespace A320540.P17185677138624942452
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000938 (A137734 n).toNat : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320540.P17185677138624942452

/-!
# A320541: Triangle read by rows: T(n,k) (1<=k<=n) = Sum_{i=1..n, j=1..k, gcd(i,j)=1} (n+1-i)*(k+1-j).

The programs for A320541, there is no canonical definition to state claims against.
-/

/-! ## A320541.P2677735716350884591

`(A332371(n+2)-A154681(n+1))/2+1`
-/

namespace A320541.P2677735716350884591
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A332371 (n + 2) - A154681 (n + 1) : ℚ) / 2 + 1

end

end A320541.P2677735716350884591

/-! ## A320541.P4067327576745707147

`A008619(A332371(n+2)-A154681(n+1))`
-/

namespace A320541.P4067327576745707147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A332371 (n + 2) - A154681 (n + 1)).toNat

end

end A320541.P4067327576745707147

/-! ## A320541.P8095785052605743098

`A028242(A332371(n+2)-A154681(n+1))`
-/

namespace A320541.P8095785052605743098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (A332371 (n + 2) - A154681 (n + 1)).toNat

end

end A320541.P8095785052605743098

/-! ## A320541.P8418815003183539767

`A052938(A332371(n+2)-A154681(n+1))`
-/

namespace A320541.P8418815003183539767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052938 (A332371 (n + 2) - A154681 (n + 1)).toNat

end

end A320541.P8418815003183539767

/-! ## A320541.P5796083975458858443

`A114999(A245300(n)+1)`
-/

namespace A320541.P5796083975458858443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114999 (A245300 n + 1).toNat

end

end A320541.P5796083975458858443

/-!
# A320544: (1/8) * number of ways to select 3 distinct points forming a triangle of unsigned area = 1 from a square of grid points with side length n.

The programs for A320544, there is no canonical definition to state claims against.
-/

/-! ## A320544.P531160069758466763

`A320543(∑[n+1])/4`
-/

namespace A320544.P531160069758466763
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A320543 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / 4

end

end A320544.P531160069758466763

/-! ## A320544.P3731378404405610528

`record[A110962(A320543(n+1))]`
-/

namespace A320544.P3731378404405610528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110962 (A320543 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320544.P3731378404405610528

/-! ## A320544.P17756347461076236479

`A002265(A320543(C(n+2, 2)))`
-/

namespace A320544.P17756347461076236479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A320543 (Nat.choose (n + 2) 2)).toNat

end

end A320544.P17756347461076236479

/-!
# A320545: Number of partitions of n into parts of exactly three sorts which are introduced in ascending order such that sorts of adjacent parts are different.

The programs for A320545, there is no canonical definition to state claims against.
-/

/-! ## A320545.P3483293597408411781

`A262445(n+3)/6`
-/

namespace A320545.P3483293597408411781
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A262445 (n + 3) : ℚ) / 6

end

end A320545.P3483293597408411781

/-! ## A320545.P10827768323935181745

`A262495(A167614(n+2))`
-/

namespace A320545.P10827768323935181745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262495 (A167614 (n + 2)).toNat

end

end A320545.P10827768323935181745

/-! ## A320545.P12667762655483416093

`record[A262495(∑[A233583(n+1)])]`
-/

namespace A320545.P12667762655483416093
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262495 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320545.P12667762655483416093

/-! ## A320545.P3757925376174225493

`record[A262495(A145018(n+2)-1)]`
-/

namespace A320545.P3757925376174225493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262495 (A145018 (n + 2) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320545.P3757925376174225493

/-! ## A320545.P14094919993200867478

`record[A262495(A027691(n+1)/2)]`
-/

namespace A320545.P14094919993200867478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262495 (SequenceMachineLib.roundAway ((A027691 (n + 1) : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320545.P14094919993200867478

/-!
# A320546: Number of partitions of n into parts of exactly four sorts which are introduced in ascending order such that sorts of adjacent parts are different.

The programs for A320546, there is no canonical definition to state claims against.
-/

/-! ## A320546.P11465819388331943739

`A262495(A145018(n+5))`
-/

namespace A320546.P11465819388331943739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262495 (A145018 (n + 5)).toNat

end

end A320546.P11465819388331943739

/-! ## A320546.P10805230740077454522

`record[A262495(A000124(n)+3)]`
-/

namespace A320546.P10805230740077454522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262495 (A000124 n + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320546.P10805230740077454522

/-! ## A320546.P6409759914800546898

`record[A262495(A145018(A159481(n)))]`
-/

namespace A320546.P6409759914800546898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262495 (A145018 (A159481 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320546.P6409759914800546898

/-! ## A320546.P4801846756775072140

`record[A262495(A328399(A027691(n)))]`
-/

namespace A320546.P4801846756775072140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262495 (A328399 (A027691 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320546.P4801846756775072140

/-!
# A320547: Number of partitions of n into parts of exactly five sorts which are introduced in ascending order such that sorts of adjacent parts are different.

The programs for A320547, there is no canonical definition to state claims against.
-/

/-! ## A320547.P1645605139944691578

`A262495(A167499(n+4))`
-/

namespace A320547.P1645605139944691578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262495 (A167499 (n + 4)).toNat

end

end A320547.P1645605139944691578

/-!
# A320548: Number of partitions of n into parts of exactly six sorts which are introduced in ascending order such that sorts of adjacent parts are different.

The programs for A320548, there is no canonical definition to state claims against.
-/

/-! ## A320548.P18324575331619304326

`A262495(A166136(n+5))`
-/

namespace A320548.P18324575331619304326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262495 (A166136 (n + 5)).toNat

end

end A320548.P18324575331619304326

/-!
# A320549: Number of partitions of n into parts of exactly seven sorts which are introduced in ascending order such that sorts of adjacent parts are different.

The programs for A320549, there is no canonical definition to state claims against.
-/

/-! ## A320549.P1715183703590091496

`A262495(eq[7, A002262(n)])`
-/

namespace A320549.P1715183703590091496
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262495 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A320549.P1715183703590091496

/-!
# A320550: Number of partitions of n into parts of exactly eight sorts which are introduced in ascending order such that sorts of adjacent parts are different.

The programs for A320550, there is no canonical definition to state claims against.
-/

/-! ## A320550.P10409046669767959675

`A262495(eq[8, A002262(n)])`
-/

namespace A320550.P10409046669767959675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262495 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A320550.P10409046669767959675

/-!
# A320551: Number of partitions of n into parts of exactly nine sorts which are introduced in ascending order such that sorts of adjacent parts are different.

The programs for A320551, there is no canonical definition to state claims against.
-/

/-! ## A320551.P15592301734865468493

`A262495(eq[9, A002262(n)])`
-/

namespace A320551.P15592301734865468493
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262495 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A320551.P15592301734865468493

/-!
# A320552: Number of partitions of n into parts of exactly ten sorts which are introduced in ascending order such that sorts of adjacent parts are different.

The programs for A320552, there is no canonical definition to state claims against.
-/

/-! ## A320552.P8588750070696936585

`A262495(eq[10, A002262(n)])`
-/

namespace A320552.P8588750070696936585
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262495 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A320552.P8588750070696936585

/-!
# A320553: Number of set partitions of [n] such that for each block b the smallest integer interval containing b has at most three elements and for at least one block c the smallest integer interval containing c has exactly three elements.

The programs for A320553, the canonical program `A320553.P17690576578618424991` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A320553 has offset 3).

The definition of A320553 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A320553.P9754589022648961407

`ogf((2+x)/(1-2x-x^2+2x^4+3x^5+x^6))`
-/

namespace A320553.P9754589022648961407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 1] [1, -2, -1, 0, 2, 3, 1] n

end

end A320553.P9754589022648961407

namespace A320553

/-- `ogf((2+x)/(1-2x-x^2+2x^4+3x^5+x^6))` -/
def P9754589022648961407.Spec : Prop :=
  ∀ n, P9754589022648961407.a n = A320553 (n + 3)

end A320553

/-! ## A320553.P17690576578618424991

`A129847(n+3)-A000045(n+4)`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A320553

/-- `A129847(n+3)-A000045(n+4)` -/
def P17690576578618424991.Spec : Prop :=
  ∀ n, P17690576578618424991.a n = A320553 (n + 3)

theorem P17690576578618424991.correct : P17690576578618424991.Spec := by
  intro n
  simp only [A320553, Nat.add_sub_cancel]

end A320553

/-! ## A320553.P7307611802090269120

`A129847(n+3)-Δ[A000071(n+5)]`
-/

namespace A320553.P7307611802090269120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129847 (n + 3) - (f1 (n + 1) - f1 n)

end

end A320553.P7307611802090269120

namespace A320553

/-- `A129847(n+3)-Δ[A000071(n+5)]` -/
def P7307611802090269120.Spec : Prop :=
  ∀ n, P7307611802090269120.a n = A320553 (n + 3)

end A320553

/-! ## A320553.P538701772858561634

`A129847(n+3)-(A000071(n+4)+1)`
-/

namespace A320553.P538701772858561634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129847 (n + 3) - (A000071 (n + 4) + 1)

end

end A320553.P538701772858561634

namespace A320553

/-- `A129847(n+3)-(A000071(n+4)+1)` -/
def P538701772858561634.Spec : Prop :=
  ∀ n, P538701772858561634.a n = A320553 (n + 3)

/-- Found by the tactic `unfold_references`. -/
theorem P538701772858561634.correct : P538701772858561634.Spec := by
  sequence_tactic Tactics.unfold_references [A320553] [A320553.P538701772858561634.a, A320553.P17690576578618424991.a] [A000045, A000045.P1633355882836688186.a, A000071, A000071.P17543778731970887199.a, A129847, A129847.P17722728975946342825.a] {features := []}

end A320553

/-! ## A320553.P13842721526657401072

`A276727(∑[n+3]+6)`
-/

namespace A320553.P13842721526657401072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276727 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A320553.P13842721526657401072

namespace A320553

/-- `A276727(∑[n+3]+6)` -/
def P13842721526657401072.Spec : Prop :=
  ∀ n, P13842721526657401072.a n = A320553 (n + 3)

end A320553

/-!
# A320554: Number of set partitions of [n] such that for each block b the smallest integer interval containing b has at most four elements and for at least one block c the smallest integer interval containing c has exactly four elements.

The programs for A320554, the canonical program `A320554.P5183757663054945472` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A320554 has offset 4).

The definition of A320554 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A320554.P5183757663054945472

`A276720(n+4)-A129847(n+4)`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A320554

/-- `A276720(n+4)-A129847(n+4)` -/
def P5183757663054945472.Spec : Prop :=
  ∀ n, P5183757663054945472.a n = A320554 (n + 4)

theorem P5183757663054945472.correct : P5183757663054945472.Spec := by
  intro n
  simp only [A320554, Nat.add_sub_cancel]

end A320554

/-! ## A320554.P8904903847560106752

`ogf((5+7x+x^2-3x^3-x^4)/(1-2x-2x^2-x^4+6x^5+14x^6+19x^7+13x^8+x^9-7x^10-5x^11-x^12))`
-/

namespace A320554.P8904903847560106752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 7, 1, -3, -1] [1, -2, -2, 0, -1, 6, 14, 19, 13, 1, -7, -5, -1] n

end

end A320554.P8904903847560106752

namespace A320554

/-- `ogf((5+7x+x^2-3x^3-x^4)/(1-2x-2x^2-x^4+6x^5+14x^6+19x^7+13x^8+x^9-7x^10-5x^11-x^12))` -/
def P8904903847560106752.Spec : Prop :=
  ∀ n, P8904903847560106752.a n = A320554 (n + 4)

end A320554

/-! ## A320554.P15401212223594904875

`A276727(A155212(n)+12)`
-/

namespace A320554.P15401212223594904875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276727 (A155212 n + 12).toNat

end

end A320554.P15401212223594904875

namespace A320554

/-- `A276727(A155212(n)+12)` -/
def P15401212223594904875.Spec : Prop :=
  ∀ n, P15401212223594904875.a n = A320554 (n + 4)

end A320554

/-!
# A320555: Number of set partitions of [n] such that for each block b the smallest integer interval containing b has at most five elements and for at least one block c the smallest integer interval containing c has exactly five elements.

The programs for A320555, the canonical program `A320555.P11779720505651347420` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A320555 has offset 5).

The definition of A320555 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A320555.P11779720505651347420

`A276721(n+5)-A276720(n+5)`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A320555

/-- `A276721(n+5)-A276720(n+5)` -/
def P11779720505651347420.Spec : Prop :=
  ∀ n, P11779720505651347420.a n = A320555 (n + 5)

theorem P11779720505651347420.correct : P11779720505651347420.Spec := by
  intro n
  simp only [A320555, Nat.add_sub_cancel]

end A320555

/-! ## A320555.P869092759268670175

`A276727(A167499(n+4))`
-/

namespace A320555.P869092759268670175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276727 (A167499 (n + 4)).toNat

end

end A320555.P869092759268670175

namespace A320555

/-- `A276727(A167499(n+4))` -/
def P869092759268670175.Spec : Prop :=
  ∀ n, P869092759268670175.a n = A320555 (n + 5)

end A320555

/-!
# A320556: Number of set partitions of [n] such that for each block b the smallest integer interval containing b has at most six elements and for at least one block c the smallest integer interval containing c has exactly six elements.

The programs for A320556, there is no canonical definition to state claims against.
-/

/-! ## A320556.P13722083928403539058

`A276722(n+6)-A276721(n+6)`
-/

namespace A320556.P13722083928403539058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276722 (n + 6) - A276721 (n + 6)

end

end A320556.P13722083928403539058

/-! ## A320556.P11119246270324195763

`A276727(eq[6, A002262(n)])`
-/

namespace A320556.P11119246270324195763
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276727 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A320556.P11119246270324195763

/-!
# A320557: Number of set partitions of [n] such that for each block b the smallest integer interval containing b has at most seven elements and for at least one block c the smallest integer interval containing c has exactly seven elements.

The programs for A320557, there is no canonical definition to state claims against.
-/

/-! ## A320557.P16266722573133503879

`A276723(n+7)-A276722(n+7)`
-/

namespace A320557.P16266722573133503879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276723 (n + 7) - A276722 (n + 7)

end

end A320557.P16266722573133503879

/-! ## A320557.P5779424138838248540

`A276727(C(n+9, 2)-(n+1))`
-/

namespace A320557.P5779424138838248540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276727 (Nat.choose (n + 9) 2 - (n + 1))

end

end A320557.P5779424138838248540

/-!
# A320558: Number of set partitions of [n] such that for each block b the smallest integer interval containing b has at most eight elements and for at least one block c the smallest integer interval containing c has exactly eight elements.

The programs for A320558, there is no canonical definition to state claims against.
-/

/-! ## A320558.P14151631493938315361

`A276724(n+8)-A276723(n+8)`
-/

namespace A320558.P14151631493938315361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276724 (n + 8) - A276723 (n + 8)

end

end A320558.P14151631493938315361

/-! ## A320558.P18177416822714478694

`A276727(eq[8, A002262(n)])`
-/

namespace A320558.P18177416822714478694
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276727 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A320558.P18177416822714478694

/-!
# A320559: Number of set partitions of [n] such that for each block b the smallest integer interval containing b has at most nine elements and for at least one block c the smallest integer interval containing c has exactly nine elements.

The programs for A320559, there is no canonical definition to state claims against.
-/

/-! ## A320559.P8337259922919991398

`A276725(n+9)-A276724(n+9)`
-/

namespace A320559.P8337259922919991398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276725 (n + 9) - A276724 (n + 9)

end

end A320559.P8337259922919991398

/-! ## A320559.P445290259667849937

`A276727(eq[9, A002262(n)])`
-/

namespace A320559.P445290259667849937
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276727 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A320559.P445290259667849937

/-!
# A320560: Number of set partitions of [n] such that for each block b the smallest integer interval containing b has at most ten elements and for at least one block c the smallest integer interval containing c has exactly ten elements.

The programs for A320560, there is no canonical definition to state claims against.
-/

/-! ## A320560.P992348900148180763

`A276726(n+10)-A276725(n+10)`
-/

namespace A320560.P992348900148180763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276726 (n + 10) - A276725 (n + 10)

end

end A320560.P992348900148180763

/-! ## A320560.P5334386124615868727

`A276727(eq[10, A002262(n)])`
-/

namespace A320560.P5334386124615868727
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276727 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A320560.P5334386124615868727

/-!
# A320561: Irregular table read by rows: T(n,k) = (2*k+1)^(2*k+1) mod 2^n, 0 <= k <= 2^(n-1) - 1.

The programs for A320561, there is no canonical definition to state claims against.
-/

/-! ## A320561.P13368798052509588908

`A320562(n+1)+A321905(n+1)-A321902(n+1)`
-/

namespace A320561.P13368798052509588908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320562 (n + 1) + (A321905 (n + 1) - A321902 (n + 1))

end

end A320561.P13368798052509588908

/-! ## A320561.P9226202451455419730

`A321905(n+1)+A321901(n+2)-A321906(n+2)`
-/

namespace A320561.P9226202451455419730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321905 (n + 1) + (A321901 (n + 2) - A321906 (n + 2))

end

end A320561.P9226202451455419730

/-! ## A320561.P18385476557170157225

`A321905(n+1)+A321904(n+2)-A321903(n+2)`
-/

namespace A320561.P18385476557170157225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321905 (n + 1) + (A321904 (n + 2) - A321903 (n + 2))

end

end A320561.P18385476557170157225

/-! ## A320561.P6586165647561397955

`A321905(n+1)%A059897(A205072(n+1))`
-/

namespace A320561.P6586165647561397955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A321905 (n + 1)) (A059897 (A205072 (n + 1)).toNat)

end

end A320561.P6586165647561397955

/-! ## A320561.P5128468502987117075

`A321902(A090110(n+1))`
-/

namespace A320561.P5128468502987117075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321902 (A090110 (n + 1)).toNat

end

end A320561.P5128468502987117075

/-!
# A320562: Irregular table read by rows: T(n,k) is the smallest m such that m^m == 2*k + 1 (mod 2^n), 0 <= k <= 2^(n-1) - 1.

The programs for A320562, there is no canonical definition to state claims against.
-/

/-! ## A320562.P10337783016899435451

`A320561(n+1)+A321902(n+1)-A321905(n+1)`
-/

namespace A320562.P10337783016899435451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320561 (n + 1) + (A321902 (n + 1) - A321905 (n + 1))

end

end A320562.P10337783016899435451

/-! ## A320562.P2029847308908018065

`A320561(n+1)+(A321902(n+1)-A320561(n+1))*A000035(n)`
-/

namespace A320562.P2029847308908018065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320561 (n + 1) + (A321902 (n + 1) - A320561 (n + 1)) * A000035 n

end

end A320562.P2029847308908018065

/-! ## A320562.P1200619202945467974

`A320561(n+1)+(A321902(n+1)-A320561(n+1))*A007814(n+1)`
-/

namespace A320562.P1200619202945467974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320561 (n + 1) + (A321902 (n + 1) - A320561 (n + 1)) * A007814 (n + 1)

end

end A320562.P1200619202945467974

/-! ## A320562.P4218783563990546316

`A321902(n+1)+A321901(n+2)-A321906(n+2)`
-/

namespace A320562.P4218783563990546316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321902 (n + 1) + (A321901 (n + 2) - A321906 (n + 2))

end

end A320562.P4218783563990546316

/-! ## A320562.P16174383626025788764

`A321902(n+1)+A321904(n+2)-A321903(n+2)`
-/

namespace A320562.P16174383626025788764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321902 (n + 1) + (A321904 (n + 2) - A321903 (n + 2))

end

end A320562.P16174383626025788764

/-!
# A320563: Expansion of Product_{k>=1} 1/(1 - x^k/(1 - x)^k)^k.

The programs for A320563, there is no canonical definition to state claims against.
-/

/-! ## A320563.P6935973449075097699

`∑{#}[n, C(n, #)*A277963(#)]`
-/

namespace A320563.P6935973449075097699
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A277963 k

end

end A320563.P6935973449075097699

/-! ## A320563.P9752142356219571597

`abs(Δ[A294500(abs(1-n))])`
-/

namespace A320563.P9752142356219571597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294500 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A320563.P9752142356219571597

/-! ## A320563.P13995367092038994061

`A052536(n)-A000196(A122737(n+1))`
-/

namespace A320563.P13995367092038994061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052536 n - A000196 (A122737 (n + 1)).toNat

end

end A320563.P13995367092038994061

/-!
# A320564: Expansion of Product_{k>=1} (1 + x^k/(1 - x)^k)^k.

The programs for A320564, there is no canonical definition to state claims against.
-/

/-! ## A320564.P14797173029750428729

`∑{#}[n, C(n, #)*A298598(#)]`
-/

namespace A320564.P14797173029750428729
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A298598 k

end

end A320564.P14797173029750428729

/-! ## A320564.P11002873490841735538

`abs(Δ[A294502(abs(1-n))])`
-/

namespace A320564.P11002873490841735538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294502 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A320564.P11002873490841735538

/-! ## A320564.P2677825984600170422

`A077995(n)-A080764(A098289(n+3))`
-/

namespace A320564.P2677825984600170422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077995 n - A080764 (A098289 (n + 3)).toNat

end

end A320564.P2677825984600170422

/-!
# A320565: a(n) = ((1 + sqrt(4*n^2 + 1))^n - (1 - sqrt(4*n^2 + 1))^n)/(2^n * sqrt(4*n^2 + 1)).

The programs for A320565, the canonical program `A320565.P3481494433750297185` is in `Seq.B000.C046`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A320565 has offset 0).

The definition of A320565 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A320565.P3481494433750297185

`2^(1-n)*∑{#}[floor(n/2), C(n, 2*#+1)*(4*n²+1)^#]`

The canonical program, it is in `Seq.B000.C046`.
-/

namespace A320565

/-- `2^(1-n)*∑{#}[floor(n/2), C(n, 2*#+1)*(4*n²+1)^#]` -/
def P3481494433750297185.Spec : Prop :=
  ∀ n, P3481494433750297185.a n = (A320565 n : ℚ)

end A320565

/-!
# A320566: Expansion of e.g.f. exp(x) * Product_{k>=1} 1/(1 - x^k/k!).

The programs for A320566, there is no canonical definition to state claims against.
-/

/-! ## A320566.P2412672518315244185

`∑{#}[n, C(n, #)*A005651(#)]`
-/

namespace A320566.P2412672518315244185
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A005651 k

end

end A320566.P2412672518315244185

/-! ## A320566.P8353349161641395801

`record[A396085(n+2)]`
-/

namespace A320566.P8353349161641395801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396085 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320566.P8353349161641395801

/-! ## A320566.P391631617535366361

`A396085(2+4*n)`
-/

namespace A320566.P391631617535366361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396085 (2 + 4 * n)

end

end A320566.P391631617535366361

/-! ## A320566.P13619166358868244789

`A152536(Δ[n²])`
-/

namespace A320566.P13619166358868244789
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152536 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A320566.P13619166358868244789

/-! ## A320566.P6008369939904453773

`record[A152536(lcm(8, n)/8)]`
-/

namespace A320566.P6008369939904453773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152536 (SequenceMachineLib.roundAway ((Nat.lcm 8 n : ℚ) / 8)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320566.P6008369939904453773

/-! ## A320566.P1789289999237414786

`record[A152536(n*n%2)]`
-/

namespace A320566.P1789289999237414786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152536 (n * (n % 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320566.P1789289999237414786

/-! ## A320566.P6024545076550999678

`record[A152536(A004442(n))]`
-/

namespace A320566.P6024545076550999678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152536 (A004442 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320566.P6024545076550999678

/-! ## A320566.P11583669621116431533

`record[A152536(A026741(n))]`
-/

namespace A320566.P11583669621116431533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152536 (A026741 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320566.P11583669621116431533

/-! ## A320566.P2764157796914573868

`record[A152536(A000265(n+1))]`
-/

namespace A320566.P2764157796914573868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152536 (A000265 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320566.P2764157796914573868

/-! ## A320566.P11229796464550210234

`record[A152536(A033999(n)+n)]`
-/

namespace A320566.P11229796464550210234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152536 (A033999 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320566.P11229796464550210234

/-!
# A320567: Expansion of e.g.f. exp(x) * Product_{k>=1} (1 + x^k/k!).

The programs for A320567, there is no canonical definition to state claims against.
-/

/-! ## A320567.P13838329539778219512

`∑{#}[n, C(n, #)*A007837(#)]`
-/

namespace A320567.P13838329539778219512
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A007837 k

end

end A320567.P13838329539778219512

/-! ## A320567.P16893118310249400305

`A349904(2*(n+1))+A181939(A324088(n+3))`
-/

namespace A320567.P16893118310249400305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349904 (2 * (n + 1)) + A181939 (A324088 (n + 3)).toNat

end

end A320567.P16893118310249400305

/-!
# A320568: a(n) = Sum_{k=1..n} (-1)^(n-k)*binomial(n,k)*sigma(k).

The programs for A320568, the canonical program `A320568.P441633359264224908` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A320568 has offset 1).

The definition of A320568 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A320568.anchor (n : ℕ) : (A320568 (n + 1) : ℚ) = ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ ((n + 1 : ℤ) - (k + 1 : ℤ) : ℤ) * (Nat.choose (n + 1) (k + 1) : ℚ) * (A000203 (k + 1) : ℚ)` in `Proof.A320.A320568`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A320568.P441633359264224908

`∑{#}[n, (-1)^(n+1-(#+1))*C(n+1, #+1)*A000203(#+1)]`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A320568

/-- `∑{#}[n, (-1)^(n+1-(#+1))*C(n+1, #+1)*A000203(#+1)]` -/
def P441633359264224908.Spec : Prop :=
  ∀ n, P441633359264224908.a n = (A320568 (n + 1) : ℚ)

end A320568

/-! ## A320568.P16153999235150148679

`∑{#}[n, (-1)^(n-#)*C(n, #)*A340793(#+1)]`
-/

namespace A320568.P16153999235150148679
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A340793 (k + 1) : ℚ)

end

end A320568.P16153999235150148679

namespace A320568

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A340793(#+1)]` -/
def P16153999235150148679.Spec : Prop :=
  ∀ n, P16153999235150148679.a n = (A320568 (n + 1) : ℚ)

end A320568

/-! ## A320568.P7791321047793472577

`A109978(∑[1+n]+2)`
-/

namespace A320568.P7791321047793472577
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109978 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A320568.P7791321047793472577

namespace A320568

/-- `A109978(∑[1+n]+2)` -/
def P7791321047793472577.Spec : Prop :=
  ∀ n, P7791321047793472577.a n = A320568 (n + 1)

end A320568

/-!
# A320569: a(n) = [x^n] exp(Sum_{k>=1} sigma_n(k)*x^k/(k*(1 - x)^k)).

The programs for A320569, there is no canonical definition to state claims against.
-/

/-! ## A320569.P13586801521617489476

`A201509(A041821(n))`
-/

namespace A320569.P13586801521617489476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201509 (A041821 n).toNat

end

end A320569.P13586801521617489476

/-!
# A320570: a(n) = L_n(n), where L_n(x) is the Lucas polynomial.

The programs for A320570, the canonical program `A320570.P270920866976638292` is in `Seq.B000.C046`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A320570 has offset 0).

The definition of A320570 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A320570.P270920866976638292

`((n+sqrt(n²+4))^n+(n-sqrt(n²+4))^n)/2^n`

The canonical program, it is in `Seq.B000.C046`.
-/

namespace A320570

/-- `((n+sqrt(n²+4))^n+(n-sqrt(n²+4))^n)/2^n` -/
def P270920866976638292.Spec : Prop :=
  ∀ n, P270920866976638292.a n = (A320570 n : ℝ)

end A320570

/-! ## A320570.P13378177758870296227

`A352362(∑[4*n])`
-/

namespace A320570.P13378177758870296227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352362 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A320570.P13378177758870296227

namespace A320570

/-- `A352362(∑[4*n])` -/
def P13378177758870296227.Spec : Prop :=
  ∀ n, P13378177758870296227.a n = A320570 n

end A320570

/-!
# A320571: a(0) = 1; thereafter a(n) is the smallest prime divisor of the number C(6n+1) formed from the concatenation of 1,2,3,...,6n+1.

The programs for A320571, there is no canonical definition to state claims against.
-/

/-! ## A320571.P708358727875838505

`A075019(6*n+1)`
-/

namespace A320571.P708358727875838505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075019 (6 * n + 1)

end

end A320571.P708358727875838505

/-!
# A320573: a(n) gives the number of configurations of non-attacking rooks on an n X n chessboard such that the number of distinct distances between the rooks is given by A320448(n).

The programs for A320573, there is no canonical definition to state claims against.
-/

/-! ## A320573.P8138078981418672374

`A000005(A000108(n)*A313583(n))`
-/

namespace A320573.P8138078981418672374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A000108 n * A313583 n).toNat

end

end A320573.P8138078981418672374

/-!
# A320577: Number of isosceles triangles whose vertices are the vertices of a regular n-gon.

The programs for A320577, the canonical program `A320577.P9366250676690942705` is in `Seq.B000.C046`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A320577 has offset 3).

The definition of A320577 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A320577.P9366250676690942705

`ogf((1+5x+13x^2+11x^3+5x^4+x^5)/(1+x-x^2-3x^3-2x^4+2x^5+3x^6+x^7-x^8-x^9))`

The canonical program, it is in `Seq.B000.C046`.
-/

namespace A320577

/-- `ogf((1+5x+13x^2+11x^3+5x^4+x^5)/(1+x-x^2-3x^3-2x^4+2x^5+3x^6+x^7-x^8-x^9))` -/
def P9366250676690942705.Spec : Prop :=
  ∀ n, P9366250676690942705.a n = A320577 (n + 3)

theorem P9366250676690942705.correct : P9366250676690942705.Spec := by
  intro n
  simp only [A320577, Nat.add_sub_cancel]

end A320577

/-! ## A320577.P11809975775811549557

`(n+3)/3*A321773(n+3)`
-/

namespace A320577.P11809975775811549557
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℚ) / 3 * (A321773 (n + 3) : ℚ)

end

end A320577.P11809975775811549557

namespace A320577

/-- `(n+3)/3*A321773(n+3)` -/
def P11809975775811549557.Spec : Prop :=
  ∀ n, P11809975775811549557.a n = (A320577 (n + 3) : ℚ)

end A320577

/-! ## A320577.P6951360528016723386

`∑[∑[n+1]]-A330197(n+3)`
-/

namespace A320577.P6951360528016723386
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A330197 (n + 3)

end

end A320577.P6951360528016723386

namespace A320577

/-- `∑[∑[n+1]]-A330197(n+3)` -/
def P6951360528016723386.Spec : Prop :=
  ∀ n, P6951360528016723386.a n = A320577 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6951360528016723386.correct : P6951360528016723386.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A320577] [A320577.P6951360528016723386.f2, A320577.P6951360528016723386.f1, A320577.P6951360528016723386.a, A320577.P9366250676690942705.a] [A330197, A330197.P9026178766442840738.a]

end A320577

/-! ## A320577.P10623150630379490449

`A321773(n+3)/6*A020739(n)`
-/

namespace A320577.P10623150630379490449
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A321773 (n + 3) : ℚ) / 6 * (A020739 n : ℚ)

end

end A320577.P10623150630379490449

namespace A320577

/-- `A321773(n+3)/6*A020739(n)` -/
def P10623150630379490449.Spec : Prop :=
  ∀ n, P10623150630379490449.a n = (A320577 (n + 3) : ℚ)

end A320577

/-! ## A320577.P3727777850712481362

`A145064(n+1)+(n+3)*A004526(n)`
-/

namespace A320577.P3727777850712481362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145064 (n + 1) + (n + 3 : ℤ) * A004526 n

end

end A320577.P3727777850712481362

namespace A320577

/-- `A145064(n+1)+(n+3)*A004526(n)` -/
def P3727777850712481362.Spec : Prop :=
  ∀ n, P3727777850712481362.a n = A320577 (n + 3)

end A320577

/-! ## A320577.P10672190110808496181

`A321773(n+3)+A002264(n*A321773(n+3))`
-/

namespace A320577.P10672190110808496181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321773 (n + 3) + A002264 ((n : ℤ) * A321773 (n + 3)).toNat

end

end A320577.P10672190110808496181

namespace A320577

/-- `A321773(n+3)+A002264(n*A321773(n+3))` -/
def P10672190110808496181.Spec : Prop :=
  ∀ n, P10672190110808496181.a n = A320577 (n + 3)

end A320577

/-! ## A320577.P15315142132228418064

`A002264((n+3)*A321773(n+3))`
-/

namespace A320577.P15315142132228418064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 ((n + 3 : ℤ) * A321773 (n + 3)).toNat

end

end A320577.P15315142132228418064

namespace A320577

/-- `A002264((n+3)*A321773(n+3))` -/
def P15315142132228418064.Spec : Prop :=
  ∀ n, P15315142132228418064.a n = A320577 (n + 3)

end A320577

/-!
# A320578: Triangle read by rows: T(n,k) is the number of permutation graphs on n vertices with domination number k, with 1 <= k <= n.

The programs for A320578, there is no canonical definition to state claims against.
-/

/-! ## A320578.P4712923888658782696

`A119605(A108916(n))`
-/

namespace A320578.P4712923888658782696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119605 (A108916 n).toNat

end

end A320578.P4712923888658782696

/-! ## A320578.P14838389125755861350

`A361235(n+2)+A000248(A167040(n+1))`
-/

namespace A320578.P14838389125755861350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361235 (n + 2) + A000248 (A167040 (n + 1)).toNat

end

end A320578.P14838389125755861350

/-! ## A320578.P5930812328010560464

`or(A187105(n+1), A190487(A115908(3*(n+1))))`
-/

namespace A320578.P5930812328010560464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A187105 (n + 1)) (A190487 (A115908 (3 * (n + 1))).toNat)

end

end A320578.P5930812328010560464

/-!
# A320580: Numbers k such that for any positive integers x,y coprime to k, x^x == y (mod k) iff y^y == x (mod k).

The programs for A320580, there is no canonical definition to state claims against.
-/

/-! ## A320580.P17691968511328376145

`A124240(lt[A002805(n+1), A276280(n)])`
-/

namespace A320580.P17691968511328376145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002805 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276280 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124240 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A320580.P17691968511328376145

/-! ## A320580.P13065222984892829118

`A124240(lt[A051613(n), A124229(n+1)])`
-/

namespace A320580.P13065222984892829118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051613 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124229 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124240 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A320580.P13065222984892829118

/-! ## A320580.P11858165356873382646

`∩[A068563(n+1), A252474(n+1)]`
-/

namespace A320580.P11858165356873382646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068563 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252474 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320580.P11858165356873382646

/-! ## A320580.P4474601023868572896

`∩[A124240(n+1), A252474(n+1)]`
-/

namespace A320580.P4474601023868572896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124240 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252474 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320580.P4474601023868572896

/-! ## A320580.P3495759369335197757

`∩[A177807(n+1), A252474(n+1)]`
-/

namespace A320580.P3495759369335197757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177807 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252474 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320580.P3495759369335197757

/-!
# A320582: Number T(n,k) of permutations p of [n] such that |{ j : |p(j)-j| = 1 }| = k; triangle T(n,k), n >= 0, 0 <= k <= n, read by rows.

The programs for A320582, there is no canonical definition to state claims against.
-/

/-! ## A320582.P5909808753108822676

`∑{d}[A327369(n), A296524(#)]`
-/

namespace A320582.P5909808753108822676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327369 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A296524 d

end

end A320582.P5909808753108822676

/-! ## A320582.P11846519948772918012

`A327359(A100862(n))*A327371(n)`
-/

namespace A320582.P11846519948772918012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327359 (A100862 n).toNat * A327371 n

end

end A320582.P11846519948772918012

/-! ## A320582.P11075682654878872490

`∑{d}[A327369(n), A000001(A347699(#))]`
-/

namespace A320582.P11075682654878872490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327369 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A000001 (A347699 d).toNat

end

end A320582.P11075682654878872490

/-! ## A320582.P6354108904976302732

`A008480(A153652(n+1))*A327371(n)`
-/

namespace A320582.P6354108904976302732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008480 (A153652 (n + 1)).toNat * A327371 n

end

end A320582.P6354108904976302732

/-! ## A320582.P17834209928299204933

`A296524(A060854(n+1))*A327371(n)`
-/

namespace A320582.P17834209928299204933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296524 (A060854 (n + 1)).toNat * A327371 n

end

end A320582.P17834209928299204933

/-!
# A320584: Numbers whose first digit is prime.

The programs for A320584, the canonical program `A320584.P6049506944665547150` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A320584 has offset 1).

The definition of A320584 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4444 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A320584.P17648728932586686107

`lt[1, C(8, A331045(n))]`
-/

namespace A320584.P17648728932586686107
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 8 (A331045 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A320584.P17648728932586686107

namespace A320584

/-- `lt[1, C(8, A331045(n))]` -/
def P17648728932586686107.Spec : Prop :=
  ∀ n, (P17648728932586686107.a n : ℤ) = A320584 (n + 1)

end A320584

/-! ## A320584.P8608573172700089771

`eq[0, lcm(n, a(A059995(n)))]` with `a(0)=1, a(1)=1, a(2)=0, a(3)=0, a(4)=1, a(5)=0, a(6)=1, a(7)=0`
-/

namespace A320584.P8608573172700089771
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 0, 0, 1, 0, 1, 0] fun n f2 =>
  Nat.lcm n (f2 (A059995 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A320584.P8608573172700089771

namespace A320584

/-- `eq[0, lcm(n, a(A059995(n)))]` -/
def P8608573172700089771.Spec : Prop :=
  ∀ n, (P8608573172700089771.a n : ℤ) = A320584 (n + 1)

end A320584

/-! ## A320584.P10616866853655583251

`eq[1, A048762(A331045(n))]`
-/

namespace A320584.P10616866853655583251
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048762 (A331045 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A320584.P10616866853655583251

namespace A320584

/-- `eq[1, A048762(A331045(n))]` -/
def P10616866853655583251.Spec : Prop :=
  ∀ n, (P10616866853655583251.a n : ℤ) = A320584 (n + 1)

end A320584

/-! ## A320584.P403586299288371338

`eq[0, A007920(val(A061509(n), 2))]`
-/

namespace A320584.P403586299288371338
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007920 (SequenceMachineLib.valuation (A061509 n).toNat 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A320584.P403586299288371338

namespace A320584

/-- `eq[0, A007920(val(A061509(n), 2))]` -/
def P403586299288371338.Spec : Prop :=
  ∀ n, (P403586299288371338.a n : ℤ) = A320584 (n + 1)

end A320584

/-! ## A320584.P9856530659426881456

`eq[1, A003415(val(A061509(n), 2))]`
-/

namespace A320584.P9856530659426881456
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (SequenceMachineLib.valuation (A061509 n).toNat 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A320584.P9856530659426881456

namespace A320584

/-- `eq[1, A003415(val(A061509(n), 2))]` -/
def P9856530659426881456.Spec : Prop :=
  ∀ n, (P9856530659426881456.a n : ℤ) = A320584 (n + 1)

end A320584

/-! ## A320584.P7670584683402506490

`eq[1, A018783(val(A061509(n), 2))]`
-/

namespace A320584.P7670584683402506490
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018783 (SequenceMachineLib.valuation (A061509 n).toNat 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A320584.P7670584683402506490

namespace A320584

/-- `eq[1, A018783(val(A061509(n), 2))]` -/
def P7670584683402506490.Spec : Prop :=
  ∀ n, (P7670584683402506490.a n : ℤ) = A320584 (n + 1)

end A320584

/-! ## A320584.P10493956897638536646

`eq[1, A032741(val(A061509(n), 2))]`
-/

namespace A320584.P10493956897638536646
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (SequenceMachineLib.valuation (A061509 n).toNat 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A320584.P10493956897638536646

namespace A320584

/-- `eq[1, A032741(val(A061509(n), 2))]` -/
def P10493956897638536646.Spec : Prop :=
  ∀ n, (P10493956897638536646.a n : ℤ) = A320584 (n + 1)

end A320584

/-! ## A320584.P10246283965567424343

`eq[1, A175126(val(A061509(n), 2))]`
-/

namespace A320584.P10246283965567424343
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175126 (SequenceMachineLib.valuation (A061509 n).toNat 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A320584.P10246283965567424343

namespace A320584

/-- `eq[1, A175126(val(A061509(n), 2))]` -/
def P10246283965567424343.Spec : Prop :=
  ∀ n, (P10246283965567424343.a n : ℤ) = A320584 (n + 1)

end A320584

/-! ## A320584.P6049506944665547150

`eq[1, A003415(A182324(n)-n)]`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A320584

/-- `eq[1, A003415(A182324(n)-n)]` -/
def P6049506944665547150.Spec : Prop :=
  ∀ n, (P6049506944665547150.a n : ℤ) = A320584 (n + 1)

theorem P6049506944665547150.correct : P6049506944665547150.Spec := by
  intro n
  simp only [A320584, Nat.add_sub_cancel]

end A320584

/-! ## A320584.P4787119782224697049

`record[A333406(n+3)%(n+3)]`
-/

namespace A320584.P4787119782224697049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A333406 (n + 3)) (n + 3 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320584.P4787119782224697049

namespace A320584

/-- `record[A333406(n+3)%(n+3)]` -/
def P4787119782224697049.Spec : Prop :=
  ∀ n, P4787119782224697049.a n = A320584 (n + 1)

end A320584

/-! ## A320584.P11872404657017799507

`eq[3, A001222(A169669(10*n+9))]`
-/

namespace A320584.P11872404657017799507
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A169669 (10 * n + 9)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A320584.P11872404657017799507

namespace A320584

/-- `eq[3, A001222(A169669(10*n+9))]` -/
def P11872404657017799507.Spec : Prop :=
  ∀ n, (P11872404657017799507.a n : ℤ) = A320584 (n + 1)

end A320584

/-! ## A320584.P10679944560525639502

`∪[A125663(n+1), A125665(n+1)]`
-/

namespace A320584.P10679944560525639502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125663 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125665 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A320584.P10679944560525639502

namespace A320584

/-- `∪[A125663(n+1), A125665(n+1)]` -/
def P10679944560525639502.Spec : Prop :=
  ∀ n, (P10679944560525639502.a n : ℤ) = A320584 (n + 1)

end A320584

/-!
# A320585: Primes whose first digit is prime.

The programs for A320585, the canonical program `A320585.P11050667382939563471` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A320585 has offset 1).

The definition of A320585 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1092 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A320585.P11050667382939563471

`p?[A320584(n+1)]`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A320585

/-- `p?[A320584(n+1)]` -/
def P11050667382939563471.Spec : Prop :=
  ∀ n, P11050667382939563471.a n = A320585 (n + 1)

theorem P11050667382939563471.correct : P11050667382939563471.Spec := by
  intro n
  simp only [A320585, Nat.add_sub_cancel]

end A320585

/-! ## A320585.P2862232906342897636

`filter[A320584(1+n), A010051(#)]`
-/

namespace A320585.P2862232906342897636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320584 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A320585.P2862232906342897636

namespace A320585

/-- `filter[A320584(1+n), A010051(#)]` -/
def P2862232906342897636.Spec : Prop :=
  ∀ n, P2862232906342897636.a n = A320585 (n + 1)

end A320585

/-! ## A320585.P12169318323980153054

`∩[A000040(n+1), A320584(n+1)]`
-/

namespace A320585.P12169318323980153054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320584 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320585.P12169318323980153054

namespace A320585

/-- `∩[A000040(n+1), A320584(n+1)]` -/
def P12169318323980153054.Spec : Prop :=
  ∀ n, (P12169318323980153054.a n : ℤ) = A320585 (n + 1)

end A320585

/-! ## A320585.P11670929148507655946

`∩[A008578(n+1), A320584(n+1)]`
-/

namespace A320585.P11670929148507655946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320584 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320585.P11670929148507655946

namespace A320585

/-- `∩[A008578(n+1), A320584(n+1)]` -/
def P11670929148507655946.Spec : Prop :=
  ∀ n, (P11670929148507655946.a n : ℤ) = A320585 (n + 1)

end A320585

/-! ## A320585.P16532989504405705101

`∩[A033946(n+1), A320584(n+1)]`
-/

namespace A320585.P16532989504405705101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320584 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320585.P16532989504405705101

namespace A320585

/-- `∩[A033946(n+1), A320584(n+1)]` -/
def P16532989504405705101.Spec : Prop :=
  ∀ n, (P16532989504405705101.a n : ℤ) = A320585 (n + 1)

end A320585

/-! ## A320585.P4803829213524249370

`∩[A046022(n+1), A320584(n+1)]`
-/

namespace A320585.P4803829213524249370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320584 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320585.P4803829213524249370

namespace A320585

/-- `∩[A046022(n+1), A320584(n+1)]` -/
def P4803829213524249370.Spec : Prop :=
  ∀ n, (P4803829213524249370.a n : ℤ) = A320585 (n + 1)

end A320585

/-! ## A320585.P12535006988285356962

`∩[A062972(n+1), A320584(n+1)]`
-/

namespace A320585.P12535006988285356962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062972 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320584 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320585.P12535006988285356962

namespace A320585

/-- `∩[A062972(n+1), A320584(n+1)]` -/
def P12535006988285356962.Spec : Prop :=
  ∀ n, (P12535006988285356962.a n : ℤ) = A320585 (n + 1)

end A320585

/-! ## A320585.P11406484312123654013

`∩[A066050(n+1), A320584(n+1)]`
-/

namespace A320585.P11406484312123654013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066050 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320584 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320585.P11406484312123654013

namespace A320585

/-- `∩[A066050(n+1), A320584(n+1)]` -/
def P11406484312123654013.Spec : Prop :=
  ∀ n, (P11406484312123654013.a n : ℤ) = A320585 (n + 1)

end A320585

/-! ## A320585.P17660250739266925371

`∩[A067126(n+1), A320584(n+1)]`
-/

namespace A320585.P17660250739266925371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320584 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320585.P17660250739266925371

namespace A320585

/-- `∩[A067126(n+1), A320584(n+1)]` -/
def P17660250739266925371.Spec : Prop :=
  ∀ n, (P17660250739266925371.a n : ℤ) = A320585 (n + 1)

end A320585

/-! ## A320585.P1941992423247755083

`∩[A106118(n+1), A320584(n+1)]`
-/

namespace A320585.P1941992423247755083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106118 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320584 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320585.P1941992423247755083

namespace A320585

/-- `∩[A106118(n+1), A320584(n+1)]` -/
def P1941992423247755083.Spec : Prop :=
  ∀ n, (P1941992423247755083.a n : ℤ) = A320585 (n + 1)

end A320585

/-! ## A320585.P3109376198359217778

`∩[A116974(n+1), A320584(n+1)]`
-/

namespace A320585.P3109376198359217778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320584 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320585.P3109376198359217778

namespace A320585

/-- `∩[A116974(n+1), A320584(n+1)]` -/
def P3109376198359217778.Spec : Prop :=
  ∀ n, (P3109376198359217778.a n : ℤ) = A320585 (n + 1)

end A320585

/-! ## A320585.P7033525003584547640

`∩[A158611(n+1), A320584(n+1)]`
-/

namespace A320585.P7033525003584547640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320584 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320585.P7033525003584547640

namespace A320585

/-- `∩[A158611(n+1), A320584(n+1)]` -/
def P7033525003584547640.Spec : Prop :=
  ∀ n, (P7033525003584547640.a n : ℤ) = A320585 (n + 1)

end A320585

/-! ## A320585.P8051089832589084551

`∩[A175787(n+1), A320584(n+1)]`
-/

namespace A320585.P8051089832589084551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175787 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320584 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320585.P8051089832589084551

namespace A320585

/-- `∩[A175787(n+1), A320584(n+1)]` -/
def P8051089832589084551.Spec : Prop :=
  ∀ n, (P8051089832589084551.a n : ℤ) = A320585 (n + 1)

end A320585

/-! ## A320585.P13755417068003475205

`∩[A179336(n+1), A320584(n+1)]`
-/

namespace A320585.P13755417068003475205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179336 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320584 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320585.P13755417068003475205

namespace A320585

/-- `∩[A179336(n+1), A320584(n+1)]` -/
def P13755417068003475205.Spec : Prop :=
  ∀ n, (P13755417068003475205.a n : ℤ) = A320585 (n + 1)

end A320585

/-! ## A320585.P11058323995785085964

`∩[A182986(n+1), A320584(n+1)]`
-/

namespace A320585.P11058323995785085964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320584 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320585.P11058323995785085964

namespace A320585

/-- `∩[A182986(n+1), A320584(n+1)]` -/
def P11058323995785085964.Spec : Prop :=
  ∀ n, (P11058323995785085964.a n : ℤ) = A320585 (n + 1)

end A320585

/-! ## A320585.P17839088292006247102

`∩[A251595(n+1), A320584(n+1)]`
-/

namespace A320585.P17839088292006247102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251595 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320584 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320585.P17839088292006247102

namespace A320585

/-- `∩[A251595(n+1), A320584(n+1)]` -/
def P17839088292006247102.Spec : Prop :=
  ∀ n, (P17839088292006247102.a n : ℤ) = A320585 (n + 1)

end A320585

/-! ## A320585.P5162548094992454957

`p?[n*A048766(A331045(n))]`
-/

namespace A320585.P5162548094992454957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A048766 (A331045 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A320585.P5162548094992454957

namespace A320585

/-- `p?[n*A048766(A331045(n))]` -/
def P5162548094992454957.Spec : Prop :=
  ∀ n, P5162548094992454957.a n = A320585 (n + 1)

end A320585

/-! ## A320585.P3321608049731373443

`filter[A320584(n+1), A001055(#)]`
-/

namespace A320585.P3321608049731373443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320584 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001055 (f1 j).toNat = 1) n)

end

end A320585.P3321608049731373443

namespace A320585

/-- `filter[A320584(n+1), A001055(#)]` -/
def P3321608049731373443.Spec : Prop :=
  ∀ n, P3321608049731373443.a n = A320585 (n + 1)

end A320585

/-! ## A320585.P2234349023945987674

`filter[A320584(n+1), A051953(#)]`
-/

namespace A320585.P2234349023945987674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320584 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A051953 (f1 j).toNat = 1) n)

end

end A320585.P2234349023945987674

namespace A320585

/-- `filter[A320584(n+1), A051953(#)]` -/
def P2234349023945987674.Spec : Prop :=
  ∀ n, P2234349023945987674.a n = A320585 (n + 1)

end A320585

/-! ## A320585.P12953235774649148896

`filter[A320584(n+1), A080339(#)]`
-/

namespace A320585.P12953235774649148896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320584 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A320585.P12953235774649148896

namespace A320585

/-- `filter[A320584(n+1), A080339(#)]` -/
def P12953235774649148896.Spec : Prop :=
  ∀ n, P12953235774649148896.a n = A320585 (n + 1)

end A320585

/-!
# A320586: Expansion of (1/(1 - x)) * Sum_{k>=1} k*x^k/(x^k + (1 - x)^k).

The programs for A320586, the canonical program `A320586.P17623586666106870199` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A320586 has offset 1).

The definition of A320586 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A320586.P17623586666106870199

`∑{#}[n, C(n+1, #+1)*A000593(#+1)]`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A320586

/-- `∑{#}[n, C(n+1, #+1)*A000593(#+1)]` -/
def P17623586666106870199.Spec : Prop :=
  ∀ n, P17623586666106870199.a n = A320586 (n + 1)

theorem P17623586666106870199.correct : P17623586666106870199.Spec := by
  intro n
  simp only [A320586, Nat.add_sub_cancel]

end A320586

/-! ## A320586.P13128379573999850382

`∑[A191825(n)-A129184(A150775(n))]`
-/

namespace A320586.P13128379573999850382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191825 n - A129184 (A150775 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A320586.P13128379573999850382

namespace A320586

/-- `∑[A191825(n)-A129184(A150775(n))]` -/
def P13128379573999850382.Spec : Prop :=
  ∀ n, P13128379573999850382.a n = A320586 (n + 1)

end A320586

/-! ## A320586.P1044577191920440677

`A188814(n+2)+A024417(A330796(n+1))`
-/

namespace A320586.P1044577191920440677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188814 (n + 2) + A024417 (A330796 (n + 1)).toNat

end

end A320586.P1044577191920440677

namespace A320586

/-- `A188814(n+2)+A024417(A330796(n+1))` -/
def P1044577191920440677.Spec : Prop :=
  ∀ n, P1044577191920440677.a n = A320586 (n + 1)

end A320586

/-!
# A320588: Derangements of {1,2,...,n} (n >= 2) in lexicographic order.

The programs for A320588, there is no canonical definition to state claims against.
-/

/-! ## A320588.P824459089135932500

`A030299(eq[0, A170942(n+1)]+1)`
-/

namespace A320588.P824459089135932500
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030299 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A320588.P824459089135932500

/-!
# A320589: Expansion of (1/(1 + x)) * Sum_{k>=1} k*x^k/(x^k + (1 + x)^k).

The programs for A320589, the canonical program `A320589.P6093485692802792048` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A320589 has offset 1).

The definition of A320589 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A320589.P6093485692802792048

`∑{#}[n, (-1)^(n+1-(#+1))*C(n+1, #+1)*A000593(#+1)]`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A320589

/-- `∑{#}[n, (-1)^(n+1-(#+1))*C(n+1, #+1)*A000593(#+1)]` -/
def P6093485692802792048.Spec : Prop :=
  ∀ n, P6093485692802792048.a n = (A320589 (n + 1) : ℚ)

end A320589

/-!
# A320590: Expansion of Product_{k>=1} 1/(1 - x^k/(1 + x)^k).

The programs for A320590, there is no canonical definition to state claims against.
-/

/-! ## A320590.P15642810942100932801

`A281425(n-A158388(n))+A281425(n)`
-/

namespace A320590.P15642810942100932801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281425 ((n : ℤ) - A158388 n).toNat + A281425 n

end

end A320590.P15642810942100932801

/-! ## A320590.P5495672837010428847

`∑{#}[n, (-1)^(n-#)*C(n, #)*A000070(#)]`
-/

namespace A320590.P5495672837010428847
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A000070 k : ℚ)

end

end A320590.P5495672837010428847

/-! ## A320590.P4692504355457947489

`A175804((∑[n]+1)%∑[n+1])`
-/

namespace A320590.P4692504355457947489
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175804 ((∑ j ∈ Finset.range (n + 1), f1 j + 1) % (∑ j ∈ Finset.range (n + 1), f2 j))

end

end A320590.P4692504355457947489

/-!
# A320591: Expansion of Product_{k>=1} (1 + x^k/(1 + x)^k).

The programs for A320591, there is no canonical definition to state claims against.
-/

/-! ## A320591.P9621070296466239334

`A380412(abs(1-n))+A380412(n)`
-/

namespace A320591.P9621070296466239334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380412 |1 - (n : ℤ)|.toNat + A380412 n

end

end A320591.P9621070296466239334

/-! ## A320591.P1433398470914862605

`∑{#}[n, (-1)^(n-#)*C(n, #)*A036469(#)]`
-/

namespace A320591.P1433398470914862605
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A036469 k : ℚ)

end

end A320591.P1433398470914862605

/-! ## A320591.P2754582344608251683

`A378622(∑[comp[A096508(n+1)]])`
-/

namespace A320591.P2754582344608251683
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096508 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378622 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A320591.P2754582344608251683

/-!
# A320592: Number of partitions of n with four parts in which no part occurs more than twice.

The programs for A320592, the canonical program `A320592.P4968678865321191799` is in `Seq.B000.C046`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A320592 has offset 6).

The definition of A320592 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A320592.P10949670443540118230

`ogf((1+x^2-x^4)/(1-x-x^2+2x^5-x^8-x^9+x^10))`
-/

namespace A320592.P10949670443540118230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 1, 0, -1] [1, -1, -1, 0, 0, 2, 0, 0, -1, -1, 1] n

end

end A320592.P10949670443540118230

namespace A320592

/-- `ogf((1+x^2-x^4)/(1-x-x^2+2x^5-x^8-x^9+x^10))` -/
def P10949670443540118230.Spec : Prop :=
  ∀ n, P10949670443540118230.a n = A320592 (n + 6)

end A320592

/-! ## A320592.P4968678865321191799

`floor(((n+6)^3+3*(n+6)²-48*(n+6)+144)/144-(n+6)%2*(n+6)/16)`

The canonical program, it is in `Seq.B000.C046`.
-/

namespace A320592

/-- `floor(((n+6)^3+3*(n+6)²-48*(n+6)+144)/144-(n+6)%2*(n+6)/16)` -/
def P4968678865321191799.Spec : Prop :=
  ∀ n, P4968678865321191799.a n = A320592 (n + 6)

theorem P4968678865321191799.correct : P4968678865321191799.Spec := by
  intro n
  simp only [A320592, Nat.add_sub_cancel]

end A320592

/-! ## A320592.P13166065097071864352

`A266769(n)-round((n^3+3*n²-9*n*n%2)/144)`
-/

namespace A320592.P13166065097071864352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266769 n - SequenceMachineLib.roundAway (((n ^ 3 + 3 * n ^ 2 : ℤ) - ((9 * n * (n % 2) : ℕ) : ℤ) : ℚ) / 144)

end

end A320592.P13166065097071864352

namespace A320592

/-- `A266769(n)-round((n^3+3*n²-9*n*n%2)/144)` -/
def P13166065097071864352.Spec : Prop :=
  ∀ n, P13166065097071864352.a n = A320592 (n + 6)

end A320592

/-! ## A320592.P4882590432271682318

`A266769(n)-A026810(n)`
-/

namespace A320592.P4882590432271682318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266769 n - A026810 n

end

end A320592.P4882590432271682318

namespace A320592

/-- `A266769(n)-A026810(n)` -/
def P4882590432271682318.Spec : Prop :=
  ∀ n, P4882590432271682318.a n = A320592 (n + 6)

end A320592

/-! ## A320592.P1848834827543480155

`∑[A008731(n)]-A026810(n)`
-/

namespace A320592.P1848834827543480155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008731 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A026810 n

end

end A320592.P1848834827543480155

namespace A320592

/-- `∑[A008731(n)]-A026810(n)` -/
def P1848834827543480155.Spec : Prop :=
  ∀ n, P1848834827543480155.a n = A320592 (n + 6)

end A320592

/-! ## A320592.P11027968618274553515

`A005232(n)-2*A026810(n)`
-/

namespace A320592.P11027968618274553515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005232 n - 2 * A026810 n

end

end A320592.P11027968618274553515

namespace A320592

/-- `A005232(n)-2*A026810(n)` -/
def P11027968618274553515.Spec : Prop :=
  ∀ n, P11027968618274553515.a n = A320592 (n + 6)

end A320592

/-! ## A320592.P5251815346173635434

`2*A266769(n)-A005232(n)`
-/

namespace A320592.P5251815346173635434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A266769 n - A005232 n

end

end A320592.P5251815346173635434

namespace A320592

/-- `2*A266769(n)-A005232(n)` -/
def P5251815346173635434.Spec : Prop :=
  ∀ n, P5251815346173635434.a n = A320592 (n + 6)

end A320592

/-! ## A320592.P13961045699998144694

`A001399(n)+∑[A005044(n+1)]`
-/

namespace A320592.P13961045699998144694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005044 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001399 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A320592.P13961045699998144694

namespace A320592

/-- `A001399(n)+∑[A005044(n+1)]` -/
def P13961045699998144694.Spec : Prop :=
  ∀ n, P13961045699998144694.a n = A320592 (n + 6)

end A320592

/-! ## A320592.P500295150892091775

`∑[2*A008731(n)-A008733(n)]`
-/

namespace A320592.P500295150892091775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008731 n - A008733 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A320592.P500295150892091775

namespace A320592

/-- `∑[2*A008731(n)-A008733(n)]` -/
def P500295150892091775.Spec : Prop :=
  ∀ n, P500295150892091775.a n = A320592 (n + 6)

end A320592

/-! ## A320592.P15858446856770129015

`∑[A008733(n)]-2*A026810(n)`
-/

namespace A320592.P15858446856770129015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008733 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2 * A026810 n

end

end A320592.P15858446856770129015

namespace A320592

/-- `∑[A008733(n)]-2*A026810(n)` -/
def P15858446856770129015.Spec : Prop :=
  ∀ n, P15858446856770129015.a n = A320592 (n + 6)

end A320592

/-! ## A320592.P15134150923610805420

`A001399(n)+A001400(n)-A025767(n)`
-/

namespace A320592.P15134150923610805420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001399 n + (A001400 n - A025767 n)

end

end A320592.P15134150923610805420

namespace A320592

/-- `A001399(n)+A001400(n)-A025767(n)` -/
def P15134150923610805420.Spec : Prop :=
  ∀ n, P15134150923610805420.a n = A320592 (n + 6)

end A320592

/-! ## A320592.P18038609072976659407

`A005044(n+1)+A005044(n)+A001400(n)`
-/

namespace A320592.P18038609072976659407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005044 (n + 1) + (A005044 n + A001400 n)

end

end A320592.P18038609072976659407

namespace A320592

/-- `A005044(n+1)+A005044(n)+A001400(n)` -/
def P18038609072976659407.Spec : Prop :=
  ∀ n, P18038609072976659407.a n = A320592 (n + 6)

end A320592

/-! ## A320592.P12245954665890266138

`A026810(n+2)+A001399(n)`
-/

namespace A320592.P12245954665890266138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026810 (n + 2) + A001399 n

end

end A320592.P12245954665890266138

namespace A320592

/-- `A026810(n+2)+A001399(n)` -/
def P12245954665890266138.Spec : Prop :=
  ∀ n, P12245954665890266138.a n = A320592 (n + 6)

end A320592

/-! ## A320592.P10665323710252638193

`A001400(n+1)+A001399(n)-A008642(n+1)`
-/

namespace A320592.P10665323710252638193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001400 (n + 1) + (A001399 n - A008642 (n + 1))

end

end A320592.P10665323710252638193

namespace A320592

/-- `A001400(n+1)+A001399(n)-A008642(n+1)` -/
def P10665323710252638193.Spec : Prop :=
  ∀ n, P10665323710252638193.a n = A320592 (n + 6)

end A320592

/-! ## A320592.P7826162803709266764

`A001400(n+2)-A086161(n+1)`
-/

namespace A320592.P7826162803709266764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001400 (n + 2) - A086161 (n + 1)

end

end A320592.P7826162803709266764

namespace A320592

/-- `A001400(n+2)-A086161(n+1)` -/
def P7826162803709266764.Spec : Prop :=
  ∀ n, P7826162803709266764.a n = A320592 (n + 6)

end A320592

/-! ## A320592.P618548277560590764

`A001400(n+2)-A008620(n+2)`
-/

namespace A320592.P618548277560590764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001400 (n + 2) - A008620 (n + 2)

end

end A320592.P618548277560590764

namespace A320592

/-- `A001400(n+2)-A008620(n+2)` -/
def P618548277560590764.Spec : Prop :=
  ∀ n, P618548277560590764.a n = A320592 (n + 6)

end A320592

/-! ## A320592.P8264863926947608490

`A069905(n+3)+A026810(n+2)`
-/

namespace A320592.P8264863926947608490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069905 (n + 3) + A026810 (n + 2)

end

end A320592.P8264863926947608490

namespace A320592

/-- `A069905(n+3)+A026810(n+2)` -/
def P8264863926947608490.Spec : Prop :=
  ∀ n, P8264863926947608490.a n = A320592 (n + 6)

end A320592

/-! ## A320592.P16272988398678015960

`A338200(n+3)-A069905(n+2)`
-/

namespace A320592.P16272988398678015960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338200 (n + 3) - A069905 (n + 2)

end

end A320592.P16272988398678015960

namespace A320592

/-- `A338200(n+3)-A069905(n+2)` -/
def P16272988398678015960.Spec : Prop :=
  ∀ n, P16272988398678015960.a n = A320592 (n + 6)

end A320592

/-! ## A320592.P9736808592176070515

`∑[A008679(2*n)+A005044(n+1)]`
-/

namespace A320592.P9736808592176070515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008679 (2 * n) + A005044 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A320592.P9736808592176070515

namespace A320592

/-- `∑[A008679(2*n)+A005044(n+1)]` -/
def P9736808592176070515.Spec : Prop :=
  ∀ n, P9736808592176070515.a n = A320592 (n + 6)

end A320592

/-! ## A320592.P3158967428214873024

`A338200(n+3)-A005044(2*n+1)`
-/

namespace A320592.P3158967428214873024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338200 (n + 3) - A005044 (2 * n + 1)

end

end A320592.P3158967428214873024

namespace A320592

/-- `A338200(n+3)-A005044(2*n+1)` -/
def P3158967428214873024.Spec : Prop :=
  ∀ n, P3158967428214873024.a n = A320592 (n + 6)

end A320592

/-!
# A320593: Number of partitions of n with five parts in which no part occurs more than twice.

The programs for A320593, the canonical program `A320593.P17436642506566746286` is in `Seq.B000.C046`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A320593 has offset 9).

The definition of A320593 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A320593.P17436642506566746286

`ogf((1+x-x^5)/(1-x-x^2+x^5+x^6+x^7-x^8-x^9-x^10+x^13+x^14-x^15))`

The canonical program, it is in `Seq.B000.C046`.
-/

namespace A320593

/-- `ogf((1+x-x^5)/(1-x-x^2+x^5+x^6+x^7-x^8-x^9-x^10+x^13+x^14-x^15))` -/
def P17436642506566746286.Spec : Prop :=
  ∀ n, P17436642506566746286.a n = A320593 (n + 9)

theorem P17436642506566746286.correct : P17436642506566746286.Spec := by
  intro n
  simp only [A320593, Nat.add_sub_cancel]

end A320593

/-! ## A320593.P5739706294827655604

`∑[A029032(n)]-A026811(n)`
-/

namespace A320593.P5739706294827655604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029032 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A026811 n

end

end A320593.P5739706294827655604

namespace A320593

/-- `∑[A029032(n)]-A026811(n)` -/
def P5739706294827655604.Spec : Prop :=
  ∀ n, P5739706294827655604.a n = A320593 (n + 9)

end A320593

/-! ## A320593.P15235414425207337569

`A001400(n)+A001401(n)-A008667(n)`
-/

namespace A320593.P15235414425207337569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001400 n + (A001401 n - A008667 n)

end

end A320593.P15235414425207337569

namespace A320593

/-- `A001400(n)+A001401(n)-A008667(n)` -/
def P15235414425207337569.Spec : Prop :=
  ∀ n, P15235414425207337569.a n = A320593 (n + 9)

end A320593

/-! ## A320593.P12555326008546159789

`∑[A266755(n)+A008667(n)]-A008667(n)`
-/

namespace A320593.P12555326008546159789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266755 n + A008667 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A008667 n

end

end A320593.P12555326008546159789

namespace A320593

/-- `∑[A266755(n)+A008667(n)]-A008667(n)` -/
def P12555326008546159789.Spec : Prop :=
  ∀ n, P12555326008546159789.a n = A320593 (n + 9)

end A320593

/-! ## A320593.P9893055866200909331

`A026811(n+4)+A001400(n)`
-/

namespace A320593.P9893055866200909331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026811 (n + 4) + A001400 n

end

end A320593.P9893055866200909331

namespace A320593

/-- `A026811(n+4)+A001400(n)` -/
def P9893055866200909331.Spec : Prop :=
  ∀ n, P9893055866200909331.a n = A320593 (n + 9)

end A320593

/-! ## A320593.P1001489773831448981

`A026811(A157532(n+1)+1+n)+∑[A266755(n)]`
-/

namespace A320593.P1001489773831448981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266755 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026811 (A157532 (n + 1) + 1 + (n : ℤ)).toNat + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A320593.P1001489773831448981

namespace A320593

/-- `A026811(A157532(n+1)+1+n)+∑[A266755(n)]` -/
def P1001489773831448981.Spec : Prop :=
  ∀ n, P1001489773831448981.a n = A320593 (n + 9)

end A320593

/-! ## A320593.P8910957839294975051

`A266768(2*n+3)+A001400(n)`
-/

namespace A320593.P8910957839294975051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266768 (2 * n + 3) + A001400 n

end

end A320593.P8910957839294975051

namespace A320593

/-- `A266768(2*n+3)+A001400(n)` -/
def P8910957839294975051.Spec : Prop :=
  ∀ n, P8910957839294975051.a n = A320593 (n + 9)

end A320593

/-! ## A320593.P8794290165642433274

`record[A001401(n)-record[A005044(n)]]`
-/

namespace A320593.P8794290165642433274
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005044 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001401 n - f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A320593.P8794290165642433274

namespace A320593

/-- `record[A001401(n)-record[A005044(n)]]` -/
def P8794290165642433274.Spec : Prop :=
  ∀ n, P8794290165642433274.a n = A320593 (n + 9)

end A320593

/-! ## A320593.P14572471464939895121

`A001304(n+1)+A026811(n+1)-A008669(n+1)`
-/

namespace A320593.P14572471464939895121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001304 (n + 1) + (A026811 (n + 1) - A008669 (n + 1))

end

end A320593.P14572471464939895121

namespace A320593

/-- `A001304(n+1)+A026811(n+1)-A008669(n+1)` -/
def P14572471464939895121.Spec : Prop :=
  ∀ n, P14572471464939895121.a n = A320593 (n + 9)

end A320593

/-! ## A320593.P4377210117643434626

`A072233(A167499(n+3))+A001400(n)`
-/

namespace A320593.P4377210117643434626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072233 (A167499 (n + 3)).toNat + A001400 n

end

end A320593.P4377210117643434626

namespace A320593

/-- `A072233(A167499(n+3))+A001400(n)` -/
def P4377210117643434626.Spec : Prop :=
  ∀ n, P4377210117643434626.a n = A320593 (n + 9)

end A320593

/-!
# A320594: Number of partitions of n with six parts in which no part occurs more than twice.

The programs for A320594, there is no canonical definition to state claims against.
-/

/-! ## A320594.P10541343201075302075

`A266775(n)+A064415(A000108(n))`
-/

namespace A320594.P10541343201075302075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266775 n + A064415 (A000108 n).toNat

end

end A320594.P10541343201075302075

/-! ## A320594.P9860990778224234454

`A212214(n)+A001222(A214724(n))`
-/

namespace A320594.P9860990778224234454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212214 n + A001222 (A214724 n).toNat

end

end A320594.P9860990778224234454

/-! ## A320594.P16937554080283734447

`xor(A008442(A318419(n+1)), A194803(n))`
-/

namespace A320594.P16937554080283734447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A008442 (A318419 (n + 1)).toNat) (A194803 n)

end

end A320594.P16937554080283734447

/-! ## A320594.P15392962437207405759

`A070082(A002996(n+1))`
-/

namespace A320594.P15392962437207405759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070082 (A002996 (n + 1)).toNat

end

end A320594.P15392962437207405759

/-! ## A320594.P1622920874529101698

`A163301(A056768(n+1))`
-/

namespace A320594.P1622920874529101698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163301 (A056768 (n + 1)).toNat

end

end A320594.P1622920874529101698

/-!
# A320595: Number of partitions of n with seven parts in which no part occurs more than twice.

The programs for A320595, there is no canonical definition to state claims against.
-/

/-! ## A320595.P4332385192305429618

`A100617((2*n+1)*A336135(n))`
-/

namespace A320595.P4332385192305429618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100617 ((2 * n + 1 : ℤ) * A336135 n).toNat

end

end A320595.P4332385192305429618

/-! ## A320595.P17688246430093866001

`A165766(A000627(n+1))+∑[A333147(n)]`
-/

namespace A320595.P17688246430093866001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333147 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165766 (A000627 (n + 1)).toNat + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A320595.P17688246430093866001

/-! ## A320595.P3330340451804676927

`A003003(A261203(n))`
-/

namespace A320595.P3330340451804676927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003003 (A261203 n).toNat

end

end A320595.P3330340451804676927

/-! ## A320595.P9477660751616927243

`A383519(A110725(n))`
-/

namespace A320595.P9477660751616927243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383519 (A110725 n).toNat

end

end A320595.P9477660751616927243

/-! ## A320595.P18298781920553306583

`A370422(A241728(n+1))`
-/

namespace A320595.P18298781920553306583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370422 (A241728 (n + 1 + 55)).toNat

end

end A320595.P18298781920553306583

/-!
# A320596: Number of partitions of n with eight parts in which no part occurs more than twice.

The programs for A320596, there is no canonical definition to state claims against.
-/

/-! ## A320596.P7211227616699079885

`A123068(A008632(n))+A008632(n)`
-/

namespace A320596.P7211227616699079885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123068 (A008632 n).toNat + A008632 n

end

end A320596.P7211227616699079885

/-! ## A320596.P9037245344108267559

`A123068(A008638(n))+A008638(n)`
-/

namespace A320596.P9037245344108267559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123068 (A008638 n).toNat + A008638 n

end

end A320596.P9037245344108267559

/-! ## A320596.P9523244579711403122

`A341913(n)+A123068(A341913(n))`
-/

namespace A320596.P9523244579711403122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341913 (n + 45) + A123068 (A341913 (n + 45)).toNat

end

end A320596.P9523244579711403122

/-! ## A320596.P562179542534922574

`A185043(n)+A004273(∏{e}[3^n, A309058(#)])`
-/

namespace A320596.P562179542534922574
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185043 n + A004273 (∏ p ∈ Nat.primeFactors (f1 n), A309058 (Nat.factorization (f1 n) p)).toNat

end

end A320596.P562179542534922574

/-! ## A320596.P17348543780138732196

`A326597(n)+A004273(∏{e}[3^n, A309058(#)])`
-/

namespace A320596.P17348543780138732196
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326597 n + A004273 (∏ p ∈ Nat.primeFactors (f1 n), A309058 (Nat.factorization (f1 n) p)).toNat

end

end A320596.P17348543780138732196

/-!
# A320597: Number of partitions of n with nine parts in which no part occurs more than twice.

The programs for A320597, there is no canonical definition to state claims against.
-/

/-! ## A320597.P14230951783404882907

`A227566(n)-A025466(A003724(n))`
-/

namespace A320597.P14230951783404882907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227566 (n + 61) - A025466 (A003724 n).toNat

end

end A320597.P14230951783404882907

/-! ## A320597.P7944839651446062341

`A227566(n)-A122840(A006882(n))`
-/

namespace A320597.P7944839651446062341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227566 (n + 61) - A122840 (A006882 n).toNat

end

end A320597.P7944839651446062341

/-! ## A320597.P8540872233328244801

`A000196(A208742(n+1)+A032195(n))`
-/

namespace A320597.P8540872233328244801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A208742 (n + 1) + A032195 (n + 10)).toNat

end

end A320597.P8540872233328244801

/-! ## A320597.P9096833058711171916

`A227566(n)-A185284(A055670(n+1))`
-/

namespace A320597.P9096833058711171916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227566 (n + 61) - A185284 (A055670 (n + 1)).toNat

end

end A320597.P9096833058711171916

/-!
# A320598: Number of partitions of n with ten parts in which no part occurs more than twice.

The programs for A320598, there is no canonical definition to state claims against.
-/

/-! ## A320598.P13077534098895853917

`A227567(n)-A184964(A091378(n))`
-/

namespace A320598.P13077534098895853917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227567 (n + 75) - A184964 (A091378 n).toNat

end

end A320598.P13077534098895853917

/-! ## A320598.P8497358019289801234

`A227567(n)-A184964(A060854(n+1))`
-/

namespace A320598.P8497358019289801234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227567 (n + 75) - A184964 (A060854 (n + 1)).toNat

end

end A320598.P8497358019289801234

/-! ## A320598.P11844501803571355649

`A227567(n)-A184964(A248011(n+1))`
-/

namespace A320598.P11844501803571355649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227567 (n + 75) - A184964 (A248011 (n + 1)).toNat

end

end A320598.P11844501803571355649

/-!
# A320599: Numbers k such that 4k + 1 and 8k + 1 are both primes.

The programs for A320599, there is no canonical definition to state claims against.
-/

/-! ## A320599.P566620548136832539

`floor(A098025(n+1)/4)`
-/

namespace A320599.P566620548136832539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A098025 (n + 1) : ℚ) / 4⌋

end

end A320599.P566620548136832539

/-! ## A320599.P16565100332333627437

`floor(p?[A186294(n+1)]/4)`
-/

namespace A320599.P16565100332333627437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186294 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ) / 4⌋

end

end A320599.P16565100332333627437

/-! ## A320599.P132882445133707818

`∩[A005098(n+1), A005123(n+1)]`
-/

namespace A320599.P132882445133707818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005098 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005123 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A320599.P132882445133707818

/-! ## A320599.P5570201752632985678

`A103391(A098025(n+1)-6)`
-/

namespace A320599.P5570201752632985678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103391 (A098025 (n + 1) - 6).toNat

end

end A320599.P5570201752632985678

/-! ## A320599.P10902952671251561191

`eq[A037039(2*(n+1)), A053193(2*(n+1))]+1`
-/

namespace A320599.P10902952671251561191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037039 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053193 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A320599.P10902952671251561191

/-! ## A320599.P14228757398616702664

`eq[A057033(2*(n+1)), A264527(2*n+3)]+1`
-/

namespace A320599.P14228757398616702664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057033 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264527 (2 * n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A320599.P14228757398616702664

/-! ## A320599.P7390556238063692274

`A061395(p?[A073846(A123998(n+1))])`
-/

namespace A320599.P7390556238063692274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (A123998 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A320599.P7390556238063692274

/-! ## A320599.P5142631154686625241

`A002265(A098025(n+1))`
-/

namespace A320599.P5142631154686625241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A098025 (n + 1)).toNat

end

end A320599.P5142631154686625241

