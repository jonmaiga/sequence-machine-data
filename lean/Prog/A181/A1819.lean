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
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C047
import Seq.B000.C049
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
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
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
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A181900: a(n) = n * A022998(n).

The programs for A181900, the canonical program `A181900.P12304309937606305492` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A181900 has offset 0).

The definition of A181900 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*A022998(n)` (program `A181900.P12304309937606305492`, by `A181900.P12304309937606305492.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A181900.P16153872492282152182

`n²*(1+(n+1)%2)`
-/

namespace A181900.P16153872492282152182
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 * (1 + (n + 1) % 2)

end

end A181900.P16153872492282152182

namespace A181900

/-- `n²*(1+(n+1)%2)` -/
def P16153872492282152182.Spec : Prop :=
  ∀ n, (P16153872492282152182.a n : ℤ) = A181900 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16153872492282152182.correct : P16153872492282152182.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A181900] [A181900.P16153872492282152182.a, A181900.P12304309937606305492.a] [A022998, A022998.P6062845442791183064.a]

end A181900

/-! ## A181900.P3302459422192295646

`n²*(3+(-1)^n)/2`
-/

namespace A181900.P3302459422192295646
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) * (3 + (-1) ^ n) : ℚ) / 2

end

end A181900.P3302459422192295646

namespace A181900

/-- `n²*(3+(-1)^n)/2` -/
def P3302459422192295646.Spec : Prop :=
  ∀ n, P3302459422192295646.a n = (A181900 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3302459422192295646.correct : P3302459422192295646.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A181900] [A181900.P3302459422192295646.a, A181900.P12304309937606305492.a] [A022998, A022998.P6062845442791183064.a]

end A181900

/-! ## A181900.P13340076416329117082

`ogf((x+8x^2+6x^3+8x^4+x^5)/(1-3x^2+3x^4-x^6))`
-/

namespace A181900.P13340076416329117082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 8, 6, 8, 1] [1, 0, -3, 0, 3, 0, -1] n

end

end A181900.P13340076416329117082

namespace A181900

/-- `ogf((x+8x^2+6x^3+8x^4+x^5)/(1-3x^2+3x^4-x^6))` -/
def P13340076416329117082.Spec : Prop :=
  ∀ n, P13340076416329117082.a n = A181900 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13340076416329117082.correct : P13340076416329117082.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A181900] [A181900.P13340076416329117082.a, A181900.P12304309937606305492.a] [A022998, A022998.P6062845442791183064.a]

end A181900

/-! ## A181900.P8179674802536147828

`3*a(n-2)-3*a(n-4)+a(n-6)` with `a(0)=0, a(1)=1, a(2)=8, a(3)=9, a(4)=32, a(5)=25`
-/

namespace A181900.P8179674802536147828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 8, 9, 32, 25] fun n a =>
  3 * a (n - 2) - 3 * a (n - 4) + a (n - 6)

end

end A181900.P8179674802536147828

namespace A181900

/-- `3*a(n-2)-3*a(n-4)+a(n-6)` -/
def P8179674802536147828.Spec : Prop :=
  ∀ n, P8179674802536147828.a n = A181900 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8179674802536147828.correct : P8179674802536147828.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A181900] [A181900.P8179674802536147828.a, A181900.P12304309937606305492.a] [A022998, A022998.P6062845442791183064.a]

end A181900

/-! ## A181900.P12304309937606305492

`n*A022998(n)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A181900

/-- `n*A022998(n)` -/
def P12304309937606305492.Spec : Prop :=
  ∀ n, P12304309937606305492.a n = A181900 n

theorem P12304309937606305492.correct : P12304309937606305492.Spec := by
  intro n
  simp only [A181900]

end A181900

/-! ## A181900.P5942542586928885811

`n²*gcd(2, n)`
-/

namespace A181900.P5942542586928885811
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 * Nat.gcd 2 n

end

end A181900.P5942542586928885811

namespace A181900

/-- `n²*gcd(2, n)` -/
def P5942542586928885811.Spec : Prop :=
  ∀ n, (P5942542586928885811.a n : ℤ) = A181900 n

end A181900

/-! ## A181900.P18081666210434141523

`(2-n%2)*n²`
-/

namespace A181900.P18081666210434141523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - ((n % 2 : ℕ) : ℤ)) * (n ^ 2 : ℤ)

end

end A181900.P18081666210434141523

namespace A181900

/-- `(2-n%2)*n²` -/
def P18081666210434141523.Spec : Prop :=
  ∀ n, P18081666210434141523.a n = A181900 n

/-- Found by the tactic `unfold_references`. -/
theorem P18081666210434141523.correct : P18081666210434141523.Spec := by
  intro n
  simp only [A181900, Nat.add_sub_cancel, A181900.P18081666210434141523.a, A181900.P12304309937606305492.a, A022998, A022998.P6062845442791183064.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A181900

/-! ## A181900.P6213877168160654673

`(2-and(1, n))*n²`
-/

namespace A181900.P6213877168160654673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - (Nat.land 1 n : ℤ)) * (n ^ 2 : ℤ)

end

end A181900.P6213877168160654673

namespace A181900

/-- `(2-and(1, n))*n²` -/
def P6213877168160654673.Spec : Prop :=
  ∀ n, P6213877168160654673.a n = A181900 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6213877168160654673.correct : P6213877168160654673.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A181900] [A181900.P6213877168160654673.a, A181900.P12304309937606305492.a] [A022998, A022998.P6062845442791183064.a]

end A181900

/-! ## A181900.P11328670862226325943

`n*fo[lcm(2, n)/2]`
-/

namespace A181900.P11328670862226325943
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 n : ℚ) / 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * SequenceMachineLib.nth (fun j => f1 j = (n : ℚ)) 0

end

end A181900.P11328670862226325943

namespace A181900

/-- `n*fo[lcm(2, n)/2]` -/
def P11328670862226325943.Spec : Prop :=
  ∀ n, (P11328670862226325943.a n : ℤ) = A181900 n

end A181900

/-! ## A181900.P11417836391292854230

`abs(or(n, -2))*n²`
-/

namespace A181900.P11417836391292854230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor (n : ℤ) (-2)| * (n ^ 2 : ℤ)

end

end A181900.P11417836391292854230

namespace A181900

/-- `abs(or(n, -2))*n²` -/
def P11417836391292854230.Spec : Prop :=
  ∀ n, P11417836391292854230.a n = A181900 n

end A181900

/-! ## A181900.P8131425114345494052

`-(n²*or(n, -2))`
-/

namespace A181900.P8131425114345494052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((n ^ 2 : ℤ) * Int.lor (n : ℤ) (-2))

end

end A181900.P8131425114345494052

namespace A181900

/-- `-(n²*or(n, -2))` -/
def P8131425114345494052.Spec : Prop :=
  ∀ n, P8131425114345494052.a n = A181900 n

end A181900

/-! ## A181900.P15075302139503691897

`n*n*(2-and(1, n))`
-/

namespace A181900.P15075302139503691897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((n : ℤ) * (2 - (Nat.land 1 n : ℤ)))

end

end A181900.P15075302139503691897

namespace A181900

/-- `n*n*(2-and(1, n))` -/
def P15075302139503691897.Spec : Prop :=
  ∀ n, P15075302139503691897.a n = A181900 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15075302139503691897.correct : P15075302139503691897.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A181900] [A181900.P15075302139503691897.a, A181900.P12304309937606305492.a] [A022998, A022998.P6062845442791183064.a]

end A181900

/-! ## A181900.P14618219141671241408

`gcd(n*2*n, n^3)`
-/

namespace A181900.P14618219141671241408
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (n * (2 * n)) (n ^ 3)

end

end A181900.P14618219141671241408

namespace A181900

/-- `gcd(n*2*n, n^3)` -/
def P14618219141671241408.Spec : Prop :=
  ∀ n, (P14618219141671241408.a n : ℤ) = A181900 n

end A181900

/-! ## A181900.P569778209068669530

`(and(1, n+1)+1)*n²`
-/

namespace A181900.P569778209068669530
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.land 1 (n + 1) + 1) * n ^ 2

end

end A181900.P569778209068669530

namespace A181900

/-- `(and(1, n+1)+1)*n²` -/
def P569778209068669530.Spec : Prop :=
  ∀ n, (P569778209068669530.a n : ℤ) = A181900 n

end A181900

/-! ## A181900.P684602485957511422

`n²*val(2*or(2, n), 2)`
-/

namespace A181900.P684602485957511422
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 * SequenceMachineLib.valuation (2 * Nat.lor 2 n) 2

end

end A181900.P684602485957511422

namespace A181900

/-- `n²*val(2*or(2, n), 2)` -/
def P684602485957511422.Spec : Prop :=
  ∀ n, (P684602485957511422.a n : ℤ) = A181900 n

end A181900

/-! ## A181900.P13815408927407910544

`(or(1, n)-(n-1))*n²`
-/

namespace A181900.P13815408927407910544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.lor 1 n : ℤ) - ((n : ℤ) - 1)) * (n ^ 2 : ℤ)

end

end A181900.P13815408927407910544

namespace A181900

/-- `(or(1, n)-(n-1))*n²` -/
def P13815408927407910544.Spec : Prop :=
  ∀ n, P13815408927407910544.a n = A181900 n

end A181900

/-! ## A181900.P298924722003199932

`n²*Δ[or(1, n+1)]!`
-/

namespace A181900.P298924722003199932
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 * Nat.factorial ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A181900.P298924722003199932

namespace A181900

/-- `n²*Δ[or(1, n+1)]!` -/
def P298924722003199932.Spec : Prop :=
  ∀ n, (P298924722003199932.a n : ℤ) = A181900 n

end A181900

/-! ## A181900.P13756291963868482774

`n²*runs[floor(2*n/3)]`
-/

namespace A181900.P13756291963868482774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n : ℚ) / 3⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 * (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n)

end

end A181900.P13756291963868482774

namespace A181900

/-- `n²*runs[floor(2*n/3)]` -/
def P13756291963868482774.Spec : Prop :=
  ∀ n, (P13756291963868482774.a n : ℤ) = A181900 n

end A181900

/-! ## A181900.P12460891684784547015

`n*n*(and(1, n+1)+1)`
-/

namespace A181900.P12460891684784547015
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (n * (Nat.land 1 (n + 1) + 1))

end

end A181900.P12460891684784547015

namespace A181900

/-- `n*n*(and(1, n+1)+1)` -/
def P12460891684784547015.Spec : Prop :=
  ∀ n, (P12460891684784547015.a n : ℤ) = A181900 n

end A181900

/-! ## A181900.P687293447747565827

`2*n*n/C(2, and(1, n))`
-/

namespace A181900.P687293447747565827
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n : ℚ) * ((n : ℚ) / (Nat.choose 2 (Nat.land 1 n) : ℚ))

end

end A181900.P687293447747565827

namespace A181900

/-- `2*n*n/C(2, and(1, n))` -/
def P687293447747565827.Spec : Prop :=
  ∀ n, P687293447747565827.a n = (A181900 n : ℚ)

end A181900

/-!
# A181901: a(n) = least positive integer m such that 2(s_k)^2 for k=1,...,n are pairwise distinct modulo m where s_k = Sum_{j=1..k} (-1)^(k-j)*p_j and p_j is the j-th prime.

The programs for A181901, there is no canonical definition to state claims against.
-/

/-! ## A181901.P3548298200179223981

`(char[1]+1)*A387959(n+1)`
-/

namespace A181901.P3548298200179223981
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((if ∃ j, f1 j = n then 1 else 0) + 1 : ℕ) : ℤ) * A387959 (n + 1)

end

end A181901.P3548298200179223981

/-! ## A181901.P9134893135983014437

`A387959(n+1)*A373565(n)`
-/

namespace A181901.P9134893135983014437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387959 (n + 1) * A373565 n

end

end A181901.P9134893135983014437

/-! ## A181901.P3916898747340296734

`A022998(A387959(1+n))`
-/

namespace A181901.P3916898747340296734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022998 (A387959 (1 + n)).toNat

end

end A181901.P3916898747340296734

/-! ## A181901.P6386783325389602524

`lt[A353860(n), A098847(A025429(n+4))]`
-/

namespace A181901.P6386783325389602524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353860 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098847 (A025429 (n + 4)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A181901.P6386783325389602524

/-! ## A181901.P9611024021275381413

`A223925(A387959(n+1))`
-/

namespace A181901.P9611024021275381413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223925 (A387959 (n + 1)).toNat

end

end A181901.P9611024021275381413

/-!
# A181902: Numbers k such that the k-th triangular number is prime or the arithmetic mean of 2 successive primes.

The programs for A181902, there is no canonical definition to state claims against.
-/

/-! ## A181902.P8342572480541226061

`round(sqrt(A298077(n%a(n-1))))` with `a(0)=2`
-/

namespace A181902.P8342572480541226061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  SequenceMachineLib.roundAway (Real.sqrt (A298077 (Int.tmod (n : ℤ) (a (n - 1))).toNat : ℝ))

end

end A181902.P8342572480541226061

/-! ## A181902.P11135957301198224326

`floor(sqrt(A298077((n-1)%a(n-1)+1)))` with `a(0)=2`
-/

namespace A181902.P11135957301198224326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  Int.sqrt (A298077 (Int.tmod ((n : ℤ) - 1) (a (n - 1)) + 1).toNat)

end

end A181902.P11135957301198224326

/-! ## A181902.P12895390869725564878

`record[A175892(A078444(n+1))]`
-/

namespace A181902.P12895390869725564878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175892 (A078444 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A181902.P12895390869725564878

/-! ## A181902.P8047753813253680732

`record[A050873(A078444(n+1)+1)]`
-/

namespace A181902.P8047753813253680732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050873 (A078444 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A181902.P8047753813253680732

/-! ## A181902.P8559209976675168750

`record[gcd(n+2, A347136(A065384(n+2)))]`
-/

namespace A181902.P8559209976675168750
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 2 : ℤ) (A347136 (A065384 (n + 2)).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A181902.P8559209976675168750

/-!
# A181903: a(n)=(A210686(n)-1)/30.

The programs for A181903, there is no canonical definition to state claims against.
-/

/-! ## A181903.P14889508688791992281

`(A210686(n+1)-1)/30`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A181903.P14889508688791992281
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A210686 (n + 1) - 1 : ℚ) / 30

end

end A181903.P14889508688791992281

/-! ## A181903.P1922163036486230005

`A263311(1+n)/5`
-/

namespace A181903.P1922163036486230005
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A263311 (1 + n) : ℚ) / 5

end

end A181903.P1922163036486230005

/-! ## A181903.P3467577093472218022

`floor(A210686(n+1)/30)`
-/

namespace A181903.P3467577093472218022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A210686 (n + 1) : ℚ) / 30⌋

end

end A181903.P3467577093472218022

/-! ## A181903.P5112816454517367137

`floor(A263311(comp[49*n])/5)`
-/

namespace A181903.P5112816454517367137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  49 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A263311 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) : ℚ) / 5⌋

end

end A181903.P5112816454517367137

/-! ## A181903.P5932191325679030640

`round(A210686(Δ[n²]-n)/6)/5`
-/

namespace A181903.P5932191325679030640
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.roundAway ((A210686 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat : ℚ) / 6) : ℚ) / 5

end

end A181903.P5932191325679030640

/-!
# A181904: a(n) = 2*(4^n - 1) / A027760(n).

The programs for A181904, the canonical program `A181904.P11788640710285973566` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A181904 has offset 1).

The definition of A181904 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A027760, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A181904.P11788640710285973566

`2*(4^(n+1)-1)/A027760(n+1)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A181904

/-- `2*(4^(n+1)-1)/A027760(n+1)` -/
def P11788640710285973566.Spec : Prop :=
  ∀ n, P11788640710285973566.a n = (A181904 (n + 1) : ℚ)

end A181904

/-! ## A181904.P16363835435520385066

`(A000302(n+1)-1)/A141459(n+1)`
-/

namespace A181904.P16363835435520385066
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000302 (n + 1) - 1 : ℚ) / (A141459 (n + 1) : ℚ)

end

end A181904.P16363835435520385066

namespace A181904

/-- `(A000302(n+1)-1)/A141459(n+1)` -/
def P16363835435520385066.Spec : Prop :=
  ∀ n, P16363835435520385066.a n = (A181904 (n + 1) : ℚ)

end A181904

/-! ## A181904.P14961086083156263704

`A000225(2*(n+1))/A141459(n+1)`
-/

namespace A181904.P14961086083156263704
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000225 (2 * (n + 1)) : ℚ) / (A141459 (n + 1) : ℚ)

end

end A181904.P14961086083156263704

namespace A181904

/-- `A000225(2*(n+1))/A141459(n+1)` -/
def P14961086083156263704.Spec : Prop :=
  ∀ n, P14961086083156263704.a n = (A181904 (n + 1) : ℚ)

end A181904

/-! ## A181904.P14741961663709044442

`∑[A002023(n)]/A141056(n+1)`
-/

namespace A181904.P14741961663709044442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002023 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A141056 (n + 1) : ℚ)

end

end A181904.P14741961663709044442

namespace A181904

/-- `∑[A002023(n)]/A141056(n+1)` -/
def P14741961663709044442.Spec : Prop :=
  ∀ n, P14741961663709044442.a n = (A181904 (n + 1) : ℚ)

end A181904

/-! ## A181904.P17777905641346119820

`floor(A267890(n+1)/A027760(n+1))`
-/

namespace A181904.P17777905641346119820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A267890 (n + 1) : ℚ) / (A027760 (n + 1) : ℚ)⌋

end

end A181904.P17777905641346119820

namespace A181904

/-- `floor(A267890(n+1)/A027760(n+1))` -/
def P17777905641346119820.Spec : Prop :=
  ∀ n, P17777905641346119820.a n = A181904 (n + 1)

end A181904

/-!
# A181905: Expansion of (b(q^3)^3 - b(q)^3) / 9 in powers of q where b() is a cubic AGM theta function.

The programs for A181905, the canonical program `A181905.P12782552284517024142` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A181905 has offset 1).

The definition of A181905 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1107 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A181905.P10426132856424165091

`A049347(n)*A106402(n+1)`
-/

namespace A181905.P10426132856424165091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049347 n * A106402 (n + 1)

end

end A181905.P10426132856424165091

namespace A181905

/-- `A049347(n)*A106402(n+1)` -/
def P10426132856424165091.Spec : Prop :=
  ∀ n, P10426132856424165091.a n = A181905 (n + 1)

end A181905

/-! ## A181905.P1124829761478255214

`abs(A010892(n))*A103440(n+1)`
-/

namespace A181905.P1124829761478255214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A010892 n| * A103440 (n + 1)

end

end A181905.P1124829761478255214

namespace A181905

/-- `abs(A010892(n))*A103440(n+1)` -/
def P1124829761478255214.Spec : Prop :=
  ∀ n, P1124829761478255214.a n = A181905 (n + 1)

end A181905

/-! ## A181905.P5040192002900275466

`A049347(n)²*A103440(n+1)`
-/

namespace A181905.P5040192002900275466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049347 n ^ 2 * A103440 (n + 1)

end

end A181905.P5040192002900275466

namespace A181905

/-- `A049347(n)²*A103440(n+1)` -/
def P5040192002900275466.Spec : Prop :=
  ∀ n, P5040192002900275466.a n = A181905 (n + 1)

end A181905

/-! ## A181905.P14085284785834124298

`char[A032766(n)]*A103440(n+1)`
-/

namespace A181905.P14085284785834124298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A103440 (n + 1)

end

end A181905.P14085284785834124298

namespace A181905

/-- `char[A032766(n)]*A103440(n+1)` -/
def P14085284785834124298.Spec : Prop :=
  ∀ n, P14085284785834124298.a n = A181905 (n + 1)

end A181905

/-! ## A181905.P5902002721767183674

`(1-A022003(n))*A103440(n+1)`
-/

namespace A181905.P5902002721767183674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A022003 n) * A103440 (n + 1)

end

end A181905.P5902002721767183674

namespace A181905

/-- `(1-A022003(n))*A103440(n+1)` -/
def P5902002721767183674.Spec : Prop :=
  ∀ n, P5902002721767183674.a n = A181905 (n + 1)

end A181905

/-! ## A181905.P12782552284517024142

`∑{d}[A162397(n+1), #*A162397(#)]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A181905

/-- `∑{d}[A162397(n+1), #*A162397(#)]` -/
def P12782552284517024142.Spec : Prop :=
  ∀ n, P12782552284517024142.a n = A181905 (n + 1)

theorem P12782552284517024142.correct : P12782552284517024142.Spec := by
  intro n
  simp only [A181905, Nat.add_sub_cancel]

end A181905

/-! ## A181905.P17613161236204160206

`A103440(n+1)-A103440(n+1)%A106402(n+1)`
-/

namespace A181905.P17613161236204160206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103440 (n + 1) - Int.tmod (A103440 (n + 1)) (A106402 (n + 1))

end

end A181905.P17613161236204160206

namespace A181905

/-- `A103440(n+1)-A103440(n+1)%A106402(n+1)` -/
def P17613161236204160206.Spec : Prop :=
  ∀ n, P17613161236204160206.a n = A181905 (n + 1)

end A181905

/-!
# A181914: Number of And/Or trees with n internal nodes that compute the Boolean value True.

The programs for A181914, there is no canonical definition to state claims against.
-/

/-! ## A181914.P8040365017121190666

`(n+1)*2^(n+1)*A196148(n)`
-/

namespace A181914.P8040365017121190666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * ((2 ^ (n + 1) : ℤ) * A196148 n)

end

end A181914.P8040365017121190666

/-! ## A181914.P12586381885351478118

`∑[2*A001792(n)]*A196148(n)`
-/

namespace A181914.P12586381885351478118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001792 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A196148 n

end

end A181914.P12586381885351478118

/-! ## A181914.P14918063407721744754

`(A003261(1+n)+1)*A196148(n)`
-/

namespace A181914.P14918063407721744754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A003261 (1 + n) + 1) * A196148 n

end

end A181914.P14918063407721744754

/-! ## A181914.P5467429591707588781

`(n+1)*A000079(n+1)*A196148(n)`
-/

namespace A181914.P5467429591707588781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000079 (n + 1) * A196148 n

end

end A181914.P5467429591707588781

/-!
# A181920: Length of A185120(n): number of subsequent digits in the decimal expansion of e which form the next longer prime.

The programs for A181920, there is no canonical definition to state claims against.
-/

/-! ## A181920.P10614915931608541046

`A303865(n)+A106677(A000217(n))`
-/

namespace A181920.P10614915931608541046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303865 n + A106677 (A000217 n).toNat

end

end A181920.P10614915931608541046

/-!
# A181921: The smallest positive integer that produces exactly n primes in a Collatz trajectory.

The programs for A181921, there is no canonical definition to state claims against.
-/

/-! ## A181921.P14224010329345292560

`fo[A078350(n+1)-1]+1`
-/

namespace A181921.P14224010329345292560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078350 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A181921.P14224010329345292560

/-!
# A181923: Nonprimes (A018252) mod 2.

The programs for A181923, the canonical program `A181923.P5871209756813184297` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A181923 has offset 1).

The definition of A181923 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A181923.P12348774915023595940

`comp[record[∑{p}[2*n+char[1]-1, #]]]%2`
-/

namespace A181923.P12348774915023595940
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) + (((if ∃ j, f4 j = n then 1 else 0 : ℕ) : ℤ) - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, p

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n % 2

end

end A181923.P12348774915023595940

namespace A181923

/-- `comp[record[∑{p}[2*n+char[1]-1, #]]]%2` -/
def P12348774915023595940.Spec : Prop :=
  ∀ n, (P12348774915023595940.a n : ℤ) = A181923 (n + 1)

end A181923

/-! ## A181923.P5871209756813184297

`Δ[A051349(n)]%2`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A181923

/-- `Δ[A051349(n)]%2` -/
def P5871209756813184297.Spec : Prop :=
  ∀ n, P5871209756813184297.a n = A181923 (n + 1)

theorem P5871209756813184297.correct : P5871209756813184297.Spec := by
  intro n
  simp only [A181923, Nat.add_sub_cancel]

end A181923

/-! ## A181923.P6123861885654273890

`A018252(1+n)%2`
-/

namespace A181923.P6123861885654273890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A018252 (1 + n)) 2

end

end A181923.P6123861885654273890

namespace A181923

/-- `A018252(1+n)%2` -/
def P6123861885654273890.Spec : Prop :=
  ∀ n, P6123861885654273890.a n = A181923 (n + 1)

end A181923

/-! ## A181923.P65490195159946473

`A062312(1+n)%2`
-/

namespace A181923.P65490195159946473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A062312 (1 + n)) 2

end

end A181923.P65490195159946473

namespace A181923

/-- `A062312(1+n)%2` -/
def P65490195159946473.Spec : Prop :=
  ∀ n, P65490195159946473.a n = A181923 (n + 1)

end A181923

/-! ## A181923.P6926906683508890063

`A182817(n+1)%2`
-/

namespace A181923.P6926906683508890063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A182817 (n + 1)) 2

end

end A181923.P6926906683508890063

namespace A181923

/-- `A182817(n+1)%2` -/
def P6926906683508890063.Spec : Prop :=
  ∀ n, P6926906683508890063.a n = A181923 (n + 1)

end A181923

/-! ## A181923.P12878735936225681483

`A253910(n+1)%2`
-/

namespace A181923.P12878735936225681483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A253910 (n + 1)) 2

end

end A181923.P12878735936225681483

namespace A181923

/-- `A253910(n+1)%2` -/
def P12878735936225681483.Spec : Prop :=
  ∀ n, P12878735936225681483.a n = A181923 (n + 1)

end A181923

/-! ## A181923.P13583537825384500604

`A141468(n+2)%2`
-/

namespace A181923.P13583537825384500604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A141468 (n + 2)) 2

end

end A181923.P13583537825384500604

namespace A181923

/-- `A141468(n+2)%2` -/
def P13583537825384500604.Spec : Prop :=
  ∀ n, P13583537825384500604.a n = A181923 (n + 1)

end A181923

/-! ## A181923.P9312314964798561790

`and(1, ∑[A054546(n+1)])`
-/

namespace A181923.P9312314964798561790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054546 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A181923.P9312314964798561790

namespace A181923

/-- `and(1, ∑[A054546(n+1)])` -/
def P9312314964798561790.Spec : Prop :=
  ∀ n, P9312314964798561790.a n = A181923 (n + 1)

end A181923

/-! ## A181923.P2654180894220234099

`A222307(2*n+1)%2`
-/

namespace A181923.P2654180894220234099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A222307 (2 * n + 1)) 2

end

end A181923.P2654180894220234099

namespace A181923

/-- `A222307(2*n+1)%2` -/
def P2654180894220234099.Spec : Prop :=
  ∀ n, P2654180894220234099.a n = A181923 (n + 1)

end A181923

/-! ## A181923.P4977875822292816912

`and(1, A018252(C(n+1, n)))`
-/

namespace A181923.P4977875822292816912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A018252 (Nat.choose (n + 1) n))

end

end A181923.P4977875822292816912

namespace A181923

/-- `and(1, A018252(C(n+1, n)))` -/
def P4977875822292816912.Spec : Prop :=
  ∀ n, P4977875822292816912.a n = A181923 (n + 1)

end A181923

/-! ## A181923.P14357434439698133455

`and(1, A018252(root(n+1, 2)²))`
-/

namespace A181923.P14357434439698133455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A018252 (SequenceMachineLib.roundAway (((n + 1 : ℝ) ^ (1 / (2 : ℝ))) ^ 2)).toNat)

end

end A181923.P14357434439698133455

namespace A181923

/-- `and(1, A018252(root(n+1, 2)²))` -/
def P14357434439698133455.Spec : Prop :=
  ∀ n, P14357434439698133455.a n = A181923 (n + 1)

end A181923

/-! ## A181923.P7192655136385836921

`char[A305800(2*n+1)-2]`
-/

namespace A181923.P7192655136385836921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305800 (2 * n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A181923.P7192655136385836921

namespace A181923

/-- `char[A305800(2*n+1)-2]` -/
def P7192655136385836921.Spec : Prop :=
  ∀ n, (P7192655136385836921.a n : ℤ) = A181923 (n + 1)

end A181923

/-! ## A181923.P11687401686268952384

`and(1, -A018252(2*n+1-n))`
-/

namespace A181923.P11687401686268952384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (-A018252 (2 * n + 1 - n))

end

end A181923.P11687401686268952384

namespace A181923

/-- `and(1, -A018252(2*n+1-n))` -/
def P11687401686268952384.Spec : Prop :=
  ∀ n, P11687401686268952384.a n = A181923 (n + 1)

end A181923

/-! ## A181923.P12792182642002554353

`A039982(A182817(n+1))`
-/

namespace A181923.P12792182642002554353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039982 (A182817 (n + 1)).toNat

end

end A181923.P12792182642002554353

namespace A181923

/-- `A039982(A182817(n+1))` -/
def P12792182642002554353.Spec : Prop :=
  ∀ n, P12792182642002554353.a n = A181923 (n + 1)

end A181923

/-! ## A181923.P15708838208345093086

`and(A010684(n), A062312(n+1))`
-/

namespace A181923.P15708838208345093086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A010684 n) (A062312 (n + 1))

end

end A181923.P15708838208345093086

namespace A181923

/-- `and(A010684(n), A062312(n+1))` -/
def P15708838208345093086.Spec : Prop :=
  ∀ n, P15708838208345093086.a n = A181923 (n + 1)

end A181923

/-! ## A181923.P2055919220253809441

`and(A018252(n+1), A060576(n))`
-/

namespace A181923.P2055919220253809441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A018252 (n + 1)) (A060576 n)

end

end A181923.P2055919220253809441

namespace A181923

/-- `and(A018252(n+1), A060576(n))` -/
def P2055919220253809441.Spec : Prop :=
  ∀ n, P2055919220253809441.a n = A181923 (n + 1)

end A181923

/-! ## A181923.P10094087041715575640

`and(A060576(n), A062312(n+1))`
-/

namespace A181923.P10094087041715575640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A060576 n) (A062312 (n + 1))

end

end A181923.P10094087041715575640

namespace A181923

/-- `and(A060576(n), A062312(n+1))` -/
def P10094087041715575640.Spec : Prop :=
  ∀ n, P10094087041715575640.a n = A181923 (n + 1)

end A181923

/-! ## A181923.P3407881496664952221

`and(A062312(n+1), A084101(n))`
-/

namespace A181923.P3407881496664952221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A062312 (n + 1)) (A084101 n)

end

end A181923.P3407881496664952221

namespace A181923

/-- `and(A062312(n+1), A084101(n))` -/
def P3407881496664952221.Spec : Prop :=
  ∀ n, P3407881496664952221.a n = A181923 (n + 1)

end A181923

/-! ## A181923.P17776205225786753262

`and(A062312(n+1), A093148(n))`
-/

namespace A181923.P17776205225786753262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A062312 (n + 1)) (A093148 n)

end

end A181923.P17776205225786753262

namespace A181923

/-- `and(A062312(n+1), A093148(n))` -/
def P17776205225786753262.Spec : Prop :=
  ∀ n, P17776205225786753262.a n = A181923 (n + 1)

end A181923

/-! ## A181923.P10897186100220626018

`A020639(3*A018252(n+1))-2`
-/

namespace A181923.P10897186100220626018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (3 * A018252 (n + 1)).toNat - 2

end

end A181923.P10897186100220626018

namespace A181923

/-- `A020639(3*A018252(n+1))-2` -/
def P10897186100220626018.Spec : Prop :=
  ∀ n, P10897186100220626018.a n = A181923 (n + 1)

end A181923

/-!
# A181924: Area A of the triangles such that A, the sides, and one of the medians are integers.

The programs for A181924, there is no canonical definition to state claims against.
-/

/-! ## A181924.P16884464935059489141

`∪[A181925(n+1), A256418(n+1)]`
-/

namespace A181924.P16884464935059489141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181925 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256418 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A181924.P16884464935059489141

/-! ## A181924.P8193792789482314228

`record[12*A261350(2*n+1)]`
-/

namespace A181924.P8193792789482314228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A261350 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A181924.P8193792789482314228

/-!
# A181925: Area A of the triangles such that A, the sides, and at least one of the three bisectors are integers.

The programs for A181925, there is no canonical definition to state claims against.
-/

/-! ## A181925.P9347943283246628946

`∪[A118903(n+1), A057102(A008458(n+2))]`
-/

namespace A181925.P9347943283246628946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118903 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057102 (A008458 (n + 2)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A181925.P9347943283246628946

/-! ## A181925.P11307376705308986535

`∪[A256418(A004431(2*(n+2))), A118903(n+1)]`
-/

namespace A181925.P11307376705308986535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256418 (A004431 (2 * (n + 2))).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118903 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A181925.P11307376705308986535

/-! ## A181925.P6040055077356929044

`A171181(A256418(n+1))`
-/

namespace A181925.P6040055077356929044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171181 (A256418 (n + 1)).toNat

end

end A181925.P6040055077356929044

/-!
# A181926: Diagonal sums of Fibonomial triangle A010048.

The programs for A181926, there is no canonical definition to state claims against.
-/

/-! ## A181926.P9534149285274521533

`A078705(A001088(n+1)+1)`
-/

namespace A181926.P9534149285274521533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078705 (A001088 (n + 1) + 1).toNat

end

end A181926.P9534149285274521533

/-! ## A181926.P6336510307549024767

`A184333(ceil(sqrt(A082094(n+1))))`
-/

namespace A181926.P6336510307549024767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184333 ⌈Real.sqrt (A082094 (n + 1) : ℝ)⌉.toNat

end

end A181926.P6336510307549024767

/-! ## A181926.P7960325016041273554

`A000700(2*(n+2))+A000196(floor(n!/10))`
-/

namespace A181926.P7960325016041273554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000700 (2 * (n + 2)) + A000196 ⌊(Nat.factorial n : ℚ) / 10⌋.toNat

end

end A181926.P7960325016041273554

/-! ## A181926.P9064959203960982936

`A000700(2*(n+2))+floor(A221839(n+1)/7)`
-/

namespace A181926.P9064959203960982936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000700 (2 * (n + 2)) + ⌊(A221839 (n + 1) : ℚ) / 7⌋

end

end A181926.P9064959203960982936

/-!
# A181927: Row square-sums of Fibonomial triangle A010048.

The programs for A181927, there is no canonical definition to state claims against.
-/

/-! ## A181927.P10270282837672771847

`∑[A367220(∑[∑[n]])]`
-/

namespace A181927.P10270282837672771847
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367220 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A181927.P10270282837672771847

/-! ## A181927.P8817665631176707997

`A076436(∑[A000111(n)²])`
-/

namespace A181927.P8817665631176707997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000111 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076436 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A181927.P8817665631176707997

/-!
# A181928: Area A of the triangles such that A, the sides and two medians are integers.

The programs for A181928, there is no canonical definition to state claims against.
-/

/-! ## A181928.P10226107249040421760

`12*A103517(70*(n+1)²-1)`
-/

namespace A181928.P10226107249040421760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A103517 (70 * (n + 1) ^ 2 - 1)

end

end A181928.P10226107249040421760

/-! ## A181928.P6378963596501486823

`16*A195019(70*(n+1)²-1)`
-/

namespace A181928.P6378963596501486823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  16 * A195019 (70 * (n + 1) ^ 2 - 1)

end

end A181928.P6378963596501486823

/-! ## A181928.P2924367818443638630

`24*A014681(70*(n+1)²-1)`
-/

namespace A181928.P2924367818443638630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  24 * A014681 (70 * (n + 1) ^ 2 - 1)

end

end A181928.P2924367818443638630

/-! ## A181928.P17127673443540134771

`28*A145569(70*(n+1)²-1)`
-/

namespace A181928.P17127673443540134771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  28 * A145569 (70 * (n + 1) ^ 2 - 1)

end

end A181928.P17127673443540134771

/-! ## A181928.P1857010884594084285

`A008603(A158774(n+1)+1)`
-/

namespace A181928.P1857010884594084285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008603 (A158774 (n + 1) + 1).toNat

end

end A181928.P1857010884594084285

/-!
# A181929: Numbers n such that n is the substring identical to the most significant bits of its base 2 representation.

The programs for A181929, there is no canonical definition to state claims against.
-/

/-! ## A181929.P17892302845038670558

`A203075(A293734(n)-A005638(n))`
-/

namespace A181929.P17892302845038670558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203075 (A293734 n - A005638 n).toNat

end

end A181929.P17892302845038670558

/-! ## A181929.P17697646576614965778

`A007088(A033484(n)-A221672(2*n+1))`
-/

namespace A181929.P17697646576614965778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A033484 n - A221672 (2 * n + 1)).toNat

end

end A181929.P17697646576614965778

/-!
# A181930: Triangle T(d,k), where T(d,k)/lcm(1..d) gives the probability that d is the k-th divisor of an integer.

The programs for A181930, there is no canonical definition to state claims against.
-/

/-! ## A181930.P8792155865402729415

`and(A084938(n), A365368(A320201(3*n+1)))`
-/

namespace A181930.P8792155865402729415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A084938 n) (A365368 (A320201 (3 * n + 1)).toNat)

end

end A181930.P8792155865402729415

/-! ## A181930.P3679659438481752891

`and(A001222(A067332(n)), A062110(n))`
-/

namespace A181930.P3679659438481752891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001222 (A067332 n).toNat) (A062110 n)

end

end A181930.P3679659438481752891

/-! ## A181930.P7434049662103127070

`and(A001222(A067332(n)), A084938(n))`
-/

namespace A181930.P7434049662103127070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001222 (A067332 n).toNat) (A084938 n)

end

end A181930.P7434049662103127070

/-! ## A181930.P105796155246104126

`and(A001222(A067332(n)), A198792(n))`
-/

namespace A181930.P105796155246104126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001222 (A067332 n).toNat) (A198792 n)

end

end A181930.P105796155246104126

/-! ## A181930.P1835858854155605257

`A371077(n)%A031883(A060058(n+1))`
-/

namespace A181930.P1835858854155605257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A371077 n) (A031883 (A060058 (n + 1)).toNat)

end

end A181930.P1835858854155605257

/-!
# A181932: A003136(n) mod 2.

The programs for A181932, the canonical program `A181932.P11204992688967279884` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A181932 has offset 1).

The definition of A181932 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003136, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A181932.P11204992688967279884

`A003136(n+1)%2`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A181932

/-- `A003136(n+1)%2` -/
def P11204992688967279884.Spec : Prop :=
  ∀ n, P11204992688967279884.a n = A181932 (n + 1)

theorem P11204992688967279884.correct : P11204992688967279884.Spec := by
  intro n
  simp only [A181932, Nat.add_sub_cancel]

end A181932

/-! ## A181932.P3496338579924683719

`A270672(1+n)%2`
-/

namespace A181932.P3496338579924683719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A270672 (1 + n)) 2

end

end A181932.P3496338579924683719

namespace A181932

/-- `A270672(1+n)%2` -/
def P3496338579924683719.Spec : Prop :=
  ∀ n, P3496338579924683719.a n = A181932 (n + 1)

end A181932

/-! ## A181932.P4819548587311418109

`and(1, A003136(1+n))`
-/

namespace A181932.P4819548587311418109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A003136 (1 + n))

end

end A181932.P4819548587311418109

namespace A181932

/-- `and(1, A003136(1+n))` -/
def P4819548587311418109.Spec : Prop :=
  ∀ n, P4819548587311418109.a n = A181932 (n + 1)

end A181932

/-! ## A181932.P8391890106272273075

`and(1, A270672(n+1))`
-/

namespace A181932.P8391890106272273075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A270672 (n + 1))

end

end A181932.P8391890106272273075

namespace A181932

/-- `and(1, A270672(n+1))` -/
def P8391890106272273075.Spec : Prop :=
  ∀ n, P8391890106272273075.a n = A181932 (n + 1)

end A181932

/-! ## A181932.P14992792447373893547

`lt[0, A033716(n)]%2`
-/

namespace A181932.P14992792447373893547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033716 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n % 2

end

end A181932.P14992792447373893547

namespace A181932

/-- `lt[0, A033716(n)]%2` -/
def P14992792447373893547.Spec : Prop :=
  ∀ n, (P14992792447373893547.a n : ℤ) = A181932 (n + 1)

end A181932

/-! ## A181932.P1630138894841510205

`lt[0, A119395(n)]%2`
-/

namespace A181932.P1630138894841510205
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119395 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n % 2

end

end A181932.P1630138894841510205

namespace A181932

/-- `lt[0, A119395(n)]%2` -/
def P1630138894841510205.Spec : Prop :=
  ∀ n, (P1630138894841510205.a n : ℤ) = A181932 (n + 1)

end A181932

/-! ## A181932.P11880058582855973225

`eq[1, A353816(n)]%2`
-/

namespace A181932.P11880058582855973225
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353816 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n % 2

end

end A181932.P11880058582855973225

namespace A181932

/-- `eq[1, A353816(n)]%2` -/
def P11880058582855973225.Spec : Prop :=
  ∀ n, (P11880058582855973225.a n : ℤ) = A181932 (n + 1)

end A181932

/-! ## A181932.P8052157463308777726

`Δ[fp[A024609(n+1)]]`
-/

namespace A181932.P8052157463308777726
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024609 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A181932.P8052157463308777726

namespace A181932

/-- `Δ[fp[A024609(n+1)]]` -/
def P8052157463308777726.Spec : Prop :=
  ∀ n, P8052157463308777726.a n = A181932 (n + 1)

end A181932

/-! ## A181932.P7577828555838008545

`(A270248(n+1)/4)%2`
-/

namespace A181932.P7577828555838008545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((A270248 (n + 1) : ℚ) / 4)) 2

end

end A181932.P7577828555838008545

namespace A181932

/-- `(A270248(n+1)/4)%2` -/
def P7577828555838008545.Spec : Prop :=
  ∀ n, P7577828555838008545.a n = A181932 (n + 1)

end A181932

/-! ## A181932.P8170329556991145984

`and(1, A270050(n+1)/2)`
-/

namespace A181932.P8170329556991145984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (SequenceMachineLib.roundAway ((A270050 (n + 1) : ℚ) / 2))

end

end A181932.P8170329556991145984

namespace A181932

/-- `and(1, A270050(n+1)/2)` -/
def P8170329556991145984.Spec : Prop :=
  ∀ n, P8170329556991145984.a n = A181932 (n + 1)

end A181932

/-! ## A181932.P5904652083170044552

`A098725(A003136(n+1))`
-/

namespace A181932.P5904652083170044552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098725 (A003136 (n + 1)).toNat

end

end A181932.P5904652083170044552

namespace A181932

/-- `A098725(A003136(n+1))` -/
def P5904652083170044552.Spec : Prop :=
  ∀ n, P5904652083170044552.a n = A181932 (n + 1)

end A181932

/-! ## A181932.P3326056465727086246

`lt[0, A004016(n)]%2`
-/

namespace A181932.P3326056465727086246
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004016 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n % 2

end

end A181932.P3326056465727086246

namespace A181932

/-- `lt[0, A004016(n)]%2` -/
def P3326056465727086246.Spec : Prop :=
  ∀ n, (P3326056465727086246.a n : ℤ) = A181932 (n + 1)

end A181932

/-! ## A181932.P14359322653930162396

`lt[0, A088534(n)]%2`
-/

namespace A181932.P14359322653930162396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088534 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n % 2

end

end A181932.P14359322653930162396

namespace A181932

/-- `lt[0, A088534(n)]%2` -/
def P14359322653930162396.Spec : Prop :=
  ∀ n, (P14359322653930162396.a n : ℤ) = A181932 (n + 1)

end A181932

/-! ## A181932.P16591427740482532506

`and(1, lt[0, abs(A005928(n))])`
-/

namespace A181932.P16591427740482532506
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A005928 n|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A181932.P16591427740482532506

namespace A181932

/-- `and(1, lt[0, abs(A005928(n))])` -/
def P16591427740482532506.Spec : Prop :=
  ∀ n, (P16591427740482532506.a n : ℤ) = A181932 (n + 1)

end A181932

/-! ## A181932.P11345690746663368961

`and(1, lt[0, A097109(n)²])`
-/

namespace A181932.P11345690746663368961
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097109 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A181932.P11345690746663368961

namespace A181932

/-- `and(1, lt[0, A097109(n)²])` -/
def P11345690746663368961.Spec : Prop :=
  ∀ n, (P11345690746663368961.a n : ℤ) = A181932 (n + 1)

end A181932

/-! ## A181932.P17055455516033820480

`and(1, lt[0, A164272(n)²])`
-/

namespace A181932.P17055455516033820480
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164272 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A181932.P17055455516033820480

namespace A181932

/-- `and(1, lt[0, A164272(n)²])` -/
def P17055455516033820480.Spec : Prop :=
  ∀ n, (P17055455516033820480.a n : ℤ) = A181932 (n + 1)

end A181932

/-! ## A181932.P7553561649986425275

`A000035(A003136(n+1))`
-/

namespace A181932.P7553561649986425275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A003136 (n + 1)).toNat

end

end A181932.P7553561649986425275

namespace A181932

/-- `A000035(A003136(n+1))` -/
def P7553561649986425275.Spec : Prop :=
  ∀ n, P7553561649986425275.a n = A181932 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7553561649986425275.correct : P7553561649986425275.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A181932] [A181932.P7553561649986425275.a, A181932.P11204992688967279884.a] [A000035, A000035.P2023072528413494694.a, A003136, A003136.P7368168797160153222.f1, A003136.P7368168797160153222.f2, A003136.P7368168797160153222.a, A353816, A353816.P1702208988910723846.f1, A353816.P1702208988910723846.a, A132111, A132111.P14495534047387877315.a]

end A181932

/-! ## A181932.P7135099890568458144

`A014707(A270050(n+1))`
-/

namespace A181932.P7135099890568458144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014707 (A270050 (n + 1)).toNat

end

end A181932.P7135099890568458144

namespace A181932

/-- `A014707(A270050(n+1))` -/
def P7135099890568458144.Spec : Prop :=
  ∀ n, P7135099890568458144.a n = A181932 (n + 1)

end A181932

/-! ## A181932.P2011420116946359711

`A007877(A270672(n+1))`
-/

namespace A181932.P2011420116946359711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007877 (A270672 (n + 1)).toNat

end

end A181932.P2011420116946359711

namespace A181932

/-- `A007877(A270672(n+1))` -/
def P2011420116946359711.Spec : Prop :=
  ∀ n, P2011420116946359711.a n = A181932 (n + 1)

end A181932

/-! ## A181932.P12107528148809778839

`A006021(A270248(n+1))`
-/

namespace A181932.P12107528148809778839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006021 (A270248 (n + 1)).toNat

end

end A181932.P12107528148809778839

namespace A181932

/-- `A006021(A270248(n+1))` -/
def P12107528148809778839.Spec : Prop :=
  ∀ n, P12107528148809778839.a n = A181932 (n + 1)

end A181932

/-!
# A181933: a(n) = Sum_{k=0..n} binomial(n+k,k)*sin(Pi*(n+k)/2).

The programs for A181933, there is no canonical definition to state claims against.
-/

/-! ## A181933.P2114756310487454753

`A144027(A001349(n))-A086344(n)`
-/

namespace A181933.P2114756310487454753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144027 (A001349 n).toNat - A086344 n

end

end A181933.P2114756310487454753

/-! ## A181933.P13452050002555536910

`A006190(n)-A347741(A197047(2*n+1))`
-/

namespace A181933.P13452050002555536910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006190 n - A347741 (A197047 (2 * n + 1)).toNat

end

end A181933.P13452050002555536910

/-!
# A181934: Number of cents in U.S. Federal coinage, from 1793.

The programs for A181934, there is no canonical definition to state claims against.
-/

/-! ## A181934.P11185948496547726474

`A018283(n+1)-char[2]`
-/

namespace A181934.P11185948496547726474
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018283 (n + 1) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A181934.P11185948496547726474

/-! ## A181934.P10274740163030249118

`eq[1, A067995(n+1)]+1`
-/

namespace A181934.P10274740163030249118
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067995 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A181934.P10274740163030249118

/-! ## A181934.P12232081819053090187

`A178784(n+1)+1-char[2]`
-/

namespace A181934.P12232081819053090187
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178784 (n + 1) + (1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ))

end

end A181934.P12232081819053090187

/-! ## A181934.P2186033930602535115

`lt[A067995(abs(2-n)+2), 2]`
-/

namespace A181934.P2186033930602535115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067995 (|2 - (n : ℤ)| + 2).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A181934.P2186033930602535115

/-! ## A181934.P6238863420500248579

`A018382(A058590(n+2))`
-/

namespace A181934.P6238863420500248579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018382 (A058590 (n + 2)).toNat

end

end A181934.P6238863420500248579

/-!
# A181935: Curling number of binary expansion of n.

The programs for A181935, there is no canonical definition to state claims against.
-/

/-! ## A181935.P5938157097598405238

`floor(A224764(n)/A224765(n))`
-/

namespace A181935.P5938157097598405238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A224764 n : ℚ) / (A224765 n : ℚ)⌋

end

end A181935.P5938157097598405238

/-! ## A181935.P11113335463151203603

`A001511(lcm(A065033(n), A140878(n+1)))`
-/

namespace A181935.P11113335463151203603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (Int.lcm (A065033 n) (A140878 (n + 1)))

end

end A181935.P11113335463151203603

/-! ## A181935.P5008259546705554376

`lcm(A136480(n), A339047(A299149(n+1)))`
-/

namespace A181935.P5008259546705554376
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A136480 n) (A339047 (A299149 (n + 1)).toNat)

end

end A181935.P5008259546705554376

/-! ## A181935.P6183530570528812666

`A043284(n+1)*A136480(A005900(n))`
-/

namespace A181935.P6183530570528812666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043284 (n + 1) * A136480 (A005900 n).toNat

end

end A181935.P6183530570528812666

/-! ## A181935.P9594120176237886592

`A043284(n+1)*A136480(A006331(n))`
-/

namespace A181935.P9594120176237886592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043284 (n + 1) * A136480 (A006331 n).toNat

end

end A181935.P9594120176237886592

/-!
# A181936: Number of 5-alternating permutations.

The programs for A181936, there is no canonical definition to state claims against.
-/

/-! ## A181936.P6081191859314782299

`A181937(∑[n+3]+n+3)`
-/

namespace A181936.P6081191859314782299
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181937 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A181936.P6081191859314782299

/-! ## A181936.P13603577631316045346

`A375555(A077169(n+1))`
-/

namespace A181936.P13603577631316045346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375555 (A077169 (n + 1)).toNat

end

end A181936.P13603577631316045346

/-! ## A181936.P6654360963633378338

`A091850(A019500(n))`
-/

namespace A181936.P6654360963633378338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091850 (A019500 n).toNat

end

end A181936.P6654360963633378338

/-! ## A181936.P13053771916045351643

`A355147(A057649(n))`
-/

namespace A181936.P13053771916045351643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355147 (A057649 n).toNat

end

end A181936.P13053771916045351643

/-! ## A181936.P13174035521792900257

`A089940(A364552(n))`
-/

namespace A181936.P13174035521792900257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089940 (A364552 n).toNat

end

end A181936.P13174035521792900257

/-!
# A181938: Isolated primes = 1 mod 6: sandwiched by primes = 5 mod 6.

The programs for A181938, the canonical program `A181938.P3732360409968739230` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A181938 has offset 1).

The definition of A181938 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A181938.P3732360409968739230

`∩[A151800(A253969(2*n+1)), A253969(n+2)]`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A181938

/-- `∩[A151800(A253969(2*n+1)), A253969(n+2)]` -/
def P3732360409968739230.Spec : Prop :=
  ∀ n, (P3732360409968739230.a n : ℤ) = A181938 (n + 1)

theorem P3732360409968739230.correct : P3732360409968739230.Spec := by
  intro n
  simp only [A181938, Nat.add_sub_cancel]

end A181938

/-! ## A181938.P3791422931386262217

`∩[A002476(n+1), A000040(A173144(n+1))]`
-/

namespace A181938.P3791422931386262217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002476 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A173144 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A181938.P3791422931386262217

namespace A181938

/-- `∩[A002476(n+1), A000040(A173144(n+1))]` -/
def P3791422931386262217.Spec : Prop :=
  ∀ n, (P3791422931386262217.a n : ℤ) = A181938 (n + 1)

end A181938

/-! ## A181938.P14942659105951560003

`∩[A045375(n+1), A000040(A173144(n+1))]`
-/

namespace A181938.P14942659105951560003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045375 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A173144 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A181938.P14942659105951560003

namespace A181938

/-- `∩[A045375(n+1), A000040(A173144(n+1))]` -/
def P14942659105951560003.Spec : Prop :=
  ∀ n, (P14942659105951560003.a n : ℤ) = A181938 (n + 1)

end A181938

/-! ## A181938.P1769270586390466079

`A000040(∩[A091178(n+1), A173144(n+1)])`
-/

namespace A181938.P1769270586390466079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091178 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173144 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A181938.P1769270586390466079

namespace A181938

/-- `A000040(∩[A091178(n+1), A173144(n+1)])` -/
def P1769270586390466079.Spec : Prop :=
  ∀ n, P1769270586390466079.a n = A181938 (n + 1)

end A181938

/-! ## A181938.P915490199410055589

`∩[A123365(n+1), A000040(A173144(n+1))]`
-/

namespace A181938.P915490199410055589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123365 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A173144 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A181938.P915490199410055589

namespace A181938

/-- `∩[A123365(n+1), A000040(A173144(n+1))]` -/
def P915490199410055589.Spec : Prop :=
  ∀ n, (P915490199410055589.a n : ℤ) = A181938 (n + 1)

end A181938

/-! ## A181938.P13727368471648607779

`∩[A007645(n+1), A000040(A173144(n+2))]`
-/

namespace A181938.P13727368471648607779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007645 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A173144 (n + 2)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A181938.P13727368471648607779

namespace A181938

/-- `∩[A007645(n+1), A000040(A173144(n+2))]` -/
def P13727368471648607779.Spec : Prop :=
  ∀ n, (P13727368471648607779.a n : ℤ) = A181938 (n + 1)

end A181938

/-! ## A181938.P14598433613943291081

`A000040(A181978(n+1))`
-/

namespace A181938.P14598433613943291081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A181978 (n + 1)).toNat

end

end A181938.P14598433613943291081

namespace A181938

/-- `A000040(A181978(n+1))` -/
def P14598433613943291081.Spec : Prop :=
  ∀ n, P14598433613943291081.a n = A181938 (n + 1)

end A181938

/-! ## A181938.P9239209239027629884

`A008578(A181978(n+1)+1)`
-/

namespace A181938.P9239209239027629884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A181978 (n + 1) + 1).toNat

end

end A181938.P9239209239027629884

namespace A181938

/-- `A008578(A181978(n+1)+1)` -/
def P9239209239027629884.Spec : Prop :=
  ∀ n, P9239209239027629884.a n = A181938 (n + 1)

end A181938

/-! ## A181938.P3979577350668045458

`A175787(A181978(n+1)+1)`
-/

namespace A181938.P3979577350668045458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175787 (A181978 (n + 1) + 1).toNat

end

end A181938.P3979577350668045458

namespace A181938

/-- `A175787(A181978(n+1)+1)` -/
def P3979577350668045458.Spec : Prop :=
  ∀ n, P3979577350668045458.a n = A181938 (n + 1)

end A181938

/-!
# A181939: Number of pairs of set partitions of {1,2,...,n} whose meet is {{1},{2},...,{n}} and join is {{1,2,...,n}}.

The programs for A181939, there is no canonical definition to state claims against.
-/

/-! ## A181939.P18156712040697148835

`A318389(C(n, 2)+1)`
-/

namespace A181939.P18156712040697148835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318389 (Nat.choose n 2 + 1)

end

end A181939.P18156712040697148835

/-! ## A181939.P13758874851217044230

`A318390(A179865(n+1))`
-/

namespace A181939.P13758874851217044230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318390 (A179865 (n + 1)).toNat

end

end A181939.P13758874851217044230

/-! ## A181939.P17314689920394662898

`A318390(A102366(n+1))`
-/

namespace A181939.P17314689920394662898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318390 (A102366 (n + 1)).toNat

end

end A181939.P17314689920394662898

/-!
# A181940: a(0)=0, and there are a(n) terms between a(n) and the nearest a(n)+1.

The programs for A181940, the canonical program `A181940.P15678314740941203251` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A181940 has offset 0).

The definition of A181940 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A181940.P9971734618730453325

`floor(abs(round(sqrt(2*(n+1)))²-(2*n+1)+γ))`
-/

namespace A181940.P9971734618730453325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊|(SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ)) ^ 2 - (2 * n + 1 : ℤ) : ℝ) + Real.eulerMascheroniConstant|⌋

end

end A181940.P9971734618730453325

namespace A181940

/-- `floor(abs(round(sqrt(2*(n+1)))²-(2*n+1)+γ))` -/
def P9971734618730453325.Spec : Prop :=
  ∀ n, P9971734618730453325.a n = A181940 n

end A181940

/-! ## A181940.P6134498673880205186

`abs(round(n/∑[char[∑[n]]]²)+∑[2*n]%comp[∑[n]]-n)`
-/

namespace A181940.P6134498673880205186
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f6 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f6 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |SequenceMachineLib.roundAway ((n : ℚ) / (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℚ)) + ((((∑ j ∈ Finset.range (n + 1), f4 j) % SequenceMachineLib.nth (fun x => ∀ j, f5 j ≠ x) n : ℕ) : ℤ) - (n : ℤ))|

end

end A181940.P6134498673880205186

namespace A181940

/-- `abs(round(n/∑[char[∑[n]]]²)+∑[2*n]%comp[∑[n]]-n)` -/
def P6134498673880205186.Spec : Prop :=
  ∀ n, P6134498673880205186.a n = A181940 n

end A181940

/-! ## A181940.P10704216571110056628

`(abs(1-2*(row(n)-col(n)-col(n)+1))+1)/2-1`
-/

namespace A181940.P10704216571110056628
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (|1 - 2 * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1)| + 1 : ℚ) / 2 - 1

end

end A181940.P10704216571110056628

namespace A181940

/-- `(abs(1-2*(row(n)-col(n)-col(n)+1))+1)/2-1` -/
def P10704216571110056628.Spec : Prop :=
  ∀ n, P10704216571110056628.a n = (A181940 n : ℚ)

end A181940

/-! ## A181940.P15947932197962541284

`(ceil(abs(round(sqrt(2*(n+1)))²-(2*n+1)+γ))-1)%26`
-/

namespace A181940.P15947932197962541284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (⌈|(SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ)) ^ 2 - (2 * n + 1 : ℤ) : ℝ) + Real.eulerMascheroniConstant|⌉ - 1) 26

end

end A181940.P15947932197962541284

namespace A181940

/-- `(ceil(abs(round(sqrt(2*(n+1)))²-(2*n+1)+γ))-1)%26` -/
def P15947932197962541284.Spec : Prop :=
  ∀ n, P15947932197962541284.a n = A181940 n

end A181940

/-! ## A181940.P3849467732654995697

`abs(round(sqrt(2*(n+1)))²-(2*n+1))-dr(round(n/∑[char[∑[n]]]²))`
-/

namespace A181940.P3849467732654995697
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ)) ^ 2 - (2 * n + 1 : ℤ)| - (SequenceMachineLib.digitalRoot (SequenceMachineLib.roundAway ((n : ℚ) / (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℚ))) : ℤ)

end

end A181940.P3849467732654995697

namespace A181940

/-- `abs(round(sqrt(2*(n+1)))²-(2*n+1))-dr(round(n/∑[char[∑[n]]]²))` -/
def P3849467732654995697.Spec : Prop :=
  ∀ n, P3849467732654995697.a n = A181940 n

end A181940

/-! ## A181940.P15602626525765162174

`floor(sqrt(8*n+1))%2-(1-abs(round(sqrt(2*(n+1)))²-(2*n+1)))`
-/

namespace A181940.P15602626525765162174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.sqrt (8 * n + 1) % 2 : ℕ) : ℤ) - (1 - |SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ)) ^ 2 - (2 * n + 1 : ℤ)|)

end

end A181940.P15602626525765162174

namespace A181940

/-- `floor(sqrt(8*n+1))%2-(1-abs(round(sqrt(2*(n+1)))²-(2*n+1)))` -/
def P15602626525765162174.Spec : Prop :=
  ∀ n, P15602626525765162174.a n = A181940 n

end A181940

/-! ## A181940.P253028502724639086

`A130517(n+1)-1`
-/

namespace A181940.P253028502724639086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130517 (n + 1) - 1

end

end A181940.P253028502724639086

namespace A181940

/-- `A130517(n+1)-1` -/
def P253028502724639086.Spec : Prop :=
  ∀ n, P253028502724639086.a n = A181940 n

end A181940

/-! ## A181940.P15678314740941203251

`A004737(Δ[n²])-1`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A181940

/-- `A004737(Δ[n²])-1` -/
def P15678314740941203251.Spec : Prop :=
  ∀ n, P15678314740941203251.a n = A181940 n

theorem P15678314740941203251.correct : P15678314740941203251.Spec := by
  intro n
  simp only [A181940]

end A181940

/-! ## A181940.P1328908930026528243

`A220073(comp[∑[n]])-1`
-/

namespace A181940.P1328908930026528243
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220073 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) - 1

end

end A181940.P1328908930026528243

namespace A181940

/-- `A220073(comp[∑[n]])-1` -/
def P1328908930026528243.Spec : Prop :=
  ∀ n, P1328908930026528243.a n = A181940 n

end A181940

/-! ## A181940.P8633406681515826202

`abs(A056951(n+1))-1`
-/

namespace A181940.P8633406681515826202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A056951 (n + 1)| - 1

end

end A181940.P8633406681515826202

namespace A181940

/-- `abs(A056951(n+1))-1` -/
def P8633406681515826202.Spec : Prop :=
  ∀ n, P8633406681515826202.a n = A181940 n

end A181940

/-! ## A181940.P14651982068719005928

`A162630(n+1)/2-1`
-/

namespace A181940.P14651982068719005928
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A162630 (n + 1) : ℚ) / 2 - 1

end

end A181940.P14651982068719005928

namespace A181940

/-- `A162630(n+1)/2-1` -/
def P14651982068719005928.Spec : Prop :=
  ∀ n, P14651982068719005928.a n = (A181940 n : ℚ)

end A181940

/-! ## A181940.P3959306377058698260

`root(A133823(2*n), 3)-1`
-/

namespace A181940.P3959306377058698260
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A133823 (2 * n) : ℝ) ^ (1 / (3 : ℝ)) - 1

end

end A181940.P3959306377058698260

namespace A181940

/-- `root(A133823(2*n), 3)-1` -/
def P3959306377058698260.Spec : Prop :=
  ∀ n, P3959306377058698260.a n = (A181940 n : ℝ)

end A181940

/-! ## A181940.P2350956904753263221

`sqrt(A124258(2*n+1))-1`
-/

namespace A181940.P2350956904753263221
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A124258 (2 * n + 1) : ℝ) - 1

end

end A181940.P2350956904753263221

namespace A181940

/-- `sqrt(A124258(2*n+1))-1` -/
def P2350956904753263221.Spec : Prop :=
  ∀ n, P2350956904753263221.a n = (A181940 n : ℝ)

end A181940

/-! ## A181940.P7397920068559001420

`∑[char[∑[n]]]-A004739(2*n+1)`
-/

namespace A181940.P7397920068559001420
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A004739 (2 * n + 1)

end

end A181940.P7397920068559001420

namespace A181940

/-- `∑[char[∑[n]]]-A004739(2*n+1)` -/
def P7397920068559001420.Spec : Prop :=
  ∀ n, P7397920068559001420.a n = A181940 n

end A181940

/-! ## A181940.P5536474697790663035

`round(sqrt(2*(n+1))-A004739(Δ[n²]))`
-/

namespace A181940.P5536474697790663035
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ) - (A004739 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℝ))

end

end A181940.P5536474697790663035

namespace A181940

/-- `round(sqrt(2*(n+1))-A004739(Δ[n²]))` -/
def P5536474697790663035.Spec : Prop :=
  ∀ n, P5536474697790663035.a n = A181940 n

end A181940

/-! ## A181940.P2146673304223450870

`abs(round(sqrt(2*(n+1)))²-(2*n+1))-A000045(round(n/∑[char[∑[n]]]²))`
-/

namespace A181940.P2146673304223450870
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ)) ^ 2 - (2 * n + 1 : ℤ)| - A000045 (SequenceMachineLib.roundAway ((n : ℚ) / (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℚ))).toNat

end

end A181940.P2146673304223450870

namespace A181940

/-- `abs(round(sqrt(2*(n+1)))²-(2*n+1))-A000045(round(n/∑[char[∑[n]]]²))` -/
def P2146673304223450870.Spec : Prop :=
  ∀ n, P2146673304223450870.a n = A181940 n

end A181940

/-! ## A181940.P2432941091204391981

`A003056(A335262(n))`
-/

namespace A181940.P2432941091204391981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A335262 n).toNat

end

end A181940.P2432941091204391981

namespace A181940

/-- `A003056(A335262(n))` -/
def P2432941091204391981.Spec : Prop :=
  ∀ n, P2432941091204391981.a n = A181940 n

end A181940

/-! ## A181940.P11736025289552082400

`A000401(A130517(n+1))`
-/

namespace A181940.P11736025289552082400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000401 (A130517 (n + 1)).toNat

end

end A181940.P11736025289552082400

namespace A181940

/-- `A000401(A130517(n+1))` -/
def P11736025289552082400.Spec : Prop :=
  ∀ n, P11736025289552082400.a n = A181940 n

end A181940

/-! ## A181940.P8170475517204492198

`A046667(A162630(n+1))`
-/

namespace A181940.P8170475517204492198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046667 (A162630 (n + 1)).toNat

end

end A181940.P8170475517204492198

namespace A181940

/-- `A046667(A162630(n+1))` -/
def P8170475517204492198.Spec : Prop :=
  ∀ n, P8170475517204492198.a n = A181940 n

end A181940

/-! ## A181940.P15805536026596338012

`A004739(A195437(n))-1`
-/

namespace A181940.P15805536026596338012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004739 (A195437 n).toNat - 1

end

end A181940.P15805536026596338012

namespace A181940

/-- `A004739(A195437(n))-1` -/
def P15805536026596338012.Spec : Prop :=
  ∀ n, P15805536026596338012.a n = A181940 n

end A181940

/-!
# A181941: Numbers n such that some group of order n has a non-cyclic commutator group.

The programs for A181941, there is no canonical definition to state claims against.
-/

/-! ## A181941.P7983221693206315162

`lt[A061142(n+5), A326644(n)]`
-/

namespace A181941.P7983221693206315162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326644 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A181941.P7983221693206315162

/-! ## A181941.P7948812910593282739

`lt[A326306(n+5), A326644(n)]`
-/

namespace A181941.P7948812910593282739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326306 (n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326644 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A181941.P7948812910593282739

/-! ## A181941.P1260501737795791807

`lt[A348717(n+5), A326644(n)]`
-/

namespace A181941.P1260501737795791807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348717 (n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326644 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A181941.P1260501737795791807

/-! ## A181941.P3553332389438429665

`lt[A326623(A260429(n+1)), A326644(n)]`
-/

namespace A181941.P3553332389438429665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326623 (A260429 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326644 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A181941.P3553332389438429665

/-!
# A181943: Least prime p > 3 such that p > n (log p) log log p.

The programs for A181943, there is no canonical definition to state claims against.
-/

/-! ## A181943.P3269433125818177569

`p?[A101774(∑[A029395(n)])]`
-/

namespace A181943.P3269433125818177569
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029395 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101774 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A181943.P3269433125818177569

/-! ## A181943.P2014257354330904600

`p?[A341035(2*n+3)-A341021(3*n+4)]`
-/

namespace A181943.P2014257354330904600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341035 (2 * n + 3) - A341021 (3 * n + 4 + 20)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A181943.P2014257354330904600

/-!
# A181944: Number of convex quadrilaterals, distinct up to congruence, on an n X n grid (or geoboard).

The programs for A181944, there is no canonical definition to state claims against.
-/

/-! ## A181944.P14918685747695805393

`A249434(A066657(∏[Δ[n²]]))`
-/

namespace A181944.P14918685747695805393
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249434 (A066657 (∏ j ∈ Finset.range (n + 1), f1 j).toNat).toNat

end

end A181944.P14918685747695805393

/-!
# A181945: Number of trapezoids, distinct up to congruence, on an n X n grid (or geoboard).

The programs for A181945, there is no canonical definition to state claims against.
-/

/-! ## A181945.P10214695352825759844

`A225600(A014166(n))`
-/

namespace A181945.P10214695352825759844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225600 (A014166 n).toNat

end

end A181945.P10214695352825759844

/-!
# A181947: Number of rhombi, distinct up to congruence, on an n X n grid (or geoboard).

The programs for A181947, there is no canonical definition to state claims against.
-/

/-! ## A181947.P7941300886192527994

`A130400(C(n, ceil(n/2)+2))+∑[n]`
-/

namespace A181947.P7941300886192527994
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130400 (Nat.choose n (⌈(n : ℚ) / 2⌉ + 2).toNat) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A181947.P7941300886192527994

/-! ## A181947.P13051774664751440558

`∑[A001222(A007662(2*n))]`
-/

namespace A181947.P13051774664751440558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A007662 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A181947.P13051774664751440558

/-! ## A181947.P15171543682438056136

`A122202(A037956(n))+A000217(n)`
-/

namespace A181947.P15171543682438056136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122202 (A037956 n).toNat + A000217 n

end

end A181947.P15171543682438056136

/-! ## A181947.P4635226070942230525

`∑[∑{e}[7*n*a(n-2), #]]` with `a(0)=-1, a(1)=2`
-/

namespace A181947.P4635226070942230525
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-1, 2] fun n f2 =>
  (7 * n : ℤ) * f2 (n - 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A181947.P4635226070942230525

/-! ## A181947.P353553375265214544

`∑[A001222(A085158(3*n))]`
-/

namespace A181947.P353553375265214544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A085158 (3 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A181947.P353553375265214544

/-!
# A181948: Triangle read by rows: T(n,k) (2 <= k <= n) = dimension of partially ordered set of all 1-element and (k-1)-element subsets of an n-set.

The programs for A181948, there is no canonical definition to state claims against.
-/

/-! ## A181948.P12097149349156265614

`A345874(A173786(n))`
-/

namespace A181948.P12097149349156265614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345874 (A173786 n).toNat

end

end A181948.P12097149349156265614

/-! ## A181948.P4963176158078944685

`A070939(A332292(3*n+2)+A221881(n+1))`
-/

namespace A181948.P4963176158078944685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A332292 (3 * n + 2) + A221881 (n + 1)).toNat

end

end A181948.P4963176158078944685

/-! ## A181948.P6824724556714995275

`A110591((A221881(n+1)+1)²)`
-/

namespace A181948.P6824724556714995275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110591 ((A221881 (n + 1) + 1) ^ 2).toNat

end

end A181948.P6824724556714995275

/-! ## A181948.P2648381803441502424

`A046886(A344110(n))`
-/

namespace A181948.P2648381803441502424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046886 (A344110 n).toNat

end

end A181948.P2648381803441502424

/-! ## A181948.P8924205018621822333

`A122060(A208913(n+1))`
-/

namespace A181948.P8924205018621822333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122060 (A208913 (n + 1)).toNat

end

end A181948.P8924205018621822333

/-!
# A181949: Weighted sum of all cyclic subgroups of the Symmetric Group.

The programs for A181949, there is no canonical definition to state claims against.
-/

/-! ## A181949.P13766650873446503030

`∑[A004396(Δ[A084785(n)])]`
-/

namespace A181949.P13766650873446503030
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084785 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A181949.P13766650873446503030

/-! ## A181949.P9435534630974396300

`A004396(A084785(n+1)-1)`
-/

namespace A181949.P9435534630974396300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A084785 (n + 1) - 1).toNat

end

end A181949.P9435534630974396300

/-!
# A181950: Weighted sum of all cyclic subgroups of the Alternating Group A_n.

The programs for A181950, there is no canonical definition to state claims against.
-/

/-! ## A181950.P4553267186454000386

`A028242(3*n*A002467(n))`
-/

namespace A181950.P4553267186454000386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 ((3 * n : ℤ) * A002467 n).toNat

end

end A181950.P4553267186454000386

/-! ## A181950.P11757876363833090494

`A002153(A001586(n))-A000272(n)`
-/

namespace A181950.P11757876363833090494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002153 (A001586 n).toNat - A000272 n

end

end A181950.P11757876363833090494

/-!
# A181951: Number of cyclic subgroups of prime order in the Alternating Group A_n.

The programs for A181951, there is no canonical definition to state claims against.
-/

/-! ## A181951.P7515728294959077508

`A186202(n+1)-A001465(n+1)`
-/

namespace A181951.P7515728294959077508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186202 (n + 1) - A001465 (n + 1)

end

end A181951.P7515728294959077508

/-! ## A181951.P11797333437079103798

`A000704(n+1)+A186202(n+1)-A000085(n+1)`
-/

namespace A181951.P11797333437079103798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000704 (n + 1) + (A186202 (n + 1) - A000085 (n + 1))

end

end A181951.P11797333437079103798

/-! ## A181951.P6437314787134030220

`A181954(n+1)-(A214003(n+1)+A001465(n+1))`
-/

namespace A181951.P6437314787134030220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181954 (n + 1) - (A214003 (n + 1) + A001465 (n + 1))

end

end A181951.P6437314787134030220

/-! ## A181951.P4795064328729770500

`A001465(n+1)+A181955(n+1)-A214003(n+1)`
-/

namespace A181951.P4795064328729770500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001465 (n + 1) + (A181955 (n + 1) - A214003 (n + 1))

end

end A181951.P4795064328729770500

/-! ## A181951.P3119650927859571088

`A181954(n+1)-(A060181(n+1)-1)-A001465(n+1)`
-/

namespace A181951.P3119650927859571088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181954 (n + 1) - (A060181 (n + 1) - 1) - A001465 (n + 1)

end

end A181951.P3119650927859571088

/-!
# A181952: n!, digits ordered, zeros omitted.

The programs for A181952, there is no canonical definition to state claims against.
-/

/-! ## A181952.P15249129093487958647

`A004185(A004153(n))`
-/

namespace A181952.P15249129093487958647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004185 (A004153 n).toNat

end

end A181952.P15249129093487958647

/-! ## A181952.P2650096086614913963

`A004086(A004186(A004153(A004086(n))))`
-/

namespace A181952.P2650096086614913963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 (A004186 (A004153 (A004086 n).toNat).toNat).toNat

end

end A181952.P2650096086614913963

/-! ## A181952.P13411373999961082812

`A068636(A004186(A004153(A325402(n))))`
-/

namespace A181952.P13411373999961082812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068636 (A004186 (A004153 (A325402 n).toNat).toNat).toNat

end

end A181952.P13411373999961082812

/-!
# A181953: Least nonnegative k such that 2*t(n) + t(k) is prime, where t(n) = n *(n+1)/2, the n-th triangular number.

The programs for A181953, there is no canonical definition to state claims against.
-/

/-! ## A181953.P1722796956294632446

`A249061(A002378(n))-char[1]`
-/

namespace A181953.P1722796956294632446
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249061 (A002378 n).toNat - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A181953.P1722796956294632446

/-! ## A181953.P13005656102599110272

`A249061(∑[2*n])+A159075(n)`
-/

namespace A181953.P13005656102599110272
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249061 (∑ j ∈ Finset.range (n + 1), f1 j) + A159075 n

end

end A181953.P13005656102599110272

/-! ## A181953.P15907657142845992559

`A060576(n)*A249061(∑[2*n])`
-/

namespace A181953.P15907657142845992559
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060576 n * A249061 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A181953.P15907657142845992559

/-! ## A181953.P5414081425621953397

`A249061(n²+n)%A120906(A052475(n+1))`
-/

namespace A181953.P5414081425621953397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A249061 (n ^ 2 + n)) (A120906 (A052475 (n + 1)).toNat)

end

end A181953.P5414081425621953397

/-!
# A181954: Weighted sum of all cyclic subgroups of prime order of the symmetric group S_n.

The programs for A181954, there is no canonical definition to state claims against.
-/

/-! ## A181954.P14091503461908859626

`A186202(n+1)+A214003(n+1)`
-/

namespace A181954.P14091503461908859626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186202 (n + 1) + A214003 (n + 1)

end

end A181954.P14091503461908859626

/-! ## A181954.P7354811301690591827

`A060181(1+n)+A186202(n+1)-1`
-/

namespace A181954.P7354811301690591827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060181 (1 + n) + (A186202 (n + 1) - 1)

end

end A181954.P7354811301690591827

/-! ## A181954.P15183340257936532615

`A001465(n+1)+A181955(n+1)+A001465(n+1)`
-/

namespace A181954.P15183340257936532615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001465 (n + 1) + (A181955 (n + 1) + A001465 (n + 1))

end

end A181954.P15183340257936532615

/-! ## A181954.P7708410831479992423

`A001465(n+1)+A214003(n+1)+A181951(n+1)`
-/

namespace A181954.P7708410831479992423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001465 (n + 1) + (A214003 (n + 1) + A181951 (n + 1))

end

end A181954.P7708410831479992423

/-! ## A181954.P14954992687654200008

`A060181(n+1)-1+A181951(n+1)+A001465(n+1)`
-/

namespace A181954.P14954992687654200008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060181 (n + 1) - 1 + (A181951 (n + 1) + A001465 (n + 1))

end

end A181954.P14954992687654200008

/-!
# A181955: Weighted sum of all cyclic subgroups of prime order in the Alternating group.

The programs for A181955, there is no canonical definition to state claims against.
-/

/-! ## A181955.P2149946135613200942

`A181954(n+1)-2*A001465(n+1)`
-/

namespace A181955.P2149946135613200942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181954 (n + 1) - 2 * A001465 (n + 1)

end

end A181955.P2149946135613200942

/-! ## A181955.P4187078580348840114

`A181951(n+1)+A214003(n+1)-A001465(n+1)`
-/

namespace A181955.P4187078580348840114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181951 (n + 1) + (A214003 (n + 1) - A001465 (n + 1))

end

end A181955.P4187078580348840114

/-!
# A181956: Smallest prime greater than n*(n+1)^2/2.

The programs for A181956, there is no canonical definition to state claims against.
-/

/-! ## A181956.P7290504042436785970

`A151800((1+n)*∑[n])`
-/

namespace A181956.P7290504042436785970
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 ((1 + n) * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A181956.P7290504042436785970

/-! ## A181956.P7330664493507169799

`A308052(A100104(n+1))`
-/

namespace A181956.P7330664493507169799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308052 (A100104 (n + 1)).toNat

end

end A181956.P7330664493507169799

/-! ## A181956.P15378957702881867158

`∩[A257529(n+1), A331418(n)]`
-/

namespace A181956.P15378957702881867158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257529 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331418 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A181956.P15378957702881867158

/-!
# A181961: Number of independent sets of nodes in graph C_6 X P_n (n>=0).

The programs for A181961, the canonical program `A181961.P1089559024412255568` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A181961 has offset 0).

The definition of A181961 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A181961.P1089559024412255568

`ogf((1+6x-14x^2+x^4)/(1-12x+3x^2+25x^3+2x^4-x^5))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A181961

/-- `ogf((1+6x-14x^2+x^4)/(1-12x+3x^2+25x^3+2x^4-x^5))` -/
def P1089559024412255568.Spec : Prop :=
  ∀ n, P1089559024412255568.a n = A181961 n

theorem P1089559024412255568.correct : P1089559024412255568.Spec := by
  intro n
  simp only [A181961]

end A181961

/-! ## A181961.P5975619341310347624

`A286513(A056000(n)+16)`
-/

namespace A181961.P5975619341310347624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286513 (A056000 n + 16).toNat

end

end A181961.P5975619341310347624

namespace A181961

/-- `A286513(A056000(n)+16)` -/
def P5975619341310347624.Spec : Prop :=
  ∀ n, P5975619341310347624.a n = A181961 n

end A181961

/-!
# A181962: Numbers not of the form pi(p) + pi(sqrt(p)) for some prime p.

The programs for A181962, the canonical program `A181962.P15147201020200271264` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A181962 has offset 1).

The definition of A181962 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A181962.P15147201020200271264

`A000879(n+1)+n+1`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A181962

/-- `A000879(n+1)+n+1` -/
def P15147201020200271264.Spec : Prop :=
  ∀ n, P15147201020200271264.a n = A181962 (n + 1)

theorem P15147201020200271264.correct : P15147201020200271264.Spec := by
  intro n
  simp only [A181962, Nat.add_sub_cancel]

end A181962

/-! ## A181962.P3173916315998140911

`A000720(A000040(n+1)²)+n+1`
-/

namespace A181962.P3173916315998140911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A000040 (n + 1) ^ 2).toNat + (n + 1 : ℤ)

end

end A181962.P3173916315998140911

namespace A181962

/-- `A000720(A000040(n+1)²)+n+1` -/
def P3173916315998140911.Spec : Prop :=
  ∀ n, P3173916315998140911.a n = A181962 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3173916315998140911.correct : P3173916315998140911.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A181962] [A181962.P3173916315998140911.a, A181962.P15147201020200271264.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A000879, A000879.P11642258310759995278.a, A001248, A001248.P16278241061688229202.a]

end A181962

/-! ## A181962.P9376062603733285103

`∑[1+A050216(n)]`
-/

namespace A181962.P9376062603733285103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A050216 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A181962.P9376062603733285103

namespace A181962

/-- `∑[1+A050216(n)]` -/
def P9376062603733285103.Spec : Prop :=
  ∀ n, P9376062603733285103.a n = A181962 (n + 1)

end A181962

/-! ## A181962.P6704746379540961634

`A062773(n+1)+n`
-/

namespace A181962.P6704746379540961634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062773 (n + 1) + (n : ℤ)

end

end A181962.P6704746379540961634

namespace A181962

/-- `A062773(n+1)+n` -/
def P6704746379540961634.Spec : Prop :=
  ∀ n, P6704746379540961634.a n = A181962 (n + 1)

end A181962

/-! ## A181962.P2240718947822596685

`1+A000879(1+n)+n`
-/

namespace A181962.P2240718947822596685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A000879 (1 + n) + (n : ℤ)

end

end A181962.P2240718947822596685

namespace A181962

/-- `1+A000879(1+n)+n` -/
def P2240718947822596685.Spec : Prop :=
  ∀ n, P2240718947822596685.a n = A181962 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P2240718947822596685.correct : P2240718947822596685.Spec := by
  intro n
  simp only [A181962, Nat.add_sub_cancel, A181962.P2240718947822596685.a, A181962.P15147201020200271264.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A181962

/-! ## A181962.P7069799009768259200

`A250473(n+1)+2*n`
-/

namespace A181962.P7069799009768259200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250473 (n + 1) + (2 * n : ℤ)

end

end A181962.P7069799009768259200

namespace A181962

/-- `A250473(n+1)+2*n` -/
def P7069799009768259200.Spec : Prop :=
  ∀ n, P7069799009768259200.a n = A181962 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7069799009768259200.correct : P7069799009768259200.Spec := by
  intro n
  simp only [A181962, Nat.add_sub_cancel, A181962.P7069799009768259200.a, A181962.P15147201020200271264.a, A000879, A000879.P11642258310759995278.a, A250473, A250473.P15728952414264512561.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001248, A001248.P16278241061688229202.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A181962

/-! ## A181962.P2607023462092494074

`A054272(n+1)+Δ[n²]`
-/

namespace A181962.P2607023462092494074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054272 (n + 1) + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A181962.P2607023462092494074

namespace A181962

/-- `A054272(n+1)+Δ[n²]` -/
def P2607023462092494074.Spec : Prop :=
  ∀ n, P2607023462092494074.a n = A181962 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2607023462092494074.correct : P2607023462092494074.Spec := by
  intro n
  simp only [A181962, Nat.add_sub_cancel, A181962.P2607023462092494074.f1, A181962.P2607023462092494074.a, A181962.P15147201020200271264.a, A000879, A000879.P11642258310759995278.a, A054272, A054272.P16500536369367462355.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001248, A001248.P16278241061688229202.a, A250474, A250474.P15580657759443600580.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A250473, A250473.P15728952414264512561.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A181962

/-! ## A181962.P16062364008888761288

`A250474(n+1)+A060747(n)`
-/

namespace A181962.P16062364008888761288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250474 (n + 1) + A060747 n

end

end A181962.P16062364008888761288

namespace A181962

/-- `A250474(n+1)+A060747(n)` -/
def P16062364008888761288.Spec : Prop :=
  ∀ n, P16062364008888761288.a n = A181962 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16062364008888761288.correct : P16062364008888761288.Spec := by
  intro n
  simp only [A181962, Nat.add_sub_cancel, A181962.P16062364008888761288.a, A181962.P15147201020200271264.a, A000879, A000879.P11642258310759995278.a, A060747, A060747.P16920431360270313306.a, A250474, A250474.P15580657759443600580.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001248, A001248.P16278241061688229202.a, A250473, A250473.P15728952414264512561.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A181962

/-! ## A181962.P221009270471722580

`A250474(n+1)-A165747(n)`
-/

namespace A181962.P221009270471722580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250474 (n + 1) - A165747 n

end

end A181962.P221009270471722580

namespace A181962

/-- `A250474(n+1)-A165747(n)` -/
def P221009270471722580.Spec : Prop :=
  ∀ n, P221009270471722580.a n = A181962 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P221009270471722580.correct : P221009270471722580.Spec := by
  intro n
  simp only [A181962, Nat.add_sub_cancel, A181962.P221009270471722580.a, A181962.P15147201020200271264.a, A000879, A000879.P11642258310759995278.a, A165747, A165747.P841094423596546419.a, A250474, A250474.P15580657759443600580.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001248, A001248.P16278241061688229202.a, A250473, A250473.P15728952414264512561.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A181962

/-! ## A181962.P1465527113136150434

`A038107(A000040(n+1))+n+1`
-/

namespace A181962.P1465527113136150434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038107 (A000040 (n + 1)).toNat + (n + 1 : ℤ)

end

end A181962.P1465527113136150434

namespace A181962

/-- `A038107(A000040(n+1))+n+1` -/
def P1465527113136150434.Spec : Prop :=
  ∀ n, P1465527113136150434.a n = A181962 (n + 1)

end A181962

/-! ## A181962.P10346200131054312043

`A079047(n+1)+2*(n+1)`
-/

namespace A181962.P10346200131054312043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079047 (n + 1) + (2 * (n + 1) : ℤ)

end

end A181962.P10346200131054312043

namespace A181962

/-- `A079047(n+1)+2*(n+1)` -/
def P10346200131054312043.Spec : Prop :=
  ∀ n, P10346200131054312043.a n = A181962 (n + 1)

end A181962

/-!
# A181963: Prime-generating polynomial: a(n) = 25*n^2 - 1185*n + 14083.

The programs for A181963, there is no canonical definition to state claims against.
-/

/-! ## A181963.P15000925117692212483

`A140708(4*n+1)`
-/

namespace A181963.P15000925117692212483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140708 (4 * n + 1)

end

end A181963.P15000925117692212483

/-! ## A181963.P15314486984749352368

`p?[A140708(n+1)+gcd(4, n)%4]`
-/

namespace A181963.P15314486984749352368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140708 (n + 1) + ((Nat.gcd 4 n % 4 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A181963.P15314486984749352368

/-! ## A181963.P3384080381124647100

`filter[A140708(n+1), A185706(#)]`
-/

namespace A181963.P3384080381124647100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140708 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A185706 (f1 j).toNat = 1) n)

end

end A181963.P3384080381124647100

/-!
# A181964: Sum of the sizes of normalizers of all the cyclic subgroups of Alternating Group of order n.

The programs for A181964, there is no canonical definition to state claims against.
-/

/-! ## A181964.P15007964640867092700

`A001710(n+1)*A046682(n+1)`
-/

namespace A181964.P15007964640867092700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001710 (n + 1) * A046682 (n + 1)

end

end A181964.P15007964640867092700

/-! ## A181964.P17334533243558369953

`A046682(1+n)*A187741(2*n)`
-/

namespace A181964.P17334533243558369953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046682 (1 + n) * A187741 (2 * n)

end

end A181964.P17334533243558369953

/-! ## A181964.P7088809274940358782

`A046682(n+1)/A000702(n+1)*A073584(n+1)`
-/

namespace A181964.P7088809274940358782
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046682 (n + 1) : ℚ) / (A000702 (n + 1) : ℚ) * (A073584 (n + 1) : ℚ)

end

end A181964.P7088809274940358782

/-! ## A181964.P10905349509702591487

`A046682(n+1)*A277408(A000124(n))`
-/

namespace A181964.P10905349509702591487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046682 (n + 1) * A277408 (A000124 n).toNat

end

end A181964.P10905349509702591487

/-!
# A181965: a(n) = 10^(2*n+1) - 10^n - 1.

The programs for A181965, the canonical program `A181965.P12693707315523960175` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A181965 has offset 0).

The definition of A181965 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10^(2*n+1)-10^n-1` (program `A181965.P12693707315523960175`, by `A181965.P12693707315523960175.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A181965.P1608742120604041968

`10^(2*n+1)-1-10^n`
-/

namespace A181965.P1608742120604041968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 ^ (2 * n + 1) : ℤ) - 1 - (10 ^ n : ℤ)

end

end A181965.P1608742120604041968

namespace A181965

/-- `10^(2*n+1)-1-10^n` -/
def P1608742120604041968.Spec : Prop :=
  ∀ n, P1608742120604041968.a n = A181965 n

/-- Found by the tactic `unfold_ring`. -/
theorem P1608742120604041968.correct : P1608742120604041968.Spec := by
  intro n
  simp only [A181965, Nat.add_sub_cancel, A181965.P1608742120604041968.a, A181965.P12693707315523960175.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A181965

/-! ## A181965.P12693707315523960175

`10^(2*n+1)-10^n-1`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A181965

/-- `10^(2*n+1)-10^n-1` -/
def P12693707315523960175.Spec : Prop :=
  ∀ n, P12693707315523960175.a n = A181965 n

theorem P12693707315523960175.correct : P12693707315523960175.Spec := by
  intro n
  simp only [A181965]

end A181965

/-! ## A181965.P5629790381392853586

`floor(A086695(n+1)/10)`
-/

namespace A181965.P5629790381392853586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A086695 (n + 1) : ℚ) / 10⌋

end

end A181965.P5629790381392853586

namespace A181965

/-- `floor(A086695(n+1)/10)` -/
def P5629790381392853586.Spec : Prop :=
  ∀ n, P5629790381392853586.a n = A181965 n

end A181965

/-!
# A181966: Sum of the sizes of normalizers of all prime order cyclic subgroups of the symmetric group S_n.

The programs for A181966, the canonical program `A181966.P3642588187185177021` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A181966 has offset 1).

The definition of A181966 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A181966.P3642588187185177021

`(n+1)!*A013939(n+1)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A181966

/-- `(n+1)!*A013939(n+1)` -/
def P3642588187185177021.Spec : Prop :=
  ∀ n, P3642588187185177021.a n = A181966 (n + 1)

theorem P3642588187185177021.correct : P3642588187185177021.Spec := by
  intro n
  simp only [A181966, Nat.add_sub_cancel]

end A181966

/-! ## A181966.P920107813675704792

`(n+1)!*∑[∑{p}[1+n, gcd(n, #)]]`
-/

namespace A181966.P920107813675704792
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), Nat.gcd n p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A181966.P920107813675704792

namespace A181966

/-- `(n+1)!*∑[∑{p}[1+n, gcd(n, #)]]` -/
def P920107813675704792.Spec : Prop :=
  ∀ n, (P920107813675704792.a n : ℤ) = A181966 (n + 1)

end A181966

/-! ## A181966.P4121173186809881135

`(n+1)!*∑[A001221(n+1)]`
-/

namespace A181966.P4121173186809881135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A181966.P4121173186809881135

namespace A181966

/-- `(n+1)!*∑[A001221(n+1)]` -/
def P4121173186809881135.Spec : Prop :=
  ∀ n, P4121173186809881135.a n = A181966 (n + 1)

end A181966

/-! ## A181966.P13697619482714078851

`(A355538(n+1)+n)*(n+1)!`
-/

namespace A181966.P13697619482714078851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A355538 (n + 1) + (n : ℤ)) * (Nat.factorial (n + 1) : ℤ)

end

end A181966.P13697619482714078851

namespace A181966

/-- `(A355538(n+1)+n)*(n+1)!` -/
def P13697619482714078851.Spec : Prop :=
  ∀ n, P13697619482714078851.a n = A181966 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13697619482714078851.correct : P13697619482714078851.Spec := by
  intro n
  simp only [A181966, Nat.add_sub_cancel, A181966.P13697619482714078851.a, A181966.P3642588187185177021.a, A013939, A013939.P14869873943907335378.a, A355538, A355538.P14887925225814743849.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A181966

/-! ## A181966.P2683160457957591995

`(n+1)!*∑[∑{p}[n+1, A001222(#)]]`
-/

namespace A181966.P2683160457957591995
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), A001222 p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A181966.P2683160457957591995

namespace A181966

/-- `(n+1)!*∑[∑{p}[n+1, A001222(#)]]` -/
def P2683160457957591995.Spec : Prop :=
  ∀ n, P2683160457957591995.a n = A181966 (n + 1)

end A181966

/-! ## A181966.P2016229718047700815

`(n+1)!*∑[A001222(∏{p}[n+1, #])]`
-/

namespace A181966.P2016229718047700815
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (∏ p ∈ Nat.primeFactors (f2 n), p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A181966.P2016229718047700815

namespace A181966

/-- `(n+1)!*∑[A001222(∏{p}[n+1, #])]` -/
def P2016229718047700815.Spec : Prop :=
  ∀ n, P2016229718047700815.a n = A181966 (n + 1)

end A181966

/-! ## A181966.P13351933469132163547

`∑[A001221(record[(1-n)²])]*∏[n+1]`
-/

namespace A181966.P13351933469132163547
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * ((∏ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ)

end

end A181966.P13351933469132163547

namespace A181966

/-- `∑[A001221(record[(1-n)²])]*∏[n+1]` -/
def P13351933469132163547.Spec : Prop :=
  ∀ n, P13351933469132163547.a n = A181966 (n + 1)

end A181966

/-! ## A181966.P16289044285378546810

`A000142(n+1)*A013939(n+1)`
-/

namespace A181966.P16289044285378546810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (n + 1) * A013939 (n + 1)

end

end A181966.P16289044285378546810

namespace A181966

/-- `A000142(n+1)*A013939(n+1)` -/
def P16289044285378546810.Spec : Prop :=
  ∀ n, P16289044285378546810.a n = A181966 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16289044285378546810.correct : P16289044285378546810.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A181966] [A181966.P16289044285378546810.a, A181966.P3642588187185177021.a] [A000142, A000142.P3272619076580183195.a, A013939, A013939.P14869873943907335378.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a]

end A181966

/-! ## A181966.P4202374606034821259

`∑[A001221(n+1)]*Δ[A007489(n)]`
-/

namespace A181966.P4202374606034821259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007489 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (f2 (n + 1) - f2 n)

end

end A181966.P4202374606034821259

namespace A181966

/-- `∑[A001221(n+1)]*Δ[A007489(n)]` -/
def P4202374606034821259.Spec : Prop :=
  ∀ n, P4202374606034821259.a n = A181966 (n + 1)

end A181966

/-! ## A181966.P10017882305136678313

`∑[A001221(n+1)]*A000142(n+1)`
-/

namespace A181966.P10017882305136678313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000142 (n + 1)

end

end A181966.P10017882305136678313

namespace A181966

/-- `∑[A001221(n+1)]*A000142(n+1)` -/
def P10017882305136678313.Spec : Prop :=
  ∀ n, P10017882305136678313.a n = A181966 (n + 1)

end A181966

/-!
# A181967: Sum of the sizes of the normalizers of all prime order cyclic subgroups of the alternating group A_n.

The programs for A181967, the canonical program `A181967.P15063776674140415528` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A181967 has offset 1).

The definition of A181967 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A181967.P15063776674140415528

`(n+1)!*(A013939(n+1)-floor((n+3)/4))/2`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A181967

/-- `(n+1)!*(A013939(n+1)-floor((n+3)/4))/2` -/
def P15063776674140415528.Spec : Prop :=
  ∀ n, P15063776674140415528.a n = (A181967 (n + 1) : ℚ)

end A181967

/-!
# A181968: a(n) = 54n^3 - 1.

The programs for A181968, the canonical program `A181968.P18204790417632401836` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A181968 has offset 1).

The definition of A181968 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `54*(n+1)^3-1` (program `A181968.P18204790417632401836`, by `A181968.P18204790417632401836.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A181968.P18204790417632401836

`54*(n+1)^3-1`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A181968

/-- `54*(n+1)^3-1` -/
def P18204790417632401836.Spec : Prop :=
  ∀ n, P18204790417632401836.a n = A181968 (n + 1)

theorem P18204790417632401836.correct : P18204790417632401836.Spec := by
  intro n
  simp only [A181968, Nat.add_sub_cancel]

end A181968

/-! ## A181968.P3579366002706776763

`ogf((53+219x+51x^2+x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A181968.P3579366002706776763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [53, 219, 51, 1] [1, -4, 6, -4, 1] n

end

end A181968.P3579366002706776763

namespace A181968

/-- `ogf((53+219x+51x^2+x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P3579366002706776763.Spec : Prop :=
  ∀ n, P3579366002706776763.a n = A181968 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3579366002706776763.correct : P3579366002706776763.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A181968, Nat.add_sub_cancel, A181968.P3579366002706776763.a, A181968.P18204790417632401836.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A181968

/-! ## A181968.P12543887312754980080

`(A085482(n+1)-A000584(n+1))/A000584(n+1)`
-/

namespace A181968.P12543887312754980080
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A085482 (n + 1) - A000584 (n + 1) : ℚ) / (A000584 (n + 1) : ℚ)

end

end A181968.P12543887312754980080

namespace A181968

/-- `(A085482(n+1)-A000584(n+1))/A000584(n+1)` -/
def P12543887312754980080.Spec : Prop :=
  ∀ n, P12543887312754980080.a n = (A181968 (n + 1) : ℚ)

end A181968

/-! ## A181968.P11601896246889800227

`(A016767(2*(n+1))/2-2)/2`
-/

namespace A181968.P11601896246889800227
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A016767 (2 * (n + 1)) : ℚ) / 2 - 2) / 2

end

end A181968.P11601896246889800227

namespace A181968

/-- `(A016767(2*(n+1))/2-2)/2` -/
def P11601896246889800227.Spec : Prop :=
  ∀ n, P11601896246889800227.a n = (A181968 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P11601896246889800227.correct : P11601896246889800227.Spec := by
  intro n
  simp only [A181968, Nat.add_sub_cancel, A181968.P11601896246889800227.a, A181968.P18204790417632401836.a, A016767, A016767.P3997155990818198274.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A181968

/-! ## A181968.P13893027720719342860

`Δ[∑[A033431(3*n)]-n]`
-/

namespace A181968.P13893027720719342860
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033431 (3 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A181968.P13893027720719342860

namespace A181968

/-- `Δ[∑[A033431(3*n)]-n]` -/
def P13893027720719342860.Spec : Prop :=
  ∀ n, P13893027720719342860.a n = A181968 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13893027720719342860.correct : P13893027720719342860.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A181968] [A181968.P13893027720719342860.f2, A181968.P13893027720719342860.f1, A181968.P13893027720719342860.a, A181968.P18204790417632401836.a] [A033431, A033431.P14261726496554658204.a]

end A181968

/-! ## A181968.P2113584917343259441

`abs(1-A033431(3*(n+1)))`
-/

namespace A181968.P2113584917343259441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A033431 (3 * (n + 1))|

end

end A181968.P2113584917343259441

namespace A181968

/-- `abs(1-A033431(3*(n+1)))` -/
def P2113584917343259441.Spec : Prop :=
  ∀ n, P2113584917343259441.a n = A181968 (n + 1)

end A181968

/-! ## A181968.P13722748626582873239

`(1-A033431(A008486(n+1)))*(1-4/2)`
-/

namespace A181968.P13722748626582873239
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 - A033431 (A008486 (n + 1)).toNat : ℚ) * (1 - (4 : ℚ) / 2)

end

end A181968.P13722748626582873239

namespace A181968

/-- `(1-A033431(A008486(n+1)))*(1-4/2)` -/
def P13722748626582873239.Spec : Prop :=
  ∀ n, P13722748626582873239.a n = (A181968 (n + 1) : ℚ)

end A181968

/-! ## A181968.P7291685657684663795

`(A000578(6*(n+1))-4)/4`
-/

namespace A181968.P7291685657684663795
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000578 (6 * (n + 1)) - 4 : ℚ) / 4

end

end A181968.P7291685657684663795

namespace A181968

/-- `(A000578(6*(n+1))-4)/4` -/
def P7291685657684663795.Spec : Prop :=
  ∀ n, P7291685657684663795.a n = (A181968 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7291685657684663795.correct : P7291685657684663795.Spec := by
  intro n
  simp only [A181968, Nat.add_sub_cancel, A181968.P7291685657684663795.a, A181968.P18204790417632401836.a, A000578, A000578.P12162961755414704816.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A181968

/-!
# A181969: Prime-generating polynomial: a(n) = 16*n^2 - 292*n + 1373.

The programs for A181969, the canonical program `A181969.P2584642580505507836` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A181969 has offset 0).

The definition of A181969 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A181969.P2584642580505507836

`A226097(Δ[n²])`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A181969

/-- `A226097(Δ[n²])` -/
def P2584642580505507836.Spec : Prop :=
  ∀ n, P2584642580505507836.a n = A181969 n

theorem P2584642580505507836.correct : P2584642580505507836.Spec := by
  intro n
  simp only [A181969]

end A181969

/-! ## A181969.P13961049928199737481

`A060566(3+4*n)`
-/

namespace A181969.P13961049928199737481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060566 (3 + 4 * n)

end

end A181969.P13961049928199737481

namespace A181969

/-- `A060566(3+4*n)` -/
def P13961049928199737481.Spec : Prop :=
  ∀ n, P13961049928199737481.a n = A181969 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13961049928199737481.correct : P13961049928199737481.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A181969] [A181969.P13961049928199737481.a, A181969.P2584642580505507836.f1, A181969.P2584642580505507836.a] [A060566, A060566.P14043830661255054793.a, A226097, A226097.P9535807455863977560.a]

end A181969

/-! ## A181969.P3730556191896555751

`filter[A226097(n), A290098(#)]`
-/

namespace A181969.P3730556191896555751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226097 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A290098 (f1 j).toNat = 1) n)

end

end A181969.P3730556191896555751

namespace A181969

/-- `filter[A226097(n), A290098(#)]` -/
def P3730556191896555751.Spec : Prop :=
  ∀ n, P3730556191896555751.a n = A181969 n

end A181969

/-! ## A181969.P16989526453903174808

`filter[A226097(n), A133872(#)]`
-/

namespace A181969.P16989526453903174808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226097 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A133872 (f1 j).toNat = 1) n)

end

end A181969.P16989526453903174808

namespace A181969

/-- `filter[A226097(n), A133872(#)]` -/
def P16989526453903174808.Spec : Prop :=
  ∀ n, P16989526453903174808.a n = A181969 n

end A181969

/-! ## A181969.P2092983306459481388

`filter[A226097(n), A255817(#)]`
-/

namespace A181969.P2092983306459481388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226097 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A255817 (f1 j).toNat = 1) n)

end

end A181969.P2092983306459481388

namespace A181969

/-- `filter[A226097(n), A255817(#)]` -/
def P2092983306459481388.Spec : Prop :=
  ∀ n, P2092983306459481388.a n = A181969 n

end A181969

/-!
# A181970: Places of nonprimes in A050376.

The programs for A181970, there is no canonical definition to state claims against.
-/

/-! ## A181970.P9433746858381187020

`A038107(A050376(n+1))+1+n`
-/

namespace A181970.P9433746858381187020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038107 (A050376 (n + 1)).toNat + 1 + (n : ℤ)

end

end A181970.P9433746858381187020

/-! ## A181970.P17320389150708317935

`lt[2, A000005(A084400(n+1))]`
-/

namespace A181970.P17320389150708317935
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A084400 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A181970.P17320389150708317935

/-! ## A181970.P7695284233085858193

`A000720(A082522(n+1))+1+n`
-/

namespace A181970.P7695284233085858193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A082522 (n + 1)).toNat + (1 + n : ℤ)

end

end A181970.P7695284233085858193

/-! ## A181970.P7376507552596930802

`A000720(A050376(n+1)²)+1+n`
-/

namespace A181970.P7376507552596930802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A050376 (n + 1) ^ 2).toNat + 1 + (n : ℤ)

end

end A181970.P7376507552596930802

/-! ## A181970.P18368155147379904249

`A000720(A084400(n+2)²)+1+n`
-/

namespace A181970.P18368155147379904249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A084400 (n + 2) ^ 2).toNat + 1 + (n : ℤ)

end

end A181970.P18368155147379904249

/-! ## A181970.P14905106070331698998

`A000720(A084400(n+2)^2)+1+n`
-/

namespace A181970.P14905106070331698998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A084400 (n + 2) ^ 2).toNat + 1 + (n : ℤ)

end

end A181970.P14905106070331698998

/-! ## A181970.P11809148655082986626

`A000720(A050376(n+1)*A050376(n+1))+n+1`
-/

namespace A181970.P11809148655082986626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A050376 (n + 1) * A050376 (n + 1)).toNat + (n + 1 : ℤ)

end

end A181970.P11809148655082986626

/-! ## A181970.P8855670154185264025

`record[A302785((n+2)²)]`
-/

namespace A181970.P8855670154185264025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302785 ((n + 2) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A181970.P8855670154185264025

/-! ## A181970.P15245739787555037776

`record[A302786((n+2)²)]`
-/

namespace A181970.P15245739787555037776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302786 ((n + 2) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A181970.P15245739787555037776

/-! ## A181970.P11443296200144958497

`A302778(A082522(n+1))`
-/

namespace A181970.P11443296200144958497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302778 (A082522 (n + 1)).toNat

end

end A181970.P11443296200144958497

/-!
# A181971: Triangle read by rows: T(n,0) = 1, T(n,n) = floor((n+3)/2) and T(n,k) = T(n-1,k-1) + T(n-1,k), 0 < k < n.

The programs for A181971, the canonical program `A181971.P16449568019096670207` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A181971 has offset 0).

The definition of A181971 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A181971.P16449568019096670207

`A029656(1+n)-A035317(n)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A181971

/-- `A029656(1+n)-A035317(n)` -/
def P16449568019096670207.Spec : Prop :=
  ∀ n, P16449568019096670207.a n = A181971 n

theorem P16449568019096670207.correct : P16449568019096670207.Spec := by
  intro n
  simp only [A181971]

end A181971

/-! ## A181971.P16499907644846232716

`A007318(n)+A035317(n)-A059259(n)`
-/

namespace A181971.P16499907644846232716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + (A035317 n - A059259 n)

end

end A181971.P16499907644846232716

namespace A181971

/-- `A007318(n)+A035317(n)-A059259(n)` -/
def P16499907644846232716.Spec : Prop :=
  ∀ n, P16499907644846232716.a n = A181971 n

end A181971

/-! ## A181971.P10910826726921351225

`A007318(n)+A074909(n)-A035317(n)`
-/

namespace A181971.P10910826726921351225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + (A074909 n - A035317 n)

end

end A181971.P10910826726921351225

namespace A181971

/-- `A007318(n)+A074909(n)-A035317(n)` -/
def P10910826726921351225.Spec : Prop :=
  ∀ n, P10910826726921351225.a n = A181971 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10910826726921351225.correct : P10910826726921351225.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A181971] [A181971.P10910826726921351225.a, A181971.P16449568019096670207.a] [A007318, A007318.P11755526479805562006.a, A029656, A029656.P13202918215397249679.a, A035317, A035317.P15945536660630351488.a, A074909, A074909.P6402560185863182536.a, A038722, A038722.P244822054879230948.a, A128176, A128176.P3128641014163871211.a, A129690, A129690.P14713627052820705592.a, A103451, A103451.P17979688990469160940.f1, A103451.P17979688990469160940.a, A135230, A135230.P16654454892736620254.a]

end A181971

/-! ## A181971.P1201898493759881562

`A035317(n)+A059259(n)-A108561(n)`
-/

namespace A181971.P1201898493759881562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035317 n + (A059259 n - A108561 n)

end

end A181971.P1201898493759881562

namespace A181971

/-- `A035317(n)+A059259(n)-A108561(n)` -/
def P1201898493759881562.Spec : Prop :=
  ∀ n, P1201898493759881562.a n = A181971 n

end A181971

/-! ## A181971.P6244309198353602803

`A029656(n+1)-A128176(A038722(n+1))`
-/

namespace A181971.P6244309198353602803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029656 (n + 1) - A128176 (A038722 (n + 1)).toNat

end

end A181971.P6244309198353602803

namespace A181971

/-- `A029656(n+1)-A128176(A038722(n+1))` -/
def P6244309198353602803.Spec : Prop :=
  ∀ n, P6244309198353602803.a n = A181971 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6244309198353602803.correct : P6244309198353602803.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A181971] [A181971.P6244309198353602803.a, A181971.P16449568019096670207.a] [A029656, A029656.P13202918215397249679.a, A035317, A035317.P15945536660630351488.a, A038722, A038722.P244822054879230948.a, A128176, A128176.P3128641014163871211.a, A007318, A007318.P11755526479805562006.a, A074909, A074909.P6402560185863182536.a, A129690, A129690.P14713627052820705592.a, A103451, A103451.P17979688990469160940.f1, A103451.P17979688990469160940.a, A135230, A135230.P16654454892736620254.a, A059260, A059260.P7169622524633785029.a, A073424, A073424.P15285082429945185433.a]

end A181971

/-!
# A181972: Number of integer pairs (x,y) such that 0<x<y<=n and x*y<=floor(n/2).

The programs for A181972, the canonical program `A181972.P14820601943036584193` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A181972 has offset 1).

The definition of A181972 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A181972.P14820601943036584193

`∑[val(∏{d}[n+1, gcd(2, #)], 4)]`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A181972

/-- `∑[val(∏{d}[n+1, gcd(2, #)], 4)]` -/
def P14820601943036584193.Spec : Prop :=
  ∀ n, (P14820601943036584193.a n : ℤ) = A181972 (n + 1)

theorem P14820601943036584193.correct : P14820601943036584193.Spec := by
  intro n
  simp only [A181972, Nat.add_sub_cancel]

end A181972

/-! ## A181972.P17856749455940537317

`∑[floor(A183063(1+n)/2)]`
-/

namespace A181972.P17856749455940537317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A183063 (1 + n) : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A181972.P17856749455940537317

namespace A181972

/-- `∑[floor(A183063(1+n)/2)]` -/
def P17856749455940537317.Spec : Prop :=
  ∀ n, P17856749455940537317.a n = A181972 (n + 1)

end A181972

/-! ## A181972.P18375293171609413963

`∑[val(∏{d}[n+1, A020639(#)], 4)]`
-/

namespace A181972.P18375293171609413963
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (∏ d ∈ Nat.divisors (f2 n), A020639 d).toNat 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A181972.P18375293171609413963

namespace A181972

/-- `∑[val(∏{d}[n+1, A020639(#)], 4)]` -/
def P18375293171609413963.Spec : Prop :=
  ∀ n, (P18375293171609413963.a n : ℤ) = A181972 (n + 1)

end A181972

/-! ## A181972.P16050841519889409192

`∑[∑{d}[∑[n]%(n+1), A001222(#)%2]]`
-/

namespace A181972.P16050841519889409192
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f3 j) % (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), Int.tmod (A001222 d) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A181972.P16050841519889409192

namespace A181972

/-- `∑[∑{d}[∑[n]%(n+1), A001222(#)%2]]` -/
def P16050841519889409192.Spec : Prop :=
  ∀ n, P16050841519889409192.a n = A181972 (n + 1)

end A181972

/-! ## A181972.P1958304185067992166

`A211264(A065033(n))`
-/

namespace A181972.P1958304185067992166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211264 (A065033 n).toNat

end

end A181972.P1958304185067992166

namespace A181972

/-- `A211264(A065033(n))` -/
def P1958304185067992166.Spec : Prop :=
  ∀ n, P1958304185067992166.a n = A181972 (n + 1)

end A181972

/-! ## A181972.P7072643649361628191

`∑[A004526(A183063(n+1))]`
-/

namespace A181972.P7072643649361628191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A183063 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A181972.P7072643649361628191

namespace A181972

/-- `∑[A004526(A183063(n+1))]` -/
def P7072643649361628191.Spec : Prop :=
  ∀ n, P7072643649361628191.a n = A181972 (n + 1)

end A181972

/-! ## A181972.P14651632521607123338

`A362059(n+1)-A211275(n+1)`
-/

namespace A181972.P14651632521607123338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362059 (n + 1) - A211275 (n + 1)

end

end A181972.P14651632521607123338

namespace A181972

/-- `A362059(n+1)-A211275(n+1)` -/
def P14651632521607123338.Spec : Prop :=
  ∀ n, P14651632521607123338.a n = A181972 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14651632521607123338.correct : P14651632521607123338.Spec := by
  intro n
  simp only [A181972, Nat.add_sub_cancel, A181972.P14651632521607123338.a, A181972.P14820601943036584193.f2, A181972.P14820601943036584193.f1, A181972.P14820601943036584193.a, A211275, A211275.P17918795795607819298.a, A362059, A362059.P13964323751538108829.a, A006218, A006218.P9218434490128439557.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A181972

/-! ## A181972.P12195038548523514655

`∑[val(∏{d}[n+1, or(2, #)], 4)]`
-/

namespace A181972.P12195038548523514655
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (∏ d ∈ Nat.divisors (f2 n), Nat.lor 2 d) 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A181972.P12195038548523514655

namespace A181972

/-- `∑[val(∏{d}[n+1, or(2, #)], 4)]` -/
def P12195038548523514655.Spec : Prop :=
  ∀ n, (P12195038548523514655.a n : ℤ) = A181972 (n + 1)

end A181972

/-! ## A181972.P16520750985178316570

`∑[val(∏{d}[n+1, #], 2*(n+1))]`
-/

namespace A181972.P16520750985178316570
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (∏ d ∈ Nat.divisors (f2 n), d) (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A181972.P16520750985178316570

namespace A181972

/-- `∑[val(∏{d}[n+1, #], 2*(n+1))]` -/
def P16520750985178316570.Spec : Prop :=
  ∀ n, (P16520750985178316570.a n : ℤ) = A181972 (n + 1)

end A181972

/-! ## A181972.P5759912533278240382

`fp[A061408(n)-1]`
-/

namespace A181972.P5759912533278240382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061408 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A181972.P5759912533278240382

namespace A181972

/-- `fp[A061408(n)-1]` -/
def P5759912533278240382.Spec : Prop :=
  ∀ n, (P5759912533278240382.a n : ℤ) = A181972 (n + 1)

end A181972

/-! ## A181972.P8244650526385660002

`∑[A100073(2*(n+1))]`
-/

namespace A181972.P8244650526385660002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100073 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A181972.P8244650526385660002

namespace A181972

/-- `∑[A100073(2*(n+1))]` -/
def P8244650526385660002.Spec : Prop :=
  ∀ n, P8244650526385660002.a n = A181972 (n + 1)

end A181972

/-! ## A181972.P5928017312185177963

`∑[A002265(A094572(2*(n+1)))]`
-/

namespace A181972.P5928017312185177963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A094572 (2 * (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A181972.P5928017312185177963

namespace A181972

/-- `∑[A002265(A094572(2*(n+1)))]` -/
def P5928017312185177963.Spec : Prop :=
  ∀ n, P5928017312185177963.a n = A181972 (n + 1)

end A181972

/-! ## A181972.P5281580950264297957

`∑[A000005(n+1)-A038548(2*(n+1))]`
-/

namespace A181972.P5281580950264297957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) - A038548 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A181972.P5281580950264297957

namespace A181972

/-- `∑[A000005(n+1)-A038548(2*(n+1))]` -/
def P5281580950264297957.Spec : Prop :=
  ∀ n, P5281580950264297957.a n = A181972 (n + 1)

end A181972

/-! ## A181972.P16296845538998292392

`∑[A334954(n+1)-1-A038548(2*(n+1))]`
-/

namespace A181972.P16296845538998292392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334954 (n + 1) - 1 - A038548 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A181972.P16296845538998292392

namespace A181972

/-- `∑[A334954(n+1)-1-A038548(2*(n+1))]` -/
def P16296845538998292392.Spec : Prop :=
  ∀ n, P16296845538998292392.a n = A181972 (n + 1)

end A181972

/-! ## A181972.P1189404456889175658

`∑[∑{d}[n+1, A057427(#)]-A038548(2*(n+1))]`
-/

namespace A181972.P1189404456889175658
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A057427 d - A038548 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A181972.P1189404456889175658

namespace A181972

/-- `∑[∑{d}[n+1, A057427(#)]-A038548(2*(n+1))]` -/
def P1189404456889175658.Spec : Prop :=
  ∀ n, P1189404456889175658.a n = A181972 (n + 1)

end A181972

/-! ## A181972.P14958739163943901277

`∑[A038040(n+1)/(n+1)-A038548(2*(n+1))]`
-/

namespace A181972.P14958739163943901277
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038040 (n + 1) : ℚ) / (n + 1 : ℚ) - (A038548 (2 * (n + 1)) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A181972.P14958739163943901277

namespace A181972

/-- `∑[A038040(n+1)/(n+1)-A038548(2*(n+1))]` -/
def P14958739163943901277.Spec : Prop :=
  ∀ n, P14958739163943901277.a n = (A181972 (n + 1) : ℚ)

end A181972

/-!
# A181973: Prime-generating polynomial: a(n) = 16*n^2 - 300*n + 1447.

The programs for A181973, the canonical program `A181973.P8315557034956440561` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A181973 has offset 0).

The definition of A181973 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A181973.P8315557034956440561

`A226097(2*n)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A181973

/-- `A226097(2*n)` -/
def P8315557034956440561.Spec : Prop :=
  ∀ n, P8315557034956440561.a n = A181973 n

theorem P8315557034956440561.correct : P8315557034956440561.Spec := by
  intro n
  simp only [A181973]

end A181973

/-! ## A181973.P13929479376966743963

`A060566(2+4*n)`
-/

namespace A181973.P13929479376966743963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060566 (2 + 4 * n)

end

end A181973.P13929479376966743963

namespace A181973

/-- `A060566(2+4*n)` -/
def P13929479376966743963.Spec : Prop :=
  ∀ n, P13929479376966743963.a n = A181973 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13929479376966743963.correct : P13929479376966743963.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A181973] [A181973.P13929479376966743963.a, A181973.P8315557034956440561.a] [A060566, A060566.P14043830661255054793.a, A226097, A226097.P9535807455863977560.a]

end A181973

/-! ## A181973.P17355377534949854643

`filter[A226097(n), A021913(#)]`
-/

namespace A181973.P17355377534949854643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226097 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A021913 (f1 j).toNat = 1) n)

end

end A181973.P17355377534949854643

namespace A181973

/-- `filter[A226097(n), A021913(#)]` -/
def P17355377534949854643.Spec : Prop :=
  ∀ n, P17355377534949854643.a n = A181973 n

end A181973

/-! ## A181973.P7987391244747522722

`filter[A226097(n), A038189(#)]`
-/

namespace A181973.P7987391244747522722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226097 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A038189 (f1 j).toNat = 1) n)

end

end A181973.P7987391244747522722

namespace A181973

/-- `filter[A226097(n), A038189(#)]` -/
def P7987391244747522722.Spec : Prop :=
  ∀ n, P7987391244747522722.a n = A181973 n

end A181973

/-! ## A181973.P6102073319631441800

`filter[A226097(n), A089013(#)]`
-/

namespace A181973.P6102073319631441800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226097 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A089013 (f1 j).toNat = 1) n)

end

end A181973.P6102073319631441800

namespace A181973

/-- `filter[A226097(n), A089013(#)]` -/
def P6102073319631441800.Spec : Prop :=
  ∀ n, P6102073319631441800.a n = A181973 n

end A181973

/-!
# A181974: Triangle T(n,k), read by rows, given by (1, 1, -1, 0, 0, 0, 0, 0, 0, 0, ...) DELTA (1, 0, -3, 2, 0, 0, 0, 0, 0, 0, 0, ...) where DELTA is the operator defined in A084938.

The programs for A181974, the canonical program `A181974.P920624845969669506` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A181974 has offset 0).

The definition of A181974 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A181974.P920624845969669506

`T(n-1,k)+T(n-2,k)+T(row(n)-2, col(n)-2)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2, a(4)=3`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A181974

/-- `T(n-1,k)+T(n-2,k)+T(row(n)-2, col(n)-2)` -/
def P920624845969669506.Spec : Prop :=
  ∀ n, (P920624845969669506.a n : ℤ) = A181974 n

theorem P920624845969669506.correct : P920624845969669506.Spec := by
  intro n
  simp only [A181974]

end A181974

/-! ## A181974.P15659854783851705987

`A007895(A151800(A117852(n)²))`
-/

namespace A181974.P15659854783851705987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007895 (A151800 (A117852 n ^ 2).toNat).toNat

end

end A181974.P15659854783851705987

namespace A181974

/-- `A007895(A151800(A117852(n)²))` -/
def P15659854783851705987.Spec : Prop :=
  ∀ n, P15659854783851705987.a n = A181974 n

end A181974

/-! ## A181974.P15031051433117192755

`dr(A341916(A007059(A055248(n))))`
-/

namespace A181974.P15031051433117192755
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A341916 (A007059 (A055248 n).toNat).toNat)

end

end A181974.P15031051433117192755

namespace A181974

/-- `dr(A341916(A007059(A055248(n))))` -/
def P15031051433117192755.Spec : Prop :=
  ∀ n, (P15031051433117192755.a n : ℤ) = A181974 n

end A181974

/-! ## A181974.P10394905391989578088

`A103923(n)+A055641(A008956(n))`
-/

namespace A181974.P10394905391989578088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103923 n + A055641 (A008956 n).toNat

end

end A181974.P10394905391989578088

namespace A181974

/-- `A103923(n)+A055641(A008956(n))` -/
def P10394905391989578088.Spec : Prop :=
  ∀ n, P10394905391989578088.a n = A181974 n

end A181974

/-! ## A181974.P8263832924402955317

`A160086(A048573(n))+A103923(n)`
-/

namespace A181974.P8263832924402955317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160086 (A048573 n).toNat + A103923 n

end

end A181974.P8263832924402955317

namespace A181974

/-- `A160086(A048573(n))+A103923(n)` -/
def P8263832924402955317.Spec : Prop :=
  ∀ n, P8263832924402955317.a n = A181974 n

end A181974

/-!
# A181975: The sequence {1, 2, 3, 4, 5, 4, 3, 2} repeated.

The programs for A181975, the canonical program `A181975.P13488656323094127608` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A181975 has offset 1).

The definition of A181975 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A181975.P13488656323094127608

`abs((n+4)%8-4)+1`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A181975

/-- `abs((n+4)%8-4)+1` -/
def P13488656323094127608.Spec : Prop :=
  ∀ n, P13488656323094127608.a n = A181975 (n + 1)

theorem P13488656323094127608.correct : P13488656323094127608.Spec := by
  intro n
  simp only [A181975, Nat.add_sub_cancel]

end A181975

/-!
# A181976: Expansion of a(q) * b(q)^2 in powers of q where a(), b() are cubic AGM theta functions.

The programs for A181976, there is no canonical definition to state claims against.
-/

/-! ## A181976.P453002052165150106

`A005129(n)/A061347(n+1)`
-/

namespace A181976.P453002052165150106
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005129 n : ℚ) / (A061347 (n + 1) : ℚ)

end

end A181976.P453002052165150106

/-! ## A181976.P14400517354848206909

`A005129(n)/A131713(n+2)`
-/

namespace A181976.P14400517354848206909
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005129 n : ℚ) / (A131713 (n + 2) : ℚ)

end

end A181976.P14400517354848206909

/-! ## A181976.P16038658105241037596

`A005129(n)/Δ[A117967(n)]`
-/

namespace A181976.P16038658105241037596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117967 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005129 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A181976.P16038658105241037596

/-! ## A181976.P2505047144137311693

`A005129(n)/A117188(4*n)`
-/

namespace A181976.P2505047144137311693
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005129 n : ℚ) / (A117188 (4 * n) : ℚ)

end

end A181976.P2505047144137311693

/-! ## A181976.P10785725591666740199

`A005129(n)/A100051(A017353(n))`
-/

namespace A181976.P10785725591666740199
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005129 n : ℚ) / (A100051 (A017353 n).toNat : ℚ)

end

end A181976.P10785725591666740199

/-!
# A181978: Indices of primes in A181938.

The programs for A181978, there is no canonical definition to state claims against.
-/

/-! ## A181978.P5221950632992710154

`A000720(A181938(1+n))`
-/

namespace A181978.P5221950632992710154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A181938 (1 + n)).toNat

end

end A181978.P5221950632992710154

/-! ## A181978.P17253298809665626381

`A049084(A181938(n+1))`
-/

namespace A181978.P17253298809665626381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049084 (A181938 (n + 1)).toNat

end

end A181978.P17253298809665626381

/-! ## A181978.P2145208705899036155

`A230980(A181938(n+1)+1)`
-/

namespace A181978.P2145208705899036155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 (A181938 (n + 1) + 1).toNat

end

end A181978.P2145208705899036155

/-! ## A181978.P17497746489548097609

`filter[A173144(n+1), A099618(#)]`
-/

namespace A181978.P17497746489548097609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173144 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A099618 (f1 j).toNat = 1) n)

end

end A181978.P17497746489548097609

/-! ## A181978.P4704832023838687095

`∩[A091178(n+1), A173144(n+1)]`
-/

namespace A181978.P4704832023838687095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091178 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173144 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A181978.P4704832023838687095

/-! ## A181978.P15068565578570671603

`∩[A173144(n+1), A270191(n+1)]`
-/

namespace A181978.P15068565578570671603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270191 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A181978.P15068565578570671603

/-!
# A181980: Least positive integer m > 1 such that 1 - m^k + m^(2k) - m^(3k) + m^(4k) is prime, where k = A003592(n).

The programs for A181980, there is no canonical definition to state claims against.
-/

/-! ## A181980.P3948369716036641718

`A085398(10*A003592(n+1))`
-/

namespace A181980.P3948369716036641718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085398 (10 * A003592 (n + 1)).toNat

end

end A181980.P3948369716036641718

/-! ## A181980.P51810703263741937

`A085398(A033846(n+1))`
-/

namespace A181980.P51810703263741937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085398 (A033846 (n + 1)).toNat

end

end A181980.P51810703263741937

/-!
# A181982: Expansion of (1 - x^2)^2 * (1 + x)^2 / (1 - x^6) in powers of x.

The programs for A181982, the canonical program `A181982.P8039711668695831568` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A181982 has offset 0).

The definition of A181982 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+2x-x^2-4x^3-x^4+2x^5+x^6)/(1-x^6))` (program `A181982.P8039711668695831568`, by `A181982.P8039711668695831568.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A181982.P18091898419952240182

`a(n-6)` with `a(0)=1, a(1)=2, a(2)=-1, a(3)=-4, a(4)=-1, a(5)=2, a(6)=2`
-/

namespace A181982.P18091898419952240182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, -1, -4, -1, 2, 2] fun n a =>
  a (n - 6)

end

end A181982.P18091898419952240182

namespace A181982

/-- `a(n-6)` -/
def P18091898419952240182.Spec : Prop :=
  ∀ n, P18091898419952240182.a n = A181982 n

/-- Found by the tactic `generating_function`. -/
theorem P18091898419952240182.correct : P18091898419952240182.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A181982, Nat.add_sub_cancel, A181982.P18091898419952240182.a, A181982.P8039711668695831568.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A181982

/-! ## A181982.P8039711668695831568

`ogf((1+2x-x^2-4x^3-x^4+2x^5+x^6)/(1-x^6))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A181982

/-- `ogf((1+2x-x^2-4x^3-x^4+2x^5+x^6)/(1-x^6))` -/
def P8039711668695831568.Spec : Prop :=
  ∀ n, P8039711668695831568.a n = A181982 n

theorem P8039711668695831568.correct : P8039711668695831568.Spec := by
  intro n
  simp only [A181982]

end A181982

/-!
# A181983: a(n) = (-1)^(n+1) * n.

The programs for A181983, the canonical program `A181983.P3699358180015306672` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A181983 has offset 0).

The definition of A181983 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(-1)^(n+1)*n` (program `A181983.P3699358180015306672`, by `A181983.P3699358180015306672.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A181983.P7363289095731013975

`ogf(x/(1+2x+x^2))`
-/

namespace A181983.P7363289095731013975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, 2, 1] n

end

end A181983.P7363289095731013975

namespace A181983

/-- `ogf(x/(1+2x+x^2))` -/
def P7363289095731013975.Spec : Prop :=
  ∀ n, P7363289095731013975.a n = A181983 n

/-- Found by the tactic `generating_function`. -/
theorem P7363289095731013975.correct : P7363289095731013975.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A181983, Nat.add_sub_cancel, A181983.P7363289095731013975.a, A181983.P3699358180015306672.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A181983

/-! ## A181983.P3699358180015306672

`(-1)^(n+1)*n`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A181983

/-- `(-1)^(n+1)*n` -/
def P3699358180015306672.Spec : Prop :=
  ∀ n, P3699358180015306672.a n = A181983 n

theorem P3699358180015306672.correct : P3699358180015306672.Spec := by
  intro n
  simp only [A181983]

end A181983

/-! ## A181983.P1268741944855499900

`-A038608(n)`
-/

namespace A181983.P1268741944855499900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A038608 n

end

end A181983.P1268741944855499900

namespace A181983

/-- `-A038608(n)` -/
def P1268741944855499900.Spec : Prop :=
  ∀ n, P1268741944855499900.a n = A181983 n

/-- Found by the tactic `unfold_references`. -/
theorem P1268741944855499900.correct : P1268741944855499900.Spec := by
  intro n
  simp only [A181983, Nat.add_sub_cancel, A181983.P1268741944855499900.a, A181983.P3699358180015306672.a, A038608, A038608.P11893247063823867553.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A181983

/-! ## A181983.P4434167270412269662

`(n-xor(1, n))*n`
-/

namespace A181983.P4434167270412269662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - (Nat.xor 1 n : ℤ)) * (n : ℤ)

end

end A181983.P4434167270412269662

namespace A181983

/-- `(n-xor(1, n))*n` -/
def P4434167270412269662.Spec : Prop :=
  ∀ n, P4434167270412269662.a n = A181983 n

end A181983

/-! ## A181983.P2965765473715475576

`n/(n-xor(1, n))`
-/

namespace A181983.P2965765473715475576
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / ((n : ℤ) - (Nat.xor 1 n : ℤ) : ℚ)

end

end A181983.P2965765473715475576

namespace A181983

/-- `n/(n-xor(1, n))` -/
def P2965765473715475576.Spec : Prop :=
  ∀ n, P2965765473715475576.a n = (A181983 n : ℚ)

end A181983

/-! ## A181983.P14203227045218152684

`xor(1, -a(n-1))` with `a(0)=0`
-/

namespace A181983.P14203227045218152684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.xor 1 (-a (n - 1))

end

end A181983.P14203227045218152684

namespace A181983

/-- `xor(1, -a(n-1))` -/
def P14203227045218152684.Spec : Prop :=
  ∀ n, P14203227045218152684.a n = A181983 n

end A181983

/-! ## A181983.P7535345605956445463

`n/(-1)^xor(1, n)`
-/

namespace A181983.P7535345605956445463
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / ((-1) ^ Nat.xor 1 n : ℚ)

end

end A181983.P7535345605956445463

namespace A181983

/-- `n/(-1)^xor(1, n)` -/
def P7535345605956445463.Spec : Prop :=
  ∀ n, P7535345605956445463.a n = (A181983 n : ℚ)

end A181983

/-! ## A181983.P9349219955124688864

`n/(Δ[or(1, n)]-1)`
-/

namespace A181983.P9349219955124688864
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - 1 : ℚ)

end

end A181983.P9349219955124688864

namespace A181983

/-- `n/(Δ[or(1, n)]-1)` -/
def P9349219955124688864.Spec : Prop :=
  ∀ n, P9349219955124688864.a n = (A181983 n : ℚ)

end A181983

/-! ## A181983.P9368753019986378370

`gcd(2, n)-Δ[lcm(2, n)]`
-/

namespace A181983.P9368753019986378370
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n : ℤ) - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A181983.P9368753019986378370

namespace A181983

/-- `gcd(2, n)-Δ[lcm(2, n)]` -/
def P9368753019986378370.Spec : Prop :=
  ∀ n, P9368753019986378370.a n = A181983 n

end A181983

/-! ## A181983.P15844299491506509632

`n/cos(π*(n+1))`
-/

namespace A181983.P15844299491506509632
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) / Real.cos (Real.pi * (n + 1 : ℝ))

end

end A181983.P15844299491506509632

namespace A181983

/-- `n/cos(π*(n+1))` -/
def P15844299491506509632.Spec : Prop :=
  ∀ n, P15844299491506509632.a n = (A181983 n : ℝ)

end A181983

/-! ## A181983.P15613490572891760986

`n/(2*n%2-1)`
-/

namespace A181983.P15613490572891760986
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (((2 * (n % 2) : ℕ) : ℤ) - 1 : ℚ)

end

end A181983.P15613490572891760986

namespace A181983

/-- `n/(2*n%2-1)` -/
def P15613490572891760986.Spec : Prop :=
  ∀ n, P15613490572891760986.a n = (A181983 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P15613490572891760986.correct : P15613490572891760986.Spec := by
  sequence_tactic Tactics.offset_window_closers [A181983] [A181983.P15613490572891760986.a, A181983.P3699358180015306672.a] []

end A181983

/-! ## A181983.P8592196694997346940

`lcm(4, 2*n)-3*n`
-/

namespace A181983.P8592196694997346940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 4 (2 * n) : ℤ) - (3 * n : ℤ)

end

end A181983.P8592196694997346940

namespace A181983

/-- `lcm(4, 2*n)-3*n` -/
def P8592196694997346940.Spec : Prop :=
  ∀ n, P8592196694997346940.a n = A181983 n

end A181983

/-! ## A181983.P16582264447591368898

`n/(2*and(1, n)-1)`
-/

namespace A181983.P16582264447591368898
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / ((2 * Nat.land 1 n : ℤ) - 1 : ℚ)

end

end A181983.P16582264447591368898

namespace A181983

/-- `n/(2*and(1, n)-1)` -/
def P16582264447591368898.Spec : Prop :=
  ∀ n, P16582264447591368898.a n = (A181983 n : ℚ)

end A181983

/-! ## A181983.P17348052293765966855

`n*(2*n)%4-n`
-/

namespace A181983.P17348052293765966855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n * (2 * n % 4) : ℕ) : ℤ) - (n : ℤ)

end

end A181983.P17348052293765966855

namespace A181983

/-- `n*(2*n)%4-n` -/
def P17348052293765966855.Spec : Prop :=
  ∀ n, P17348052293765966855.a n = A181983 n

end A181983

/-! ## A181983.P13279698209611734710

`xor(n-1, -(-1)^n)`
-/

namespace A181983.P13279698209611734710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((n : ℤ) - 1) (-((-1) ^ n))

end

end A181983.P13279698209611734710

namespace A181983

/-- `xor(n-1, -(-1)^n)` -/
def P13279698209611734710.Spec : Prop :=
  ∀ n, P13279698209611734710.a n = A181983 n

end A181983

/-! ## A181983.P7617589214476785933

`n/(and(2, Δ[n²])-1)`
-/

namespace A181983.P7617589214476785933
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (Int.land 2 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) - 1 : ℚ)

end

end A181983.P7617589214476785933

namespace A181983

/-- `n/(and(2, Δ[n²])-1)` -/
def P7617589214476785933.Spec : Prop :=
  ∀ n, P7617589214476785933.a n = (A181983 n : ℚ)

end A181983

/-! ## A181983.P2650860018769253785

`n*(-1)^a(n-1)` with `a(0)=0`
-/

namespace A181983.P2650860018769253785
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [0] fun n a =>
  (n : ℝ) * (-1 : ℝ) ^ (a (n - 1))

end

end A181983.P2650860018769253785

namespace A181983

/-- `n*(-1)^a(n-1)` -/
def P2650860018769253785.Spec : Prop :=
  ∀ n, P2650860018769253785.a n = (A181983 n : ℝ)

end A181983

/-! ## A181983.P2179221779975317870

`n/(-1)^a(n-1)` with `a(0)=0`
-/

namespace A181983.P2179221779975317870
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [0] fun n a =>
  (n : ℝ) / (-1 : ℝ) ^ (a (n - 1))

end

end A181983.P2179221779975317870

namespace A181983

/-- `n/(-1)^a(n-1)` -/
def P2179221779975317870.Spec : Prop :=
  ∀ n, P2179221779975317870.a n = (A181983 n : ℝ)

end A181983

/-! ## A181983.P5900794301023069567

`n/(-1)^((n+1)%2)`
-/

namespace A181983.P5900794301023069567
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / ((-1) ^ ((n + 1) % 2) : ℚ)

end

end A181983.P5900794301023069567

namespace A181983

/-- `n/(-1)^((n+1)%2)` -/
def P5900794301023069567.Spec : Prop :=
  ∀ n, P5900794301023069567.a n = (A181983 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P5900794301023069567.correct : P5900794301023069567.Spec := by
  sequence_tactic Tactics.offset_window_closers [A181983] [A181983.P5900794301023069567.a, A181983.P3699358180015306672.a] []

end A181983

/-! ## A181983.P10915202151531883662

`n/(-1)^lcm(3, n+1)`
-/

namespace A181983.P10915202151531883662
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / ((-1) ^ Nat.lcm 3 (n + 1) : ℚ)

end

end A181983.P10915202151531883662

namespace A181983

/-- `n/(-1)^lcm(3, n+1)` -/
def P10915202151531883662.Spec : Prop :=
  ∀ n, P10915202151531883662.a n = (A181983 n : ℚ)

end A181983

/-!
# A181984: INVERT transform of A028310.

The programs for A181984, the canonical program `A181984.P13479675070080437777` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A181984 has offset 0).

The definition of A181984 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A181984.P12357395428134819884

`ogf((1-x+x^2)/(1-3x+2x^2-x^3))`
-/

namespace A181984.P12357395428134819884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 1] [1, -3, 2, -1] n

end

end A181984.P12357395428134819884

namespace A181984

/-- `ogf((1-x+x^2)/(1-3x+2x^2-x^3))` -/
def P12357395428134819884.Spec : Prop :=
  ∀ n, P12357395428134819884.a n = A181984 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12357395428134819884.correct : P12357395428134819884.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A181984, Nat.add_sub_cancel, A181984.P12357395428134819884.a, A181984.P13479675070080437777.a, A034943, A034943.P7979161656748620110.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1, 1] [1, -3, 2, -1] [1] [1, -3, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A181984

/-! ## A181984.P13479675070080437777

`A034943(n+2)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A181984

/-- `A034943(n+2)` -/
def P13479675070080437777.Spec : Prop :=
  ∀ n, P13479675070080437777.a n = A181984 n

theorem P13479675070080437777.correct : P13479675070080437777.Spec := by
  intro n
  simp only [A181984]

end A181984

/-! ## A181984.P773440687906295402

`A000931(3*n+6)`
-/

namespace A181984.P773440687906295402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 (3 * n + 6)

end

end A181984.P773440687906295402

namespace A181984

/-- `A000931(3*n+6)` -/
def P773440687906295402.Spec : Prop :=
  ∀ n, P773440687906295402.a n = A181984 n

end A181984

/-! ## A181984.P3906088055687149130

`A182097(3*(n+1))`
-/

namespace A181984.P3906088055687149130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182097 (3 * (n + 1))

end

end A181984.P3906088055687149130

namespace A181984

/-- `A182097(3*(n+1))` -/
def P3906088055687149130.Spec : Prop :=
  ∀ n, P3906088055687149130.a n = A181984 n

end A181984

/-! ## A181984.P2187861294380938519

`A134816(3*n+2)`
-/

namespace A181984.P2187861294380938519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134816 (3 * n + 2)

end

end A181984.P2187861294380938519

namespace A181984

/-- `A134816(3*n+2)` -/
def P2187861294380938519.Spec : Prop :=
  ∀ n, P2187861294380938519.a n = A181984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2187861294380938519.correct : P2187861294380938519.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A181984] [A181984.P2187861294380938519.a, A181984.P13479675070080437777.a] [A034943, A034943.P7979161656748620110.a, A134816, A134816.P8825365697420007670.a]

end A181984

/-! ## A181984.P17155136354877006029

`A127682(6*n+2)`
-/

namespace A181984.P17155136354877006029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127682 (6 * n + 2)

end

end A181984.P17155136354877006029

namespace A181984

/-- `A127682(6*n+2)` -/
def P17155136354877006029.Spec : Prop :=
  ∀ n, P17155136354877006029.a n = A181984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17155136354877006029.correct : P17155136354877006029.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A181984] [A181984.P17155136354877006029.a, A181984.P13479675070080437777.a] [A034943, A034943.P7979161656748620110.a, A127682, A127682.P2283335698202892744.a]

end A181984

/-! ## A181984.P16785069172358373513

`A078027(3*n+8)`
-/

namespace A181984.P16785069172358373513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078027 (3 * n + 8)

end

end A181984.P16785069172358373513

namespace A181984

/-- `A078027(3*n+8)` -/
def P16785069172358373513.Spec : Prop :=
  ∀ n, P16785069172358373513.a n = A181984 n

end A181984

/-! ## A181984.P8489861662827943910

`A133034(3*n+10)`
-/

namespace A181984.P8489861662827943910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133034 (3 * n + 10)

end

end A181984.P8489861662827943910

namespace A181984

/-- `A133034(3*n+10)` -/
def P8489861662827943910.Spec : Prop :=
  ∀ n, P8489861662827943910.a n = A181984 n

end A181984

/-! ## A181984.P3156033766375441885

`A052954(3*(n+1))-1`
-/

namespace A181984.P3156033766375441885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052954 (3 * (n + 1)) - 1

end

end A181984.P3156033766375441885

namespace A181984

/-- `A052954(3*(n+1))-1` -/
def P3156033766375441885.Spec : Prop :=
  ∀ n, P3156033766375441885.a n = A181984 n

end A181984

/-! ## A181984.P11036156877889884967

`A095263(n)+a(n-1)` with `a(0)=1`
-/

namespace A181984.P11036156877889884967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A095263 n + a (n - 1)

end

end A181984.P11036156877889884967

namespace A181984

/-- `A095263(n)+a(n-1)` -/
def P11036156877889884967.Spec : Prop :=
  ∀ n, P11036156877889884967.a n = A181984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11036156877889884967.correct : P11036156877889884967.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A181984] [A181984.P11036156877889884967.a, A181984.P13479675070080437777.a] [A034943, A034943.P7979161656748620110.a, A095263, A095263.P8832766277265287307.a]

end A181984

/-! ## A181984.P5584130222983035636

`A010912(n-2)+a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A181984.P5584130222983035636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A010912 (n - 2) + a (n - 1)

end

end A181984.P5584130222983035636

namespace A181984

/-- `A010912(n-2)+a(n-1)` -/
def P5584130222983035636.Spec : Prop :=
  ∀ n, P5584130222983035636.a n = A181984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5584130222983035636.correct : P5584130222983035636.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A181984] [A181984.P5584130222983035636.a, A181984.P13479675070080437777.a] [A010912, A010912.P8694227196274045684.a, A034943, A034943.P7979161656748620110.a]

end A181984

/-! ## A181984.P11636061800012307036

`∑[A134816(A008486(n))]`
-/

namespace A181984.P11636061800012307036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134816 (A008486 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A181984.P11636061800012307036

namespace A181984

/-- `∑[A134816(A008486(n))]` -/
def P11636061800012307036.Spec : Prop :=
  ∀ n, P11636061800012307036.a n = A181984 n

end A181984

/-! ## A181984.P8916291357495224717

`A228361(A033627(n+2))`
-/

namespace A181984.P8916291357495224717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228361 (A033627 (n + 2)).toNat

end

end A181984.P8916291357495224717

namespace A181984

/-- `A228361(A033627(n+2))` -/
def P8916291357495224717.Spec : Prop :=
  ∀ n, P8916291357495224717.a n = A181984 n

end A181984

/-! ## A181984.P1791498493390944856

`A023434(A004273(n)+n)+1`
-/

namespace A181984.P1791498493390944856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023434 (A004273 n + (n : ℤ)).toNat + 1

end

end A181984.P1791498493390944856

namespace A181984

/-- `A023434(A004273(n)+n)+1` -/
def P1791498493390944856.Spec : Prop :=
  ∀ n, P1791498493390944856.a n = A181984 n

end A181984

/-! ## A181984.P9052692523179289821

`record[A078027(∑[A108715(n)]+n)]`
-/

namespace A181984.P9052692523179289821
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108715 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078027 (∑ j ∈ Finset.range (n + 1), f2 j + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A181984.P9052692523179289821

namespace A181984

/-- `record[A078027(∑[A108715(n)]+n)]` -/
def P9052692523179289821.Spec : Prop :=
  ∀ n, P9052692523179289821.a n = A181984 n

end A181984

/-! ## A181984.P2489194192005606058

`3*a(n-1)-2*a(n-2)+a(n-3)` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A181984.P2489194192005606058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2) + a (n - 3)

end

end A181984.P2489194192005606058

namespace A181984

/-- `3*a(n-1)-2*a(n-2)+a(n-3)` -/
def P2489194192005606058.Spec : Prop :=
  ∀ n, P2489194192005606058.a n = A181984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2489194192005606058.correct : P2489194192005606058.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A181984] [A181984.P2489194192005606058.a, A181984.P13479675070080437777.a] [A034943, A034943.P7979161656748620110.a]

end A181984

/-! ## A181984.P15848909764100513984

`Δ[A052921(n)]`
-/

namespace A181984.P15848909764100513984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052921 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A181984.P15848909764100513984

namespace A181984

/-- `Δ[A052921(n)]` -/
def P15848909764100513984.Spec : Prop :=
  ∀ n, P15848909764100513984.a n = A181984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15848909764100513984.correct : P15848909764100513984.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A181984] [A181984.P15848909764100513984.f1, A181984.P15848909764100513984.a, A181984.P13479675070080437777.a] [A034943, A034943.P7979161656748620110.a, A052921, A052921.P10942325696102487285.a]

end A181984

/-! ## A181984.P10736878254849212945

`A159328(n)/2`
-/

namespace A181984.P10736878254849212945
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A159328 n : ℚ) / 2

end

end A181984.P10736878254849212945

namespace A181984

/-- `A159328(n)/2` -/
def P10736878254849212945.Spec : Prop :=
  ∀ n, P10736878254849212945.a n = (A181984 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10736878254849212945.correct : P10736878254849212945.Spec := by
  intro n
  simp only [A181984, Nat.add_sub_cancel, A181984.P10736878254849212945.a, A181984.P13479675070080437777.a, A034943, A034943.P7979161656748620110.a, A159328, A159328.P6853743607200588841.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A181984

/-! ## A181984.P11764053635859738651

`Δ[A329244(n+1)]`
-/

namespace A181984.P11764053635859738651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329244 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A181984.P11764053635859738651

namespace A181984

/-- `Δ[A329244(n+1)]` -/
def P11764053635859738651.Spec : Prop :=
  ∀ n, P11764053635859738651.a n = A181984 n

end A181984

/-! ## A181984.P507597064810670076

`A068924(3*(n+1))/2`
-/

namespace A181984.P507597064810670076
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A068924 (3 * (n + 1)) : ℚ) / 2

end

end A181984.P507597064810670076

namespace A181984

/-- `A068924(3*(n+1))/2` -/
def P507597064810670076.Spec : Prop :=
  ∀ n, P507597064810670076.a n = (A181984 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P507597064810670076.correct : P507597064810670076.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A181984] [A181984.P507597064810670076.a, A181984.P13479675070080437777.a] [A034943, A034943.P7979161656748620110.a, A068924, A068924.P2546220936895595989.a]

end A181984

/-!
# A181985: Generalized Euler numbers. Square array A(n,k), n >= 1, k >= 0, read by antidiagonals. A(n,k) = n-alternating permutations of length n*k.

The programs for A181985, there is no canonical definition to state claims against.
-/

/-! ## A181985.P3328898027638768764

`abs(A260877(comp[∑[n]]))`
-/

namespace A181985.P3328898027638768764
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A260877 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)|

end

end A181985.P3328898027638768764

/-!
# A181986: Digitally balanced numbers: ternary numbers which have the same number of 0's as 1's as 2's.

The programs for A181986, the canonical program `A181986.P5234309693359070202` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A181986 has offset 1).

The definition of A181986 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 347 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A181986.P5234309693359070202

`A007089(A049354(1+n))`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A181986

/-- `A007089(A049354(1+n))` -/
def P5234309693359070202.Spec : Prop :=
  ∀ n, P5234309693359070202.a n = A181986 (n + 1)

theorem P5234309693359070202.correct : P5234309693359070202.Spec := by
  intro n
  simp only [A181986, Nat.add_sub_cancel]

end A181986

/-!
# A181988: If n is odd, a(n) = (n+1)/2; if n is even, a(n) = a(n/2) + A003602(n).

The programs for A181988, the canonical program `A181988.P6768559129986484408` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A181988 has offset 1).

The definition of A181988 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003602, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A181988.P6768559129986484408

`A001511(n+1)*A003602(n+1)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A181988

/-- `A001511(n+1)*A003602(n+1)` -/
def P6768559129986484408.Spec : Prop :=
  ∀ n, P6768559129986484408.a n = A181988 (n + 1)

theorem P6768559129986484408.correct : P6768559129986484408.Spec := by
  intro n
  simp only [A181988, Nat.add_sub_cancel]

end A181988

/-! ## A181988.P7846162057497176492

`(val(n+1, 2)+1)*(floor(n/(xor(n, n+1)+1))+1)`
-/

namespace A181988.P7846162057497176492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (n + 1) 2 + 1 : ℤ) * (⌊(n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌋ + 1)

end

end A181988.P7846162057497176492

namespace A181988

/-- `(val(n+1, 2)+1)*(floor(n/(xor(n, n+1)+1))+1)` -/
def P7846162057497176492.Spec : Prop :=
  ∀ n, P7846162057497176492.a n = A181988 (n + 1)

end A181988

/-! ## A181988.P4211939309788086748

`(val(n+1, 2)+1)*((n+1)/2^val(n+1, 2)+1)/2`
-/

namespace A181988.P4211939309788086748
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (n + 1) 2 + 1 : ℚ) * (((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ) + 1) / 2)

end

end A181988.P4211939309788086748

namespace A181988

/-- `(val(n+1, 2)+1)*((n+1)/2^val(n+1, 2)+1)/2` -/
def P4211939309788086748.Spec : Prop :=
  ∀ n, P4211939309788086748.a n = (A181988 (n + 1) : ℚ)

end A181988

/-! ## A181988.P9722870848933730384

`(val(n+1, 2)+1)*((n+1)/and(n+1, -(n+1))+1)/2`
-/

namespace A181988.P9722870848933730384
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (n + 1) 2 + 1 : ℚ) * (((n + 1 : ℚ) / (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ) + 1) / 2)

end

end A181988.P9722870848933730384

namespace A181988

/-- `(val(n+1, 2)+1)*((n+1)/and(n+1, -(n+1))+1)/2` -/
def P9722870848933730384.Spec : Prop :=
  ∀ n, P9722870848933730384.a n = (A181988 (n + 1) : ℚ)

end A181988

/-! ## A181988.P14906019754445976724

`((n+1)/and(n+1, -(n+1))+1)/2*log2(xor(n, n+1)+1)`
-/

namespace A181988.P14906019754445976724
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (((n + 1 : ℚ) / (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ) + 1) / 2 : ℝ) * Real.logb 2 (Nat.xor n (n + 1) + 1 : ℝ)

end

end A181988.P14906019754445976724

namespace A181988

/-- `((n+1)/and(n+1, -(n+1))+1)/2*log2(xor(n, n+1)+1)` -/
def P14906019754445976724.Spec : Prop :=
  ∀ n, P14906019754445976724.a n = (A181988 (n + 1) : ℝ)

end A181988

/-! ## A181988.P12603539811556222

`(log2(1-and(n, n+1)+n)+1)*(floor(n/(xor(n, n+1)+1))+1)`
-/

namespace A181988.P12603539811556222
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Real.logb 2 (1 - (Nat.land n (n + 1) : ℤ) + (n : ℤ) : ℝ) + 1) * (⌊(n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌋ + 1 : ℝ)

end

end A181988.P12603539811556222

namespace A181988

/-- `(log2(1-and(n, n+1)+n)+1)*(floor(n/(xor(n, n+1)+1))+1)` -/
def P12603539811556222.Spec : Prop :=
  ∀ n, P12603539811556222.a n = (A181988 (n + 1) : ℝ)

end A181988

/-! ## A181988.P3985440363392864551

`(log2(1-and(n, n+1)+n)+1)*ceil((n+1)/(xor(n, n+1)+1))`
-/

namespace A181988.P3985440363392864551
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Real.logb 2 (1 - (Nat.land n (n + 1) : ℤ) + (n : ℤ) : ℝ) + 1) * (⌈(n + 1 : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌉ : ℝ)

end

end A181988.P3985440363392864551

namespace A181988

/-- `(log2(1-and(n, n+1)+n)+1)*ceil((n+1)/(xor(n, n+1)+1))` -/
def P3985440363392864551.Spec : Prop :=
  ∀ n, P3985440363392864551.a n = (A181988 (n + 1) : ℝ)

end A181988

/-! ## A181988.P4745012508146709477

`((n+1)/and(n+1, -(n+1))+1)/2*∑{e}[xor(n, n+1)+1, #]`
-/

namespace A181988.P4745012508146709477
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (n + 1) + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℚ) / (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ) + 1) / 2 * ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℚ)

end

end A181988.P4745012508146709477

namespace A181988

/-- `((n+1)/and(n+1, -(n+1))+1)/2*∑{e}[xor(n, n+1)+1, #]` -/
def P4745012508146709477.Spec : Prop :=
  ∀ n, P4745012508146709477.a n = (A181988 (n + 1) : ℚ)

end A181988

/-! ## A181988.P1848127971582408912

`((n+1)/and(n+1, -(n+1))+1)/2*∏{e}[xor(n, n+1)+1, #]`
-/

namespace A181988.P1848127971582408912
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (n + 1) + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℚ) / (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ) + 1) / 2 * ((∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℚ)

end

end A181988.P1848127971582408912

namespace A181988

/-- `((n+1)/and(n+1, -(n+1))+1)/2*∏{e}[xor(n, n+1)+1, #]` -/
def P1848127971582408912.Spec : Prop :=
  ∀ n, P1848127971582408912.a n = (A181988 (n + 1) : ℚ)

end A181988

/-! ## A181988.P9969461087286590183

`(log2(and(n+1, -(n+1)))+1)*((n+1)/and(n+1, -(n+1))+1)/2`
-/

namespace A181988.P9969461087286590183
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Real.logb 2 (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℝ) + 1) * (((n + 1 : ℚ) / (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ) + 1) / 2 : ℝ)

end

end A181988.P9969461087286590183

namespace A181988

/-- `(log2(and(n+1, -(n+1)))+1)*((n+1)/and(n+1, -(n+1))+1)/2` -/
def P9969461087286590183.Spec : Prop :=
  ∀ n, P9969461087286590183.a n = (A181988 (n + 1) : ℝ)

end A181988

/-! ## A181988.P15422388504080436703

`((n+1)/and(n+1, -(n+1))+1)/2*A001222(xor(n, n+1)+1)`
-/

namespace A181988.P15422388504080436703
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℚ) / (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ) + 1) / 2 * (A001222 (Nat.xor n (n + 1) + 1) : ℚ)

end

end A181988.P15422388504080436703

namespace A181988

/-- `((n+1)/and(n+1, -(n+1))+1)/2*A001222(xor(n, n+1)+1)` -/
def P15422388504080436703.Spec : Prop :=
  ∀ n, P15422388504080436703.a n = (A181988 (n + 1) : ℚ)

end A181988

/-! ## A181988.P4002028449206095474

`((n+1)/and(n+1, -(n+1))+1)/2*A000005(and(n+1, -(n+1)))`
-/

namespace A181988.P4002028449206095474
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℚ) / (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ) + 1) / 2 * (A000005 (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ))).toNat : ℚ)

end

end A181988.P4002028449206095474

namespace A181988

/-- `((n+1)/and(n+1, -(n+1))+1)/2*A000005(and(n+1, -(n+1)))` -/
def P4002028449206095474.Spec : Prop :=
  ∀ n, P4002028449206095474.a n = (A181988 (n + 1) : ℚ)

end A181988

/-! ## A181988.P12161968607414806627

`(A001222(or(n, n+1)-n)+1)*((n+1)/and(n+1, -(n+1))+1)/2`
-/

namespace A181988.P12161968607414806627
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001222 (Nat.lor n (n + 1) - n) + 1 : ℚ) * (((n + 1 : ℚ) / (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ) + 1) / 2)

end

end A181988.P12161968607414806627

namespace A181988

/-- `(A001222(or(n, n+1)-n)+1)*((n+1)/and(n+1, -(n+1))+1)/2` -/
def P12161968607414806627.Spec : Prop :=
  ∀ n, P12161968607414806627.a n = (A181988 (n + 1) : ℚ)

end A181988

/-! ## A181988.P7954341124063944126

`(A025480(n)+1)*Δ[A005187(n)]`
-/

namespace A181988.P7954341124063944126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A025480 n + 1) * (f1 (n + 1) - f1 n)

end

end A181988.P7954341124063944126

namespace A181988

/-- `(A025480(n)+1)*Δ[A005187(n)]` -/
def P7954341124063944126.Spec : Prop :=
  ∀ n, P7954341124063944126.a n = A181988 (n + 1)

end A181988

/-! ## A181988.P17611600389063390890

`A349347(n+1)-A349346(n+1)`
-/

namespace A181988.P17611600389063390890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349347 (n + 1) - A349346 (n + 1)

end

end A181988.P17611600389063390890

namespace A181988

/-- `A349347(n+1)-A349346(n+1)` -/
def P17611600389063390890.Spec : Prop :=
  ∀ n, P17611600389063390890.a n = A181988 (n + 1)

end A181988

/-! ## A181988.P13996601059470534163

`(A025480(n)+1)*A001511(n+1)`
-/

namespace A181988.P13996601059470534163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A025480 n + 1) * A001511 (n + 1)

end

end A181988.P13996601059470534163

namespace A181988

/-- `(A025480(n)+1)*A001511(n+1)` -/
def P13996601059470534163.Spec : Prop :=
  ∀ n, P13996601059470534163.a n = A181988 (n + 1)

end A181988

/-! ## A181988.P16026715055627652058

`(A085058(n)-1)*A003602(n+1)`
-/

namespace A181988.P16026715055627652058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A085058 n - 1) * A003602 (n + 1)

end

end A181988.P16026715055627652058

namespace A181988

/-- `(A085058(n)-1)*A003602(n+1)` -/
def P16026715055627652058.Spec : Prop :=
  ∀ n, P16026715055627652058.a n = A181988 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16026715055627652058.correct : P16026715055627652058.Spec := by
  intro n
  simp only [A181988, Nat.add_sub_cancel, A181988.P16026715055627652058.a, A181988.P6768559129986484408.a, A001511, A001511.P17146462531039486101.a, A003602, A003602.P7612175048291952394.a, A085058, A085058.P14130226451424256143.a, A006519, A006519.P10435570611646570274.a, A110963, A110963.P3344771894533151408.a, A025480, A025480.P15873863116418380882.a, A171977, A171977.P14092944863121073856.a, A038712, A038712.P3404197303190209645.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A181988

/-! ## A181988.P12793530577859918506

`(A007814(n+1)+1)*A003602(n+1)`
-/

namespace A181988.P12793530577859918506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A007814 (n + 1) + 1) * A003602 (n + 1)

end

end A181988.P12793530577859918506

namespace A181988

/-- `(A007814(n+1)+1)*A003602(n+1)` -/
def P12793530577859918506.Spec : Prop :=
  ∀ n, P12793530577859918506.a n = A181988 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12793530577859918506.correct : P12793530577859918506.Spec := by
  intro n
  simp only [A181988, Nat.add_sub_cancel, A181988.P12793530577859918506.a, A181988.P6768559129986484408.a, A001511, A001511.P17146462531039486101.a, A003602, A003602.P7612175048291952394.a, A007814, A007814.P13537437864234730737.a, A006519, A006519.P10435570611646570274.a, A110963, A110963.P3344771894533151408.a, A025480, A025480.P15873863116418380882.a, A171977, A171977.P14092944863121073856.a, A038712, A038712.P3404197303190209645.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A181988

/-! ## A181988.P18052800426634470192

`A001511(n+1)*A110963(2*n+1)`
-/

namespace A181988.P18052800426634470192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (n + 1) * A110963 (2 * n + 1)

end

end A181988.P18052800426634470192

namespace A181988

/-- `A001511(n+1)*A110963(2*n+1)` -/
def P18052800426634470192.Spec : Prop :=
  ∀ n, P18052800426634470192.a n = A181988 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18052800426634470192.correct : P18052800426634470192.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A181988] [A181988.P18052800426634470192.a, A181988.P6768559129986484408.a] [A001511, A001511.P17146462531039486101.a, A003602, A003602.P7612175048291952394.a, A110963, A110963.P3344771894533151408.a, A006519, A006519.P10435570611646570274.a, A025480, A025480.P15873863116418380882.a, A171977, A171977.P14092944863121073856.a, A038712, A038712.P3404197303190209645.a]

end A181988

/-! ## A181988.P10903471504068017609

`∑{d}[n+1, A113415(#)*A209635((n+1)/#)]`
-/

namespace A181988.P10903471504068017609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A113415 d * A209635 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A181988.P10903471504068017609

namespace A181988

/-- `∑{d}[n+1, A113415(#)*A209635((n+1)/#)]` -/
def P10903471504068017609.Spec : Prop :=
  ∀ n, P10903471504068017609.a n = A181988 (n + 1)

end A181988

/-!
# A181989: Number of independent sets of nodes in graph C_5 X P_n (n >= 0).

The programs for A181989, the canonical program `A181989.P17985924312246638134` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A181989 has offset 0).

The definition of A181989 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A181989.P6891950544866369635

`ogf((1+4x-x^2)/(1-7x-5x^2+x^3))`
-/

namespace A181989.P6891950544866369635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, -1] [1, -7, -5, 1] n

end

end A181989.P6891950544866369635

namespace A181989

/-- `ogf((1+4x-x^2)/(1-7x-5x^2+x^3))` -/
def P6891950544866369635.Spec : Prop :=
  ∀ n, P6891950544866369635.a n = A181989 n

/-- Found by the tactic `generating_function`. -/
theorem P6891950544866369635.correct : P6891950544866369635.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A181989, Nat.add_sub_cancel, A181989.P6891950544866369635.a, A181989.P17985924312246638134.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A181989

/-! ## A181989.P17985924312246638134

`7*a(n-1)+5*a(n-2)-a(n-3)` with `a(0)=1, a(1)=11, a(2)=81`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A181989

/-- `7*a(n-1)+5*a(n-2)-a(n-3)` -/
def P17985924312246638134.Spec : Prop :=
  ∀ n, P17985924312246638134.a n = A181989 n

theorem P17985924312246638134.correct : P17985924312246638134.Spec := by
  intro n
  simp only [A181989]

end A181989

/-! ## A181989.P17035659310462844701

`A052528(3*n+1)/A000079(n)`
-/

namespace A181989.P17035659310462844701
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052528 (3 * n + 1) : ℚ) / (A000079 n : ℚ)

end

end A181989.P17035659310462844701

namespace A181989

/-- `A052528(3*n+1)/A000079(n)` -/
def P17035659310462844701.Spec : Prop :=
  ∀ n, P17035659310462844701.a n = (A181989 n : ℚ)

end A181989

/-! ## A181989.P5263442166907854044

`A286513(A167499(n+2))`
-/

namespace A181989.P5263442166907854044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286513 (A167499 (n + 2)).toNat

end

end A181989.P5263442166907854044

namespace A181989

/-- `A286513(A167499(n+2))` -/
def P5263442166907854044.Spec : Prop :=
  ∀ n, P5263442166907854044.a n = A181989 n

end A181989

/-!
# A181991: n-alternating permutations of length 4n.

The programs for A181991, there is no canonical definition to state claims against.
-/

/-! ## A181991.P12451098973341949667

`A181985(∑[n+4]+11)`
-/

namespace A181991.P12451098973341949667
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181985 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A181991.P12451098973341949667

/-!
# A181992: n-alternating permutations of length n^2.

The programs for A181992, there is no canonical definition to state claims against.
-/

/-! ## A181992.P1646773544631051852

`A181985(2*n²+1)`
-/

namespace A181992.P1646773544631051852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181985 (2 * n ^ 2 + 1)

end

end A181992.P1646773544631051852

/-!
# A181993: Denominator of (4^n*(4^n-1)/2)*B_{2n}/(2n)!, B_{n} Bernoulli number.

The programs for A181993, there is no canonical definition to state claims against.
-/

/-! ## A181993.P17074957426579228882

`A046991(n)/gcd(n, A046991(n))`
-/

namespace A181993.P17074957426579228882
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046991 n : ℚ) / (Int.gcd (n : ℤ) (A046991 n) : ℚ)

end

end A181993.P17074957426579228882

/-! ## A181993.P14194845855912460434

`gcd(A002432(n), A050971(A004277(n)))`
-/

namespace A181993.P14194845855912460434
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002432 n) (A050971 (A004277 n).toNat)

end

end A181993.P14194845855912460434

/-! ## A181993.P11845822878124595628

`A046991(n)/A000523(A000051(n))`
-/

namespace A181993.P11845822878124595628
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046991 n : ℚ) / (A000523 (A000051 n).toNat : ℚ)

end

end A181993.P11845822878124595628

/-! ## A181993.P15846563500284878738

`A046991(n)/A054725(A000079(n))`
-/

namespace A181993.P15846563500284878738
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046991 n : ℚ) / (A054725 (A000079 n).toNat : ℚ)

end

end A181993.P15846563500284878738

/-! ## A181993.P8761668203711082872

`A046991(n)/A002487(A095121(n))`
-/

namespace A181993.P8761668203711082872
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046991 n : ℚ) / (A002487 (A095121 n).toNat : ℚ)

end

end A181993.P8761668203711082872

/-!
# A181994: Initial members of prime triples p < q < r such that r-q = n*(q-p).

The programs for A181994, there is no canonical definition to state claims against.
-/

/-! ## A181994.P3177625716046975863

`A151799(A179210(n+1))`
-/

namespace A181994.P3177625716046975863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (A179210 (n + 1)).toNat

end

end A181994.P3177625716046975863

/-! ## A181994.P4266427434411240742

`A008578(A078563(n+1))`
-/

namespace A181994.P4266427434411240742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A078563 (n + 1)).toNat

end

end A181994.P4266427434411240742

/-! ## A181994.P15897802390836006941

`A158611(A078563(n+1)+1)`
-/

namespace A181994.P15897802390836006941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A078563 (n + 1) + 1).toNat

end

end A181994.P15897802390836006941

/-! ## A181994.P14514461014173473038

`A000040(A078563(n+1)-1)`
-/

namespace A181994.P14514461014173473038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A078563 (n + 1) - 1).toNat

end

end A181994.P14514461014173473038

/-!
# A181995: a(n) = if n mod 2 = 1 then n*(n - 1) else (n - 1)^2 + (n - 2)/2.

The programs for A181995, the canonical program `A181995.P3746387336811046779` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A181995 has offset 0).

The definition of A181995 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A181995.P18158176904685997539

`ogf((x^2+5x^3+2x^4)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A181995.P18158176904685997539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 5, 2] [1, -1, -2, 2, 1, -1] n

end

end A181995.P18158176904685997539

namespace A181995

/-- `ogf((x^2+5x^3+2x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P18158176904685997539.Spec : Prop :=
  ∀ n, P18158176904685997539.a n = A181995 n

/-- Found by the tactic `generating_function`. -/
theorem P18158176904685997539.correct : P18158176904685997539.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A181995, Nat.add_sub_cancel, A181995.P18158176904685997539.a, A181995.P3746387336811046779.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A181995

/-! ## A181995.P8737106146348520761

`n*(4*n-5-(-1)^n)/4`
-/

namespace A181995.P8737106146348520761
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((4 * n : ℤ) - 5 - (-1) ^ n) : ℚ) / 4

end

end A181995.P8737106146348520761

namespace A181995

/-- `n*(4*n-5-(-1)^n)/4` -/
def P8737106146348520761.Spec : Prop :=
  ∀ n, P8737106146348520761.a n = (A181995 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P8737106146348520761.correct : P8737106146348520761.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A181995, Nat.add_sub_cancel, A181995.P8737106146348520761.a, A181995.P3746387336811046779.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A181995, Nat.add_sub_cancel, A181995.P8737106146348520761.a, A181995.P3746387336811046779.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A181995

/-! ## A181995.P3746387336811046779

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=6, a(4)=10`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A181995

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P3746387336811046779.Spec : Prop :=
  ∀ n, P3746387336811046779.a n = A181995 n

theorem P3746387336811046779.correct : P3746387336811046779.Spec := by
  intro n
  simp only [A181995]

end A181995

/-! ## A181995.P2400347599218089941

`∑{#}[floor(3*(n-1)/2)-floor((n-1)/2), #+floor((n-1)/2)]`
-/

namespace A181995.P2400347599218089941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 * ((n : ℤ) - 1) : ℚ) / 2⌋ - ⌊((n : ℤ) - 1 : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((k : ℤ) + ⌊((n : ℤ) - 1 : ℚ) / 2⌋)

end

end A181995.P2400347599218089941

namespace A181995

/-- `∑{#}[floor(3*(n-1)/2)-floor((n-1)/2), #+floor((n-1)/2)]` -/
def P2400347599218089941.Spec : Prop :=
  ∀ n, P2400347599218089941.a n = A181995 n

end A181995

/-! ## A181995.P5528566295095716764

`gcd(n, ∑[n])+(n-2)*n`
-/

namespace A181995.P5528566295095716764
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) + ((n : ℤ) - 2) * (n : ℤ)

end

end A181995.P5528566295095716764

namespace A181995

/-- `gcd(n, ∑[n])+(n-2)*n` -/
def P5528566295095716764.Spec : Prop :=
  ∀ n, P5528566295095716764.a n = A181995 n

end A181995

/-! ## A181995.P6086672909286569815

`n*((n%2-3)/2+n)`
-/

namespace A181995.P6086672909286569815
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * ((((n % 2 : ℕ) : ℤ) - 3 : ℚ) / 2 + (n : ℚ))

end

end A181995.P6086672909286569815

namespace A181995

/-- `n*((n%2-3)/2+n)` -/
def P6086672909286569815.Spec : Prop :=
  ∀ n, P6086672909286569815.a n = (A181995 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P6086672909286569815.correct : P6086672909286569815.Spec := by
  sequence_tactic Tactics.keepers_merged [A181995] [A181995.P6086672909286569815.a, A181995.P3746387336811046779.a] []

end A181995

/-! ## A181995.P11094574481642888681

`lcm(2, n)/2+n*(n-2)`
-/

namespace A181995.P11094574481642888681
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 n : ℚ) / 2 + ((n : ℤ) * ((n : ℤ) - 2) : ℚ)

end

end A181995.P11094574481642888681

namespace A181995

/-- `lcm(2, n)/2+n*(n-2)` -/
def P11094574481642888681.Spec : Prop :=
  ∀ n, P11094574481642888681.a n = (A181995 n : ℚ)

end A181995

/-! ## A181995.P14373628571985274562

`n*((and(1, n)-3)/2+n)`
-/

namespace A181995.P14373628571985274562
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * (((Nat.land 1 n : ℤ) - 3 : ℚ) / 2 + (n : ℚ))

end

end A181995.P14373628571985274562

namespace A181995

/-- `n*((and(1, n)-3)/2+n)` -/
def P14373628571985274562.Spec : Prop :=
  ∀ n, P14373628571985274562.a n = (A181995 n : ℚ)

end A181995

/-! ## A181995.P17832759753302435655

`(or(1, n-3)+n)*n/2`
-/

namespace A181995.P17832759753302435655
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lor 1 ((n : ℤ) - 3) + (n : ℤ) : ℚ) * ((n : ℚ) / 2)

end

end A181995.P17832759753302435655

namespace A181995

/-- `(or(1, n-3)+n)*n/2` -/
def P17832759753302435655.Spec : Prop :=
  ∀ n, P17832759753302435655.a n = (A181995 n : ℚ)

end A181995

/-! ## A181995.P11514552341159641663

`n/2*record[and(n-1, n-3)]`
-/

namespace A181995.P11514552341159641663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((n : ℤ) - 1) ((n : ℤ) - 3)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ)

end

end A181995.P11514552341159641663

namespace A181995

/-- `n/2*record[and(n-1, n-3)]` -/
def P11514552341159641663.Spec : Prop :=
  ∀ n, P11514552341159641663.a n = (A181995 n : ℚ)

end A181995

/-! ## A181995.P15738490033063526307

`n*(gcd(2, n+1)/2+n-2)`
-/

namespace A181995.P15738490033063526307
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * ((Nat.gcd 2 (n + 1) : ℚ) / 2 + ((n : ℤ) - 2 : ℚ))

end

end A181995.P15738490033063526307

namespace A181995

/-- `n*(gcd(2, n+1)/2+n-2)` -/
def P15738490033063526307.Spec : Prop :=
  ∀ n, P15738490033063526307.a n = (A181995 n : ℚ)

end A181995

/-! ## A181995.P51478858231802621

`A191967(n)-∑[n]`
-/

namespace A181995.P51478858231802621
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191967 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A181995.P51478858231802621

namespace A181995

/-- `A191967(n)-∑[n]` -/
def P51478858231802621.Spec : Prop :=
  ∀ n, P51478858231802621.a n = A181995 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P51478858231802621.correct : P51478858231802621.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A181995] [A181995.P51478858231802621.f1, A181995.P51478858231802621.a, A181995.P3746387336811046779.a] [A191967, A191967.P17717380817675792771.a, A000326, A000326.P15785277619453972366.a, A142150, A142150.P17187063318547882225.a]

end A181995

/-! ## A181995.P919299669456310510

`n*(n-A020639(3*(n+1))/2)`
-/

namespace A181995.P919299669456310510
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * ((n : ℚ) - (A020639 (3 * (n + 1)) : ℚ) / 2)

end

end A181995.P919299669456310510

namespace A181995

/-- `n*(n-A020639(3*(n+1))/2)` -/
def P919299669456310510.Spec : Prop :=
  ∀ n, P919299669456310510.a n = (A181995 n : ℚ)

end A181995

/-! ## A181995.P18017043301215924741

`A067998(n)+A026741(n)`
-/

namespace A181995.P18017043301215924741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067998 n + A026741 n

end

end A181995.P18017043301215924741

namespace A181995

/-- `A067998(n)+A026741(n)` -/
def P18017043301215924741.Spec : Prop :=
  ∀ n, P18017043301215924741.a n = A181995 n

end A181995

/-! ## A181995.P16367960152383239158

`A137932(n)+A029578(n)`
-/

namespace A181995.P16367960152383239158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137932 n + A029578 n

end

end A181995.P16367960152383239158

namespace A181995

/-- `A137932(n)+A029578(n)` -/
def P16367960152383239158.Spec : Prop :=
  ∀ n, P16367960152383239158.a n = A181995 n

end A181995

/-! ## A181995.P12571022171196556069

`A161680(n)+A050187(n)`
-/

namespace A181995.P12571022171196556069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 n + A050187 n

end

end A181995.P12571022171196556069

namespace A181995

/-- `A161680(n)+A050187(n)` -/
def P12571022171196556069.Spec : Prop :=
  ∀ n, P12571022171196556069.a n = A181995 n

end A181995

/-! ## A181995.P2639553939680492170

`A002061(n)-A158416(n)`
-/

namespace A181995.P2639553939680492170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002061 n - A158416 n

end

end A181995.P2639553939680492170

namespace A181995

/-- `A002061(n)-A158416(n)` -/
def P2639553939680492170.Spec : Prop :=
  ∀ n, P2639553939680492170.a n = A181995 n

end A181995

/-! ## A181995.P8464333068340267422

`A104585(n)-A092530(n)`
-/

namespace A181995.P8464333068340267422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104585 n - A092530 n

end

end A181995.P8464333068340267422

namespace A181995

/-- `A104585(n)-A092530(n)` -/
def P8464333068340267422.Spec : Prop :=
  ∀ n, P8464333068340267422.a n = A181995 n

end A181995

/-! ## A181995.P4483456402011132806

`A000566(n)-A249127(n)`
-/

namespace A181995.P4483456402011132806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000566 n - A249127 n

end

end A181995.P4483456402011132806

namespace A181995

/-- `A000566(n)-A249127(n)` -/
def P4483456402011132806.Spec : Prop :=
  ∀ n, P4483456402011132806.a n = A181995 n

end A181995

/-! ## A181995.P4201634993836262196

`A370980(n)-A080956(n)`
-/

namespace A181995.P4201634993836262196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370980 n - A080956 n

end

end A181995.P4201634993836262196

namespace A181995

/-- `A370980(n)-A080956(n)` -/
def P4201634993836262196.Spec : Prop :=
  ∀ n, P4201634993836262196.a n = A181995 n

end A181995

/-!
# A181996: Triangle of Ward numbers T(n,k) (n>=0, k=0 if n=0, otherwise 0 <= k <= n-1) read by rows.

The programs for A181996, there is no canonical definition to state claims against.
-/

/-! ## A181996.P3696388781623043293

`A134991(∑[char[∑[n]]]²+1-n)`
-/

namespace A181996.P3696388781623043293
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134991 ((((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) + (1 - (n : ℤ))).toNat

end

end A181996.P3696388781623043293

/-! ## A181996.P8388024718158073775

`A269939(A185782(n+1)+n+3)`
-/

namespace A181996.P8388024718158073775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269939 (A185782 (n + 1) + (n + 3 : ℤ)).toNat

end

end A181996.P8388024718158073775

/-! ## A181996.P13941224813958711286

`abs(A134685(record[A252648(n)]))`
-/

namespace A181996.P13941224813958711286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252648 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A134685 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat|

end

end A181996.P13941224813958711286

/-! ## A181996.P12339983471132259702

`abs(A134685(A061219(n+1)))`
-/

namespace A181996.P12339983471132259702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A134685 (A061219 (n + 1)).toNat|

end

end A181996.P12339983471132259702

/-! ## A181996.P1872981127052125923

`lcm(A057856(3*n+2), A134685(n+1))`
-/

namespace A181996.P1872981127052125923
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A057856 (3 * n + 2)) (A134685 (n + 1))

end

end A181996.P1872981127052125923

/-!
# A181997: G.f. satisfies: x = Sum_{n>=1} 1/A(x)^(3*n) * Product_{k=1..n} (1 - 1/A(x)^k).

The programs for A181997, there is no canonical definition to state claims against.
-/

/-! ## A181997.P13155546453923967929

`A186445(n)+A057366(A361305(n+1))`
-/

namespace A181997.P13155546453923967929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186445 n + A057366 (A361305 (n + 1)).toNat

end

end A181997.P13155546453923967929

/-! ## A181997.P10307531001172438837

`ceil(sqrt(A324171(comp[2*n+3])))`
-/

namespace A181997.P10307531001172438837
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A324171 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) : ℝ)⌉

end

end A181997.P10307531001172438837

/-!
# A181998: G.f. satisfies: x = Sum_{n>=1} 1/A(x)^(4*n) * Product_{k=1..n} (1 - 1/A(x)^k).

The programs for A181998, there is no canonical definition to state claims against.
-/

/-! ## A181998.P2544463683518806457

`A008615(A365752(n)+ceil(2^(n-1)))`
-/

namespace A181998.P2544463683518806457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (A365752 n + ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉).toNat

end

end A181998.P2544463683518806457

/-! ## A181998.P11833511756834023629

`A349603(n)-A037880(A016269(n))`
-/

namespace A181998.P11833511756834023629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349603 n - A037880 (A016269 n).toNat

end

end A181998.P11833511756834023629

/-!
# A181999: G.f. A(x) satisfies A(x) = A(x^2) + x*A(x)^2.

The programs for A181999, there is no canonical definition to state claims against.
-/

/-! ## A181999.P4928739492486050582

`or(1, A214701(A279557(n))+A032741(n))`
-/

namespace A181999.P4928739492486050582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A214701 (A279557 n).toNat + A032741 n)

end

end A181999.P4928739492486050582

/-! ## A181999.P7326028303539546246

`or(1, round(A108954(and(n, n-1)+4^n)/2))`
-/

namespace A181999.P7326028303539546246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (SequenceMachineLib.roundAway ((A108954 (Int.land (n : ℤ) ((n : ℤ) - 1) + (4 ^ n : ℤ)).toNat : ℚ) / 2))

end

end A181999.P7326028303539546246

/-! ## A181999.P8463355101894523588

`A082226(A148205(n))`
-/

namespace A181999.P8463355101894523588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082226 (A148205 n).toNat

end

end A181999.P8463355101894523588

