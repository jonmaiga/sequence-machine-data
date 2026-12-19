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
import Seq.B000.C031
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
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
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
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
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B007.C001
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
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A137305: Write n in base 3, change twos in ones and ones in twos, reverse.

The programs for A137305, there is no canonical definition to state claims against.
-/

/-! ## A137305.P1819067796112852020

`A004488(A030102(n))`
-/

namespace A137305.P1819067796112852020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004488 (A030102 n).toNat

end

end A137305.P1819067796112852020

/-! ## A137305.P6321195933057032449

`A327252(n)+A030102(n)`
-/

namespace A137305.P6321195933057032449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327252 n + A030102 n

end

end A137305.P6321195933057032449

/-! ## A137305.P15691197450984773340

`A327252(n)+n-A055947(n)`
-/

namespace A137305.P15691197450984773340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327252 n + ((n : ℤ) - A055947 n)

end

end A137305.P15691197450984773340

/-! ## A137305.P4946537671822252850

`A117966(n)+n-A055947(A117966(n)+n)`
-/

namespace A137305.P4946537671822252850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117966 n + (n : ℤ) - A055947 (A117966 n + (n : ℤ)).toNat

end

end A137305.P4946537671822252850

/-! ## A137305.P16560543562289396393

`A327252(n)+A055947(n)*A253206(A006530(n+1))+n`
-/

namespace A137305.P16560543562289396393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327252 n + (A055947 n * A253206 (A006530 (n + 1)).toNat + (n : ℤ))

end

end A137305.P16560543562289396393

/-! ## A137305.P1714549576843234496

`A030102(A004488(n))`
-/

namespace A137305.P1714549576843234496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030102 (A004488 n).toNat

end

end A137305.P1714549576843234496

/-! ## A137305.P1003275996996772799

`A256293(A284797(3*n))`
-/

namespace A137305.P1003275996996772799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256293 (A284797 (3 * n)).toNat

end

end A137305.P1003275996996772799

/-!
# A137306: Related to A018226 and A018227: due to the stable element 118 (last term in A018227) this is submitted as a suggested new observed list with 459 as a probable next new atomic weight stable island.

The programs for A137306, there is no canonical definition to state claims against.
-/

/-! ## A137306.P2784041745330310296

`xor(A000045(A000389(n)), A018226(n+1))`
-/

namespace A137306.P2784041745330310296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000045 (A000389 n).toNat) (A018226 (n + 1))

end

end A137306.P2784041745330310296

/-! ## A137306.P3277620741823692385

`xor(A018226(n+1), A241708(A028310(n)))`
-/

namespace A137306.P3277620741823692385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A018226 (n + 1)) (A241708 (A028310 n).toNat)

end

end A137306.P3277620741823692385

/-! ## A137306.P18360030335501024900

`A309214(A000579(n+1))+A018226(n+1)`
-/

namespace A137306.P18360030335501024900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309214 (A000579 (n + 1)).toNat + A018226 (n + 1)

end

end A137306.P18360030335501024900

/-!
# A137307: Triangle reads by rows: T(n,k) = A053120(2*n-1, k) + A053120(2*n, k) for 0 <= k < 2*n.

The programs for A137307, the canonical program `A137307.P4232776118925388132` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137307 has offset 0).

The definition of A137307 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5030 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A137307.P4232776118925388132

`A136523(A161983(n))`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A137307

/-- `A136523(A161983(n))` -/
def P4232776118925388132.Spec : Prop :=
  ∀ n, P4232776118925388132.a n = A137307 n

theorem P4232776118925388132.correct : P4232776118925388132.Spec := by
  intro n
  simp only [A137307]

end A137307

/-!
# A137308: Number of dimer coverings on n X n square if n is even; number of dimer arrangements with exactly one monomer if n is odd.

The programs for A137308, there is no canonical definition to state claims against.
-/

/-! ## A137308.P15225152306537711842

`A242861(∑[A004526(n²)]+n)`
-/

namespace A137308.P15225152306537711842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242861 (∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)).toNat

end

end A137308.P15225152306537711842

/-! ## A137308.P8821578642280903505

`A242861(eq[1, A242861(n+1)])`
-/

namespace A137308.P8821578642280903505
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242861 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242861 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A137308.P8821578642280903505

/-!
# A137310: Numbers k such that a type-4 Gaussian normal basis over GF(2^k) exists.

The programs for A137310, there is no canonical definition to state claims against.
-/

/-! ## A137310.P9037293806518529848

`A163777(1+n)/2`
-/

namespace A137310.P9037293806518529848
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163777 (1 + n) : ℚ) / 2

end

end A137310.P9037293806518529848

/-! ## A137310.P17672771979223744933

`floor(A213050(n+1)/4)`
-/

namespace A137310.P17672771979223744933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A213050 (n + 1) : ℚ) / 4⌋

end

end A137310.P17672771979223744933

/-! ## A137310.P10740086124756772698

`record[A385230(1+n)]`
-/

namespace A137310.P10740086124756772698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385230 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A137310.P10740086124756772698

/-! ## A137310.P9360936347718240961

`A000265(A163777(n+1))`
-/

namespace A137310.P9360936347718240961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A163777 (n + 1)).toNat

end

end A137310.P9360936347718240961

/-! ## A137310.P18285925518781424154

`record[A240659(n+3)]`
-/

namespace A137310.P18285925518781424154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240659 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A137310.P18285925518781424154

/-! ## A137310.P9879440202054937984

`eq[n, A003560(n)]`
-/

namespace A137310.P9879440202054937984
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003560 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A137310.P9879440202054937984

/-! ## A137310.P9559302109290838446

`eq[2*n, A003573(n)]`
-/

namespace A137310.P9559302109290838446
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003573 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A137310.P9559302109290838446

/-! ## A137310.P1812433875050252112

`eq[2*n, A019567(n)]`
-/

namespace A137310.P1812433875050252112
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019567 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A137310.P1812433875050252112

/-! ## A137310.P16497105740152105021

`eq[A003573(n), A005843(n)]`
-/

namespace A137310.P16497105740152105021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003573 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A137310.P16497105740152105021

/-! ## A137310.P3001092689310826021

`eq[1, A006694(2*n)]`
-/

namespace A137310.P3001092689310826021
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006694 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A137310.P3001092689310826021

/-! ## A137310.P4093814709687018905

`eq[2, A081844(2*n)]`
-/

namespace A137310.P4093814709687018905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081844 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A137310.P4093814709687018905

/-! ## A137310.P3872444712697131088

`eq[n, A302141(2*n)]`
-/

namespace A137310.P3872444712697131088
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302141 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A137310.P3872444712697131088

/-! ## A137310.P2124580330340467747

`eq[3, A327551(2*n+1)]`
-/

namespace A137310.P2124580330340467747
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327551 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A137310.P2124580330340467747

/-! ## A137310.P16273113561950630714

`eq[2*n, A003558(2*n)]`
-/

namespace A137310.P16273113561950630714
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003558 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A137310.P16273113561950630714

/-! ## A137310.P16295364583582460789

`eq[2*n, A053447(2*n)]`
-/

namespace A137310.P16295364583582460789
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053447 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A137310.P16295364583582460789

/-! ## A137310.P7308328749728344663

`eq[2*n, A293219(2*n)]`
-/

namespace A137310.P7308328749728344663
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293219 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A137310.P7308328749728344663

/-! ## A137310.P3484531746410518799

`eq[2*n, A051732(2*n+1)]`
-/

namespace A137310.P3484531746410518799
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051732 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A137310.P3484531746410518799

/-! ## A137310.P18056928331310411337

`eq[2*n, A145787(2*n+1)]`
-/

namespace A137310.P18056928331310411337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145787 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A137310.P18056928331310411337

/-! ## A137310.P1822348364524778755

`eq[2*n, A216440(2*n+1)]`
-/

namespace A137310.P1822348364524778755
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216440 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A137310.P1822348364524778755

/-! ## A137310.P359196360292926759

`eq[2*n, A216829(2*n+1)]`
-/

namespace A137310.P359196360292926759
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216829 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A137310.P359196360292926759

/-!
# A137311: Numbers k such that a type-5 Gaussian normal basis over GF(2^k) exists.

The programs for A137311, there is no canonical definition to state claims against.
-/

/-! ## A137311.P8548362217864230337

`A002266(A307628(n+1)^A196222(n))`
-/

namespace A137311.P8548362217864230337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 (SequenceMachineLib.roundAway ((A307628 (n + 1) : ℚ) ^ (A196222 n : ℤ))).toNat

end

end A137311.P8548362217864230337

/-!
# A137312: Coefficients of generalized factorial polynomials p(x, n) = (x/a - (n-1))*p(x, n-1) with p(x, 0) = 1, p(x, 1) = x/a and a = 1/2. Triangle read by rows, for n >= 0 and 0 <= k <= n.

The programs for A137312, there is no canonical definition to state claims against.
-/

/-! ## A137312.P11972576263014035662

`(1-row(n))*T(n-1,k)+2*T(n-1,k-1)` with `a(0)=1`
-/

namespace A137312.P11972576263014035662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (1 - (SequenceMachineLib.triRow n : ℤ)) * SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n

end

end A137312.P11972576263014035662

/-! ## A137312.P17672872880631955783

`2*T(n-1,k-1)-(row(n)-1)*T(n-1,k)` with `a(0)=1`
-/

namespace A137312.P17672872880631955783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * SequenceMachineLib.triUpLeft a n - ((SequenceMachineLib.triRow n : ℤ) - 1) * SequenceMachineLib.triUp a n

end

end A137312.P17672872880631955783

/-! ## A137312.P8055746540010987648

`(2-∑[char[∑[n]]])*T(n-1,k)+2*T(n-1,k-1)` with `a(0)=1`
-/

namespace A137312.P8055746540010987648
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (2 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)) * SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n

end

end A137312.P8055746540010987648

/-! ## A137312.P13864520158825122537

`2^col(n)*A048994(n)`
-/

namespace A137312.P13864520158825122537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ SequenceMachineLib.triCol n : ℤ) * A048994 n

end

end A137312.P13864520158825122537

/-! ## A137312.P6717721872854176780

`A137320(n)/(and(2, comp[∑[n]]+n)-1)`
-/

namespace A137312.P6717721872854176780
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A137320 n : ℚ) / ((Nat.land 2 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n) : ℤ) - 1 : ℚ)

end

end A137312.P6717721872854176780

/-! ## A137312.P14069131433103763154

`2^(n-C(∑[char[∑[n]]], 2))*A054654(∑[2*n]%comp[∑[n]])`
-/

namespace A137312.P14069131433103763154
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
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ) : ℤ) * (A054654 ((∑ j ∈ Finset.range (n + 1), f4 j) % SequenceMachineLib.nth (fun x => ∀ j, f5 j ≠ x) n) : ℚ)

end

end A137312.P14069131433103763154

/-! ## A137312.P13932405016412262245

`A048994(n)*A059268(n)`
-/

namespace A137312.P13932405016412262245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048994 n * A059268 n

end

end A137312.P13932405016412262245

/-! ## A137312.P13555769701713711586

`A097807(n)*A137320(n)`
-/

namespace A137312.P13555769701713711586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097807 n * A137320 n

end

end A137312.P13555769701713711586

/-! ## A137312.P8073666147606441701

`2^A002262(n)*A048994(n)`
-/

namespace A137312.P8073666147606441701
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A002262 n : ℤ) * (A048994 n : ℚ)

end

end A137312.P8073666147606441701

/-! ## A137312.P15821498064564874562

`2^A025668(n+1)*A048994(n)`
-/

namespace A137312.P15821498064564874562
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A025668 (n + 1) : ℤ) * (A048994 n : ℚ)

end

end A137312.P15821498064564874562

/-!
# A137313: Numbers k such that a type-6 Gaussian normal basis over GF(2^k) exists.

The programs for A137313, there is no canonical definition to state claims against.
-/

/-! ## A137313.P10124925906975664174

`eq[2*n, lcm(2, A053451(3*n))]`
-/

namespace A137313.P10124925906975664174
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A053451 (3 * n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A137313.P10124925906975664174

/-! ## A137313.P14729456716541032921

`eq[n+1, A003570(3*(n+1))]+1`
-/

namespace A137313.P14729456716541032921
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003570 (3 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A137313.P14729456716541032921

/-! ## A137313.P13075894297182584366

`eq[n, A003570(A008486(n))]`
-/

namespace A137313.P13075894297182584366
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003570 (A008486 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A137313.P13075894297182584366

/-! ## A137313.P7868851279914045557

`eq[n, A051176(A003558(3*n))]`
-/

namespace A137313.P7868851279914045557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051176 (A003558 (3 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A137313.P7868851279914045557

/-! ## A137313.P3739674933184943372

`eq[n, A051176(A053447(3*n))]`
-/

namespace A137313.P3739674933184943372
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051176 (A053447 (3 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A137313.P3739674933184943372

/-! ## A137313.P7742729035705240104

`eq[lcm(2, A053451(3*n)), A005843(n)]`
-/

namespace A137313.P7742729035705240104
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A053451 (3 * n))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A137313.P7742729035705240104

/-! ## A137313.P9882273941471181567

`eq[2*n, A053451(9*n+1)]`
-/

namespace A137313.P9882273941471181567
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053451 (9 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A137313.P9882273941471181567

/-! ## A137313.P7277999304810867171

`eq[A053451(9*n+1), A005843(n)]`
-/

namespace A137313.P7277999304810867171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053451 (9 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A137313.P7277999304810867171

/-! ## A137313.P2313386009594538551

`record[gcd(A003570(n), A301686(n))]`
-/

namespace A137313.P2313386009594538551
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003570 n) (A301686 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A137313.P2313386009594538551

/-!
# A137314: Numbers k such that a type-7 Gaussian normal basis over GF(2^k) exists.

The programs for A137314, there is no canonical definition to state claims against.
-/

/-! ## A137314.P859330359551174008

`A233583(A323576(n+1))/7`
-/

namespace A137314.P859330359551174008
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A233583 (A323576 (n + 1)).toNat : ℚ) / 7

end

end A137314.P859330359551174008

/-! ## A137314.P17494233715023929904

`eq[A144703(A300382(n+1)), A351307(n+1)]`
-/

namespace A137314.P17494233715023929904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144703 (A300382 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351307 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A137314.P17494233715023929904

/-!
# A137315: a(n) is the least number m such that any finite group of order at least m has at least n automorphisms.

The programs for A137315, there is no canonical definition to state claims against.
-/

/-! ## A137315.P5726027086463277532

`A139795(n+1)%225`
-/

namespace A137315.P5726027086463277532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A139795 (n + 1)) 225

end

end A137315.P5726027086463277532

/-! ## A137315.P9672853930502930103

`A139795(A233279(n)+1)`
-/

namespace A137315.P9672853930502930103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139795 (A233279 n + 1).toNat

end

end A137315.P9672853930502930103

/-! ## A137315.P3060060361864627125

`A296891(A139795(n+1))`
-/

namespace A137315.P3060060361864627125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296891 (A139795 (n + 1)).toNat

end

end A137315.P3060060361864627125

/-!
# A137317: Array T(n,m) = 1 + (n+m-2) mod 26, 1 <= n,m <= 26, read by rows or columns.

The programs for A137317, there is no canonical definition to state claims against.
-/

/-! ## A137317.P1825521077908251942

`∑[1-char[26]*A144341(n+1)]`
-/

namespace A137317.P1825521077908251942
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  26

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) * A144341 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137317.P1825521077908251942

/-! ## A137317.P6928984405876157739

`(a(n-1)+1)%A165826(A016754(n))` with `a(0)=1`
-/

namespace A137317.P6928984405876157739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.tmod (a (n - 1) + 1) (A165826 (A016754 n).toNat)

end

end A137317.P6928984405876157739

/-! ## A137317.P18312985748599093591

`∑[A177121(A080697(n+1))]`
-/

namespace A137317.P18312985748599093591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177121 (A080697 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137317.P18312985748599093591

/-! ## A137317.P10347521544145745230

`(n+1)%A205380(A349983(2*(n+1))+1)`
-/

namespace A137317.P10347521544145745230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A205380 (A349983 (2 * (n + 1)) + 1).toNat)

end

end A137317.P10347521544145745230

/-! ## A137317.P11334539099906827580

`∑[A155454(A140356(∑{d}[n+1, #]))]`
-/

namespace A137317.P11334539099906827580
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155454 (A140356 (∑ d ∈ Nat.divisors (f2 n), d)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137317.P11334539099906827580

/-!
# A137319: Start with the set of natural numbers. Add 1 to every 2nd term, 2 to every 3rd term, 3 to every 4th term, etc.

The programs for A137319, the canonical program `A137319.P10681023325901659618` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137319 has offset 1).

The definition of A137319 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A137319.P10681023325901659618

`n+1+A065608(n+1)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A137319

/-- `n+1+A065608(n+1)` -/
def P10681023325901659618.Spec : Prop :=
  ∀ n, P10681023325901659618.a n = A137319 (n + 1)

theorem P10681023325901659618.correct : P10681023325901659618.Spec := by
  intro n
  simp only [A137319, Nat.add_sub_cancel]

end A137319

/-! ## A137319.P11983045380519739350

`A000203(n+1)-A000005(n+1)+n+1`
-/

namespace A137319.P11983045380519739350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A000005 (n + 1) + (n + 1 : ℤ)

end

end A137319.P11983045380519739350

namespace A137319

/-- `A000203(n+1)-A000005(n+1)+n+1` -/
def P11983045380519739350.Spec : Prop :=
  ∀ n, P11983045380519739350.a n = A137319 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11983045380519739350.correct : P11983045380519739350.Spec := by
  intro n
  simp only [A137319, Nat.add_sub_cancel, A137319.P11983045380519739350.a, A137319.P10681023325901659618.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A065608, A065608.P12445239359989980431.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A137319

/-! ## A137319.P1884318492745806215

`∑{#}[n, (#+1)^(1-ceil((n+1)/(#+1))+floor((n+1)/(#+1)))]`
-/

namespace A137319.P1884318492745806215
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 1 : ℚ) ^ (1 - ⌈(n + 1 : ℚ) / (k + 1 : ℚ)⌉ + ⌊(n + 1 : ℚ) / (k + 1 : ℚ)⌋ : ℤ)

end

end A137319.P1884318492745806215

namespace A137319

/-- `∑{#}[n, (#+1)^(1-ceil((n+1)/(#+1))+floor((n+1)/(#+1)))]` -/
def P1884318492745806215.Spec : Prop :=
  ∀ n, P1884318492745806215.a n = (A137319 (n + 1) : ℚ)

end A137319

/-! ## A137319.P16144785236149531074

`1+∑{d}[n+1, #-1]+n`
-/

namespace A137319.P16144785236149531074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ∑ d ∈ Nat.divisors (f1 n), ((d : ℤ) - 1) + (n : ℤ)

end

end A137319.P16144785236149531074

namespace A137319

/-- `1+∑{d}[n+1, #-1]+n` -/
def P16144785236149531074.Spec : Prop :=
  ∀ n, P16144785236149531074.a n = A137319 (n + 1)

end A137319

/-! ## A137319.P17132348253817660041

`∑{d}[1+n, n%#]+1+n`
-/

namespace A137319.P17132348253817660041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), n % d + 1 + n

end

end A137319.P17132348253817660041

namespace A137319

/-- `∑{d}[1+n, n%#]+1+n` -/
def P17132348253817660041.Spec : Prop :=
  ∀ n, (P17132348253817660041.a n : ℤ) = A137319 (n + 1)

end A137319

/-! ## A137319.P1408436090309211434

`A158901(n+1)+n`
-/

namespace A137319.P1408436090309211434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158901 (n + 1) + (n : ℤ)

end

end A137319.P1408436090309211434

namespace A137319

/-- `A158901(n+1)+n` -/
def P1408436090309211434.Spec : Prop :=
  ∀ n, P1408436090309211434.a n = A137319 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1408436090309211434.correct : P1408436090309211434.Spec := by
  intro n
  simp only [A137319, Nat.add_sub_cancel, A137319.P1408436090309211434.a, A137319.P10681023325901659618.a, A065608, A065608.P12445239359989980431.a, A158901, A158901.P2411227311583190290.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A137319

/-! ## A137319.P12130879906623914679

`A152770(n+1)+Δ[n²]`
-/

namespace A137319.P12130879906623914679
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152770 (n + 1) + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A137319.P12130879906623914679

namespace A137319

/-- `A152770(n+1)+Δ[n²]` -/
def P12130879906623914679.Spec : Prop :=
  ∀ n, P12130879906623914679.a n = A137319 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12130879906623914679.correct : P12130879906623914679.Spec := by
  intro n
  simp only [A137319, Nat.add_sub_cancel, A137319.P12130879906623914679.f1, A137319.P12130879906623914679.a, A137319.P10681023325901659618.a, A065608, A065608.P12445239359989980431.a, A152770, A152770.P4996422170920482869.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A062249, A062249.P5473932307129171226.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A137319

/-! ## A137319.P1014129040483460118

`∑{d}[n+1, A000010(#)-1+#]`
-/

namespace A137319.P1014129040483460118
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A000010 d - 1 + (d : ℤ))

end

end A137319.P1014129040483460118

namespace A137319

/-- `∑{d}[n+1, A000010(#)-1+#]` -/
def P1014129040483460118.Spec : Prop :=
  ∀ n, P1014129040483460118.a n = A137319 (n + 1)

end A137319

/-! ## A137319.P6381670393592585317

`A330866(n+1)/(n+1)+n+1`
-/

namespace A137319.P6381670393592585317
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A330866 (n + 1) : ℚ) / (n + 1 : ℚ) + (n + 1 : ℚ)

end

end A137319.P6381670393592585317

namespace A137319

/-- `A330866(n+1)/(n+1)+n+1` -/
def P6381670393592585317.Spec : Prop :=
  ∀ n, P6381670393592585317.a n = (A137319 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P6381670393592585317.correct : P6381670393592585317.Spec := by
  intro n
  simp only [A137319, Nat.add_sub_cancel, A137319.P6381670393592585317.a, A137319.P10681023325901659618.a, A065608, A065608.P12445239359989980431.a, A330866, A330866.P8751946144507611148.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A137319

/-! ## A137319.P11773441929006798894

`A016789(n)-A152864(n+1)`
-/

namespace A137319.P11773441929006798894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 n - A152864 (n + 1)

end

end A137319.P11773441929006798894

namespace A137319

/-- `A016789(n)-A152864(n+1)` -/
def P11773441929006798894.Spec : Prop :=
  ∀ n, P11773441929006798894.a n = A137319 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11773441929006798894.correct : P11773441929006798894.Spec := by
  intro n
  simp only [A137319, Nat.add_sub_cancel, A137319.P11773441929006798894.a, A137319.P10681023325901659618.a, A016789, A016789.P8277564872725303677.a, A065608, A065608.P12445239359989980431.a, A152864, A152864.P17433297577997831622.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A033879, A033879.P5965131822542929609.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A137319

/-! ## A137319.P13847962271862501505

`A049820(n+1)+Δ[A160664(n)]`
-/

namespace A137319.P13847962271862501505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049820 (n + 1) + (f1 (n + 1) - f1 n)

end

end A137319.P13847962271862501505

namespace A137319

/-- `A049820(n+1)+Δ[A160664(n)]` -/
def P13847962271862501505.Spec : Prop :=
  ∀ n, P13847962271862501505.a n = A137319 (n + 1)

end A137319

/-! ## A137319.P7897046452572189173

`A155085(n+1)-Δ[A006218(n)]`
-/

namespace A137319.P7897046452572189173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155085 (n + 1) - (f1 (n + 1) - f1 n)

end

end A137319.P7897046452572189173

namespace A137319

/-- `A155085(n+1)-Δ[A006218(n)]` -/
def P7897046452572189173.Spec : Prop :=
  ∀ n, P7897046452572189173.a n = A137319 (n + 1)

end A137319

/-! ## A137319.P7213620907259464006

`A049820(n+1)+A000203(n+1)`
-/

namespace A137319.P7213620907259464006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049820 (n + 1) + A000203 (n + 1)

end

end A137319.P7213620907259464006

namespace A137319

/-- `A049820(n+1)+A000203(n+1)` -/
def P7213620907259464006.Spec : Prop :=
  ∀ n, P7213620907259464006.a n = A137319 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7213620907259464006.correct : P7213620907259464006.Spec := by
  intro n
  simp only [A137319, Nat.add_sub_cancel, A137319.P7213620907259464006.a, A137319.P10681023325901659618.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A049820, A049820.P9428372222244335888.a, A065608, A065608.P12445239359989980431.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A137319

/-! ## A137319.P619889223477106403

`A121048(n+1)+A046520(n+1)`
-/

namespace A137319.P619889223477106403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121048 (n + 1) + A046520 (n + 1)

end

end A137319.P619889223477106403

namespace A137319

/-- `A121048(n+1)+A046520(n+1)` -/
def P619889223477106403.Spec : Prop :=
  ∀ n, P619889223477106403.a n = A137319 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P619889223477106403.correct : P619889223477106403.Spec := by
  intro n
  simp only [A137319, Nat.add_sub_cancel, A137319.P619889223477106403.a, A137319.P10681023325901659618.a, A046520, A046520.P408125302691526791.a, A065608, A065608.P12445239359989980431.a, A121048, A121048.P10222907602682812102.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A137319

/-! ## A137319.P3528604628432819348

`A255385(n+1)+A051953(n+1)`
-/

namespace A137319.P3528604628432819348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255385 (n + 1) + A051953 (n + 1)

end

end A137319.P3528604628432819348

namespace A137319

/-- `A255385(n+1)+A051953(n+1)` -/
def P3528604628432819348.Spec : Prop :=
  ∀ n, P3528604628432819348.a n = A137319 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3528604628432819348.correct : P3528604628432819348.Spec := by
  intro n
  simp only [A137319, Nat.add_sub_cancel, A137319.P3528604628432819348.a, A137319.P10681023325901659618.a, A051953, A051953.P11179276897610979764.a, A065608, A065608.P12445239359989980431.a, A255385, A255385.P15739975789967617263.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A137319

/-! ## A137319.P16938586281555894686

`A155085(n+1)-A000005(n+1)`
-/

namespace A137319.P16938586281555894686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155085 (n + 1) - A000005 (n + 1)

end

end A137319.P16938586281555894686

namespace A137319

/-- `A155085(n+1)-A000005(n+1)` -/
def P16938586281555894686.Spec : Prop :=
  ∀ n, P16938586281555894686.a n = A137319 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16938586281555894686.correct : P16938586281555894686.Spec := by
  intro n
  simp only [A137319, Nat.add_sub_cancel, A137319.P16938586281555894686.a, A137319.P10681023325901659618.a, A000005, A000005.P16091521709108585461.a, A065608, A065608.P12445239359989980431.a, A155085, A155085.P2440965829929837208.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A137319

/-! ## A137319.P17443390368889344305

`A054519(n)-A098798(n+1)+n`
-/

namespace A137319.P17443390368889344305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054519 n - A098798 (n + 1) + (n : ℤ)

end

end A137319.P17443390368889344305

namespace A137319

/-- `A054519(n)-A098798(n+1)+n` -/
def P17443390368889344305.Spec : Prop :=
  ∀ n, P17443390368889344305.a n = A137319 (n + 1)

end A137319

/-! ## A137319.P2599813302832214305

`A000203(n+1)+A059292(n+1)-2`
-/

namespace A137319.P2599813302832214305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + (A059292 (n + 1) - 2)

end

end A137319.P2599813302832214305

namespace A137319

/-- `A000203(n+1)+A059292(n+1)-2` -/
def P2599813302832214305.Spec : Prop :=
  ∀ n, P2599813302832214305.a n = A137319 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2599813302832214305.correct : P2599813302832214305.Spec := by
  intro n
  simp only [A137319, Nat.add_sub_cancel, A137319.P2599813302832214305.a, A137319.P10681023325901659618.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A059292, A059292.P13391037705740320393.a, A065608, A065608.P12445239359989980431.a, A000005, A000005.P16091521709108585461.a, A049820, A049820.P9428372222244335888.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A137319

/-! ## A137319.P16935800457768325414

`A286002(n+1)+A091818(n+1)/2`
-/

namespace A137319.P16935800457768325414
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A286002 (n + 1) : ℚ) + (A091818 (n + 1) : ℚ) / 2

end

end A137319.P16935800457768325414

namespace A137319

/-- `A286002(n+1)+A091818(n+1)/2` -/
def P16935800457768325414.Spec : Prop :=
  ∀ n, P16935800457768325414.a n = (A137319 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16935800457768325414.correct : P16935800457768325414.Spec := by
  intro n
  simp only [A137319, Nat.add_sub_cancel, A137319.P16935800457768325414.a, A137319.P10681023325901659618.a, A065608, A065608.P12445239359989980431.a, A091818, A091818.P1536144604709334989.a, A286002, A286002.P1824755549209206382.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001065, A001065.P4097147489331274860.a, A049820, A049820.P9428372222244335888.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A137319

/-! ## A137319.P4999665183187131827

`A001065(n+1)+A062968(n+1)+n`
-/

namespace A137319.P4999665183187131827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (n + 1) + (A062968 (n + 1) + (n : ℤ))

end

end A137319.P4999665183187131827

namespace A137319

/-- `A001065(n+1)+A062968(n+1)+n` -/
def P4999665183187131827.Spec : Prop :=
  ∀ n, P4999665183187131827.a n = A137319 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4999665183187131827.correct : P4999665183187131827.Spec := by
  intro n
  simp only [A137319, Nat.add_sub_cancel, A137319.P4999665183187131827.a, A137319.P10681023325901659618.a, A001065, A001065.P4097147489331274860.a, A062968, A062968.P12745258028289340812.a, A065608, A065608.P12445239359989980431.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A049820, A049820.P9428372222244335888.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A137319

/-!
# A137320: Coefficients of raising factorial polynomials, T(n,k) = [x^k] p(x, n) where p(x, n) = (m*x + n - 1)*p(x, n - 1) with p[x, 0] = 1, p[x, -1] = 0, p[x, 1] = m*x and m = 2. Triangle read by rows, for n >= 0 and 0 <= k <= n.

The programs for A137320, there is no canonical definition to state claims against.
-/

/-! ## A137320.P1679089231624257425

`(row(n)-1)*T(n-1,k)+2*T(n-1,k-1)` with `a(0)=1`
-/

namespace A137320.P1679089231624257425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((SequenceMachineLib.triRow n : ℤ) - 1) * SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n

end

end A137320.P1679089231624257425

/-! ## A137320.P12275645511701827074

`2*T(n-1,k-1)-(1-row(n))*T(n-1,k)` with `a(0)=1`
-/

namespace A137320.P12275645511701827074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * SequenceMachineLib.triUpLeft a n - (1 - (SequenceMachineLib.triRow n : ℤ)) * SequenceMachineLib.triUp a n

end

end A137320.P12275645511701827074

/-! ## A137320.P13182028851573335052

`(∑[char[∑[n]]]-2)*T(n-1,k)+2*T(n-1,k-1)` with `a(0)=1`
-/

namespace A137320.P13182028851573335052
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 2) * SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n

end

end A137320.P13182028851573335052

/-! ## A137320.P13963781882596846006

`abs(A137312(n))`
-/

namespace A137320.P13963781882596846006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A137312 n|

end

end A137320.P13963781882596846006

/-! ## A137320.P10637829095483777464

`2^col(n)*A132393(n)`
-/

namespace A137320.P10637829095483777464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ SequenceMachineLib.triCol n : ℤ) * A132393 n

end

end A137320.P10637829095483777464

/-! ## A137320.P17899133158562872094

`A059268(n)*A132393(n)`
-/

namespace A137320.P17899133158562872094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A132393 n

end

end A137320.P17899133158562872094

/-! ## A137320.P2647750955465064180

`A097807(n)*A137312(n)`
-/

namespace A137320.P2647750955465064180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097807 n * A137312 n

end

end A137320.P2647750955465064180

/-! ## A137320.P3886785813953742759

`gcd(A000038(n), A137312(n))`
-/

namespace A137320.P3886785813953742759
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A137312 n)

end

end A137320.P3886785813953742759

/-! ## A137320.P7268303332512751374

`lcm(A000034(n), A137312(n))`
-/

namespace A137320.P7268303332512751374
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000034 n) (A137312 n)

end

end A137320.P7268303332512751374

/-! ## A137320.P14712944452447381221

`abs(A048994(n)*A059268(n))`
-/

namespace A137320.P14712944452447381221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A048994 n * A059268 n|

end

end A137320.P14712944452447381221

/-!
# A137321: a(n) = prime(n)^prime(n) - k!, where prime(n) is the n-th prime number, and k is the greatest number for which k! <= prime(n)^prime(n).

The programs for A137321, there is no canonical definition to state claims against.
-/

/-! ## A137321.P16524435631684350977

`A066908(A000040(n+1))`
-/

namespace A137321.P16524435631684350977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066908 (A000040 (n + 1)).toNat

end

end A137321.P16524435631684350977

/-!
# A137322: a(n) = k! - A051674(n), where k is the smallest number for which A051674(n) <= k! where A051674(n) = prime(n)^prime(n).

The programs for A137322, there is no canonical definition to state claims against.
-/

/-! ## A137322.P2656696316608430661

`A118167(∑[A190775(n+1)+A129761(n)])`
-/

namespace A137322.P2656696316608430661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190775 (n + 1) + A129761 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118167 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A137322.P2656696316608430661

/-!
# A137323: a(n) = sum(d divides n, 2^(n/d-1) - 1 ), omitting d=1 and d=n.

The programs for A137323, the canonical program `A137323.P7439224015646553123` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137323 has offset 1).

The definition of A137323 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 667 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A137323.P7439224015646553123

`∑{d}[n+1, A011782(#%(n+1))-1]`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A137323

/-- `∑{d}[n+1, A011782(#%(n+1))-1]` -/
def P7439224015646553123.Spec : Prop :=
  ∀ n, P7439224015646553123.a n = A137323 (n + 1)

theorem P7439224015646553123.correct : P7439224015646553123.Spec := by
  intro n
  simp only [A137323, Nat.add_sub_cancel]

end A137323

/-! ## A137323.P1214303771113178969

`A328337(1+n)-Δ[A325459(n)]`
-/

namespace A137323.P1214303771113178969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325459 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328337 (1 + n) - (f1 (n + 1) - f1 n)

end

end A137323.P1214303771113178969

namespace A137323

/-- `A328337(1+n)-Δ[A325459(n)]` -/
def P1214303771113178969.Spec : Prop :=
  ∀ n, P1214303771113178969.a n = A137323 (n + 1)

end A137323

/-! ## A137323.P630582885447354108

`A328337(1+n)-A070824(n+1)`
-/

namespace A137323.P630582885447354108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328337 (1 + n) - A070824 (n + 1)

end

end A137323.P630582885447354108

namespace A137323

/-- `A328337(1+n)-A070824(n+1)` -/
def P630582885447354108.Spec : Prop :=
  ∀ n, P630582885447354108.a n = A137323 (n + 1)

end A137323

/-! ## A137323.P6076357043976131506

`A247146(n+1)-∑{d}[n+1, A247146(A020639(#))]`
-/

namespace A137323.P6076357043976131506
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247146 (n + 1) - ∑ d ∈ Nat.divisors (f1 n), A247146 (A020639 d).toNat

end

end A137323.P6076357043976131506

namespace A137323

/-- `A247146(n+1)-∑{d}[n+1, A247146(A020639(#))]` -/
def P6076357043976131506.Spec : Prop :=
  ∀ n, P6076357043976131506.a n = A137323 (n + 1)

end A137323

/-! ## A137323.P16946837093248005546

`∑{d}[n+1, A000225(#-1)]-A000225(n)`
-/

namespace A137323.P16946837093248005546
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000225 (d - 1) - A000225 n

end

end A137323.P16946837093248005546

namespace A137323

/-- `∑{d}[n+1, A000225(#-1)]-A000225(n)` -/
def P16946837093248005546.Spec : Prop :=
  ∀ n, P16946837093248005546.a n = A137323 (n + 1)

end A137323

/-! ## A137323.P17340371681434816353

`A034729(n+1)-(A000225(n)+A000005(n+1))`
-/

namespace A137323.P17340371681434816353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034729 (n + 1) - (A000225 n + A000005 (n + 1))

end

end A137323.P17340371681434816353

namespace A137323

/-- `A034729(n+1)-(A000225(n)+A000005(n+1))` -/
def P17340371681434816353.Spec : Prop :=
  ∀ n, P17340371681434816353.a n = A137323 (n + 1)

end A137323

/-! ## A137323.P1702597772315866166

`A034729(n+1)%A000079(n)+1-A179942(n+1)`
-/

namespace A137323.P1702597772315866166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A034729 (n + 1)) (A000079 n) + (1 - A179942 (n + 1))

end

end A137323.P1702597772315866166

namespace A137323

/-- `A034729(n+1)%A000079(n)+1-A179942(n+1)` -/
def P1702597772315866166.Spec : Prop :=
  ∀ n, P1702597772315866166.a n = A137323 (n + 1)

end A137323

/-! ## A137323.P6387006930866474594

`∑{d}[n+1, A267604(n)%A267604(n+1-#)]`
-/

namespace A137323.P6387006930866474594
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Int.tmod (A267604 n) (A267604 (n + 1 - d))

end

end A137323.P6387006930866474594

namespace A137323

/-- `∑{d}[n+1, A267604(n)%A267604(n+1-#)]` -/
def P6387006930866474594.Spec : Prop :=
  ∀ n, P6387006930866474594.a n = A137323 (n + 1)

end A137323

/-! ## A137323.P6320467697993732591

`A247146(n+1)-A001222(A100577(n+1))`
-/

namespace A137323.P6320467697993732591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247146 (n + 1) - A001222 (A100577 (n + 1)).toNat

end

end A137323.P6320467697993732591

namespace A137323

/-- `A247146(n+1)-A001222(A100577(n+1))` -/
def P6320467697993732591.Spec : Prop :=
  ∀ n, P6320467697993732591.a n = A137323 (n + 1)

end A137323

/-!
# A137324: a(n) = Sum_{prime p < n} gcd(n,p).

The programs for A137324, the canonical program `A137324.P13493334267181104569` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137324 has offset 3).

The definition of A137324 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A137324.P13493334267181104569

`A048865(n+3)+A105221(n+3)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A137324

/-- `A048865(n+3)+A105221(n+3)` -/
def P13493334267181104569.Spec : Prop :=
  ∀ n, P13493334267181104569.a n = A137324 (n + 3)

theorem P13493334267181104569.correct : P13493334267181104569.Spec := by
  intro n
  simp only [A137324, Nat.add_sub_cancel]

end A137324

/-! ## A137324.P10892641263941708800

`A066911(n+2)+A048865(n+3)-A181835(n+3)`
-/

namespace A137324.P10892641263941708800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066911 (n + 2) + (A048865 (n + 3) - A181835 (n + 3))

end

end A137324.P10892641263941708800

namespace A137324

/-- `A066911(n+2)+A048865(n+3)-A181835(n+3)` -/
def P10892641263941708800.Spec : Prop :=
  ∀ n, P10892641263941708800.a n = A137324 (n + 3)

end A137324

/-!
# A137325: Number of terms in the Janet periodic table of the elements 32 columns: ordered 14 2's, 10 4's, 6 6's, 2 8's.

The programs for A137325, there is no canonical definition to state claims against.
-/

/-! ## A137325.P8284261019213041540

`2*ceil(sinh(or(1, n)/16))`
-/

namespace A137325.P8284261019213041540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌈Real.sinh ((Nat.lor 1 n : ℚ) / 16 : ℝ)⌉

end

end A137325.P8284261019213041540

/-! ## A137325.P18108102167571516771

`2*(round((floor(n/2)/9)²)+1)`
-/

namespace A137325.P18108102167571516771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.roundAway (((⌊(n : ℚ) / 2⌋ : ℚ) / 9) ^ 2) + 1)

end

end A137325.P18108102167571516771

/-! ## A137325.P4965271853749161539

`ceil(or(3, A279220(n))/2)`
-/

namespace A137325.P4965271853749161539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Int.lor 3 (A279220 n) : ℚ) / 2⌉

end

end A137325.P4965271853749161539

/-! ## A137325.P9144737168981474363

`A001222(4^ceil(sinh(or(1, n)/16)))`
-/

namespace A137325.P9144737168981474363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.roundAway ((4 : ℚ) ^ (⌈Real.sinh ((Nat.lor 1 n : ℚ) / 16 : ℝ)⌉ : ℤ))).toNat

end

end A137325.P9144737168981474363

/-! ## A137325.P17922158934226938240

`∑[∏{e}[A127324(n)+6, #]]+1-n`
-/

namespace A137325.P17922158934226938240
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127324 n + 6

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℤ) - (n : ℤ)

end

end A137325.P17922158934226938240

/-!
# A137326: a(n) = sqrt(A139033(n)).

The programs for A137326, there is no canonical definition to state claims against.
-/

/-! ## A137326.P17216727881014093503

`sqrt(A139033(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A137326.P17216727881014093503
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A139033 (n + 1) : ℝ)

end

end A137326.P17216727881014093503

/-! ## A137326.P7713405923460893710

`root(A139033(C(1+n, n)), 2)`
-/

namespace A137326.P7713405923460893710
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A139033 (Nat.choose (1 + n) n) : ℝ) ^ (1 / (2 : ℝ))

end

end A137326.P7713405923460893710

/-! ## A137326.P8078255581999271069

`root(A139033(1+n*2-n), 2)`
-/

namespace A137326.P8078255581999271069
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A139033 (1 + n * 2 - n) : ℝ) ^ (1 / (2 : ℝ))

end

end A137326.P8078255581999271069

/-!
# A137327: Fermat(n) modulo n.

The programs for A137327, there is no canonical definition to state claims against.
-/

/-! ## A137327.P1320915710375545126

`(A155836(n+1)+1)%(n+1)`
-/

namespace A137327.P1320915710375545126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A155836 (n + 1) + 1) (n + 1 : ℤ)

end

end A137327.P1320915710375545126

/-! ## A137327.P6955766977081868859

`A155836(1+n)+A057427(n)`
-/

namespace A137327.P6955766977081868859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155836 (1 + n) + A057427 n

end

end A137327.P6955766977081868859

/-! ## A137327.P14548813402347866107

`A155836(1+n)-A057428(n)`
-/

namespace A137327.P14548813402347866107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155836 (1 + n) - A057428 n

end

end A137327.P14548813402347866107

/-! ## A137327.P6799472438884267489

`xor(A155836(n+1)+1, A000007(n))`
-/

namespace A137327.P6799472438884267489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A155836 (n + 1) + 1) (A000007 n)

end

end A137327.P6799472438884267489

/-! ## A137327.P6704673517523426001

`A155836(n+1)+sqrt(-A057428(n))`
-/

namespace A137327.P6704673517523426001
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A155836 (n + 1) : ℝ) + Real.sqrt (-A057428 n : ℝ)

end

end A137327.P6704673517523426001

/-! ## A137327.P6683430968541820879

`A243127(C(2, n+2))+A155836(n+1)`
-/

namespace A137327.P6683430968541820879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243127 (Nat.choose 2 (n + 2) + 10) + A155836 (n + 1)

end

end A137327.P6683430968541820879

/-! ## A137327.P6755085622658333099

`ceil(A155836(n+1)+n/A101681(n+1))`
-/

namespace A137327.P6755085622658333099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A155836 (n + 1) : ℚ) + (n : ℚ) / (A101681 (n + 1) : ℚ)⌉

end

end A137327.P6755085622658333099

/-!
# A137328: a(n) = prime(n) - primorial(k), where k is the greatest number for which primorial(k) <= prime(n).

The programs for A137328, the canonical program `A137328.P11203523918348425048` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137328 has offset 1).

The definition of A137328 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1229 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A137328.P15668621730020530291

`A000040(n+1)-A260188(Δ[A007504(n)])`
-/

namespace A137328.P15668621730020530291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A260188 (f1 (n + 1) - f1 n).toNat

end

end A137328.P15668621730020530291

namespace A137328

/-- `A000040(n+1)-A260188(Δ[A007504(n)])` -/
def P15668621730020530291.Spec : Prop :=
  ∀ n, P15668621730020530291.a n = A137328 (n + 1)

end A137328

/-! ## A137328.P16956839892345827958

`Δ[A007504(n)]-A260188(A008578(n+2))`
-/

namespace A137328.P16956839892345827958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A260188 (A008578 (n + 2)).toNat

end

end A137328.P16956839892345827958

namespace A137328

/-- `Δ[A007504(n)]-A260188(A008578(n+2))` -/
def P16956839892345827958.Spec : Prop :=
  ∀ n, P16956839892345827958.a n = A137328 (n + 1)

end A137328

/-! ## A137328.P7671623926604054513

`A000040(n+1)-A260188(p?[A007989(n)])`
-/

namespace A137328.P7671623926604054513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007989 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A260188 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A137328.P7671623926604054513

namespace A137328

/-- `A000040(n+1)-A260188(p?[A007989(n)])` -/
def P7671623926604054513.Spec : Prop :=
  ∀ n, P7671623926604054513.a n = A137328 (n + 1)

end A137328

/-! ## A137328.P11203523918348425048

`record[A162753(n)]-A260188(A008578(n+2))`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A137328

/-- `record[A162753(n)]-A260188(A008578(n+2))` -/
def P11203523918348425048.Spec : Prop :=
  ∀ n, P11203523918348425048.a n = A137328 (n + 1)

theorem P11203523918348425048.correct : P11203523918348425048.Spec := by
  intro n
  simp only [A137328, Nat.add_sub_cancel]

end A137328

/-! ## A137328.P12441187614998522965

`p?[A259153(n)]-A260188(A008578(n+2))`
-/

namespace A137328.P12441187614998522965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259153 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - A260188 (A008578 (n + 2)).toNat

end

end A137328.P12441187614998522965

namespace A137328

/-- `p?[A259153(n)]-A260188(A008578(n+2))` -/
def P12441187614998522965.Spec : Prop :=
  ∀ n, P12441187614998522965.a n = A137328 (n + 1)

end A137328

/-! ## A137328.P639990467635195892

`A000040(n+1)-A260188(p?[A142150(n)])`
-/

namespace A137328.P639990467635195892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A260188 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A137328.P639990467635195892

namespace A137328

/-- `A000040(n+1)-A260188(p?[A142150(n)])` -/
def P639990467635195892.Spec : Prop :=
  ∀ n, P639990467635195892.a n = A137328 (n + 1)

end A137328

/-! ## A137328.P6163494809120626695

`A000040(n+1)-A260188(p?[A181762(n)])`
-/

namespace A137328.P6163494809120626695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181762 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A260188 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A137328.P6163494809120626695

namespace A137328

/-- `A000040(n+1)-A260188(p?[A181762(n)])` -/
def P6163494809120626695.Spec : Prop :=
  ∀ n, P6163494809120626695.a n = A137328 (n + 1)

end A137328

/-! ## A137328.P12535339144771177495

`p?[A006370(n)]-A260188(A008578(n+2))`
-/

namespace A137328.P12535339144771177495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - A260188 (A008578 (n + 2)).toNat

end

end A137328.P12535339144771177495

namespace A137328

/-- `p?[A006370(n)]-A260188(A008578(n+2))` -/
def P12535339144771177495.Spec : Prop :=
  ∀ n, P12535339144771177495.a n = A137328 (n + 1)

end A137328

/-!
# A137329: a(n)=-4a(n-4).

The programs for A137329, the canonical program `A137329.P8503263781291652940` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137329 has offset 0).

The definition of A137329 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `-4*a(n-4)` (program `A137329.P8503263781291652940`, by `A137329.P8503263781291652940.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A137329.P8503263781291652940

`-4*a(n-4)` with `a(0)=0, a(1)=2, a(2)=3, a(3)=1`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A137329

/-- `-4*a(n-4)` -/
def P8503263781291652940.Spec : Prop :=
  ∀ n, P8503263781291652940.a n = A137329 n

theorem P8503263781291652940.correct : P8503263781291652940.Spec := by
  intro n
  simp only [A137329]

end A137329

/-! ## A137329.P576385326379019463

`ogf((2x+3x^2+x^3)/(1+4x^4))`
-/

namespace A137329.P576385326379019463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 3, 1] [1, 0, 0, 0, 4] n

end

end A137329.P576385326379019463

namespace A137329

/-- `ogf((2x+3x^2+x^3)/(1+4x^4))` -/
def P576385326379019463.Spec : Prop :=
  ∀ n, P576385326379019463.a n = A137329 n

/-- Found by the tactic `generating_function`. -/
theorem P576385326379019463.correct : P576385326379019463.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137329, Nat.add_sub_cancel, A137329.P576385326379019463.a, A137329.P8503263781291652940.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A137329

/-! ## A137329.P6466671676115669086

`-(4*a(n-4))` with `a(0)=0, a(1)=2, a(2)=3, a(3)=1`
-/

namespace A137329.P6466671676115669086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 3, 1] fun n a =>
  -(4 * a (n - 4))

end

end A137329.P6466671676115669086

namespace A137329

/-- `-(4*a(n-4))` -/
def P6466671676115669086.Spec : Prop :=
  ∀ n, P6466671676115669086.a n = A137329 n

/-- Found by the tactic `unfold_ring`. -/
theorem P6466671676115669086.correct : P6466671676115669086.Spec := by
  intro n
  simp only [A137329, Nat.add_sub_cancel, A137329.P6466671676115669086.a, A137329.P8503263781291652940.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A137329

/-! ## A137329.P1671515014213901506

`a(n-4)-5*a(n-4)` with `a(0)=0, a(1)=2, a(2)=3, a(3)=1`
-/

namespace A137329.P1671515014213901506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 3, 1] fun n a =>
  a (n - 4) - 5 * a (n - 4)

end

end A137329.P1671515014213901506

namespace A137329

/-- `a(n-4)-5*a(n-4)` -/
def P1671515014213901506.Spec : Prop :=
  ∀ n, P1671515014213901506.a n = A137329 n

/-- Found by the tactic `unfold_ring`. -/
theorem P1671515014213901506.correct : P1671515014213901506.Spec := by
  intro n
  simp only [A137329, Nat.add_sub_cancel, A137329.P1671515014213901506.a, A137329.P8503263781291652940.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A137329

/-! ## A137329.P511903963104081720

`A138377(xor(3, n)+1)`
-/

namespace A137329.P511903963104081720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138377 (Nat.xor 3 n + 1)

end

end A137329.P511903963104081720

namespace A137329

/-- `A138377(xor(3, n)+1)` -/
def P511903963104081720.Spec : Prop :=
  ∀ n, P511903963104081720.a n = A137329 n

end A137329

/-!
# A137330: a(n) = primorial(k) - prime(n) where k is the smallest number for which prime(n) <= primorial(k).

The programs for A137330, the canonical program `A137330.P2971508443877887425` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137330 has offset 1).

The definition of A137330 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 136 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A137330.P2971508443877887425

`A260188(A001097(3*n+2))-(A006093(n+1)+1)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A137330

/-- `A260188(A001097(3*n+2))-(A006093(n+1)+1)` -/
def P2971508443877887425.Spec : Prop :=
  ∀ n, P2971508443877887425.a n = A137330 (n + 1)

theorem P2971508443877887425.correct : P2971508443877887425.Spec := by
  intro n
  simp only [A137330, Nat.add_sub_cancel]

end A137330

/-! ## A137330.P15199248993603592378

`A260188(A001097(3*n+2))-A001748(n+1)/3`
-/

namespace A137330.P15199248993603592378
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A260188 (A001097 (3 * n + 2)).toNat : ℚ) - (A001748 (n + 1) : ℚ) / 3

end

end A137330.P15199248993603592378

namespace A137330

/-- `A260188(A001097(3*n+2))-A001748(n+1)/3` -/
def P15199248993603592378.Spec : Prop :=
  ∀ n, P15199248993603592378.a n = (A137330 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15199248993603592378.correct : P15199248993603592378.Spec := by
  intro n
  simp only [A137330, Nat.add_sub_cancel, A137330.P15199248993603592378.a, A137330.P2971508443877887425.a, A001097, A001097.P4407188800978097637.a, A001748, A001748.P16019639290970068825.a, A006093, A006093.P2906174024863549003.a, A260188, A260188.P14430406115504159420.f2, A260188.P14430406115504159420.f1, A260188.P14430406115504159420.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A002110, A002110.P13704446489392701398.a, A171821, A171821.P6124203405807324285.a, A077800, A077800.P16009445446139691322.a, A130706, A130706.P6943270999618007984.a, A096281, A096281.P9870488552655544131.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A137330

/-! ## A137330.P10473348311824572910

`A260188(A230026(n+1))-A000040(n+1)`
-/

namespace A137330.P10473348311824572910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260188 (A230026 (n + 1)).toNat - A000040 (n + 1)

end

end A137330.P10473348311824572910

namespace A137330

/-- `A260188(A230026(n+1))-A000040(n+1)` -/
def P10473348311824572910.Spec : Prop :=
  ∀ n, P10473348311824572910.a n = A137330 (n + 1)

end A137330

/-! ## A137330.P17777021816828635345

`A260188(A230026(n+1))-sqrt(A001248(n+1))`
-/

namespace A137330.P17777021816828635345
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A260188 (A230026 (n + 1)).toNat : ℝ) - Real.sqrt (A001248 (n + 1) : ℝ)

end

end A137330.P17777021816828635345

namespace A137330

/-- `A260188(A230026(n+1))-sqrt(A001248(n+1))` -/
def P17777021816828635345.Spec : Prop :=
  ∀ n, P17777021816828635345.a n = (A137330 (n + 1) : ℝ)

end A137330

/-! ## A137330.P7899446603266747397

`A260188(A230026(n+1))-∑[A054541(n+1)]`
-/

namespace A137330.P7899446603266747397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260188 (A230026 (n + 1)).toNat - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137330.P7899446603266747397

namespace A137330

/-- `A260188(A230026(n+1))-∑[A054541(n+1)]` -/
def P7899446603266747397.Spec : Prop :=
  ∀ n, P7899446603266747397.a n = A137330 (n + 1)

end A137330

/-!
# A137331: a(n) = 1 if the binary weight of n is prime, otherwise 0.

The programs for A137331, the canonical program `A137331.P2086045150003382942` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137331 has offset 0).

The definition of A137331 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A137331.P1898193024793467344

`char[A052294(1+n)]`
-/

namespace A137331.P1898193024793467344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052294 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A137331.P1898193024793467344

namespace A137331

/-- `char[A052294(1+n)]` -/
def P1898193024793467344.Spec : Prop :=
  ∀ n, (P1898193024793467344.a n : ℤ) = A137331 n

end A137331

/-! ## A137331.P14987081465913250472

`char[comp[A084345(1+n)]]`
-/

namespace A137331.P14987081465913250472
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084345 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A137331.P14987081465913250472

namespace A137331

/-- `char[comp[A084345(1+n)]]` -/
def P14987081465913250472.Spec : Prop :=
  ∀ n, (P14987081465913250472.a n : ℤ) = A137331 n

end A137331

/-! ## A137331.P1061152275646345946

`char[eq[2, A355034(2+n)]+2]`
-/

namespace A137331.P1061152275646345946
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355034 (2 + n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A137331.P1061152275646345946

namespace A137331

/-- `char[eq[2, A355034(2+n)]+2]` -/
def P1061152275646345946.Spec : Prop :=
  ∀ n, (P1061152275646345946.a n : ℤ) = A137331 n

end A137331

/-! ## A137331.P15110113551697858036

`A010051(∏{e}[2*a(and(n, n-1)), #])` with `a(0)=1`
-/

namespace A137331.P15110113551697858036
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * f1 (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)

end

end A137331.P15110113551697858036

namespace A137331

/-- `A010051(∏{e}[2*a(and(n, n-1)), #])` -/
def P15110113551697858036.Spec : Prop :=
  ∀ n, P15110113551697858036.a n = A137331 n

end A137331

/-! ## A137331.P2086045150003382942

`A101436(A001316(n))`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A137331

/-- `A101436(A001316(n))` -/
def P2086045150003382942.Spec : Prop :=
  ∀ n, P2086045150003382942.a n = A137331 n

theorem P2086045150003382942.correct : P2086045150003382942.Spec := by
  intro n
  simp only [A137331]

end A137331

/-! ## A137331.P12339774440412076530

`A257000(A000120(n))`
-/

namespace A137331.P12339774440412076530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257000 (A000120 n).toNat

end

end A137331.P12339774440412076530

namespace A137331

/-- `A257000(A000120(n))` -/
def P12339774440412076530.Spec : Prop :=
  ∀ n, P12339774440412076530.a n = A137331 n

end A137331

/-! ## A137331.P7156342328979781455

`A302048(A000120(n)²)`
-/

namespace A137331.P7156342328979781455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302048 (A000120 n ^ 2).toNat

end

end A137331.P7156342328979781455

namespace A137331

/-- `A302048(A000120(n)²)` -/
def P7156342328979781455.Spec : Prop :=
  ∀ n, P7156342328979781455.a n = A137331 n

end A137331

/-! ## A137331.P5321038858215370227

`A088534(xor(2, A088512(n)))`
-/

namespace A137331.P5321038858215370227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088534 (Int.xor 2 (A088512 n)).toNat

end

end A137331.P5321038858215370227

namespace A137331

/-- `A088534(xor(2, A088512(n)))` -/
def P5321038858215370227.Spec : Prop :=
  ∀ n, P5321038858215370227.a n = A137331 n

end A137331

/-! ## A137331.P6587826898010993902

`A081603(∑{e}[A324467(n), #])`
-/

namespace A137331.P6587826898010993902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324467 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081603 (∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p)

end

end A137331.P6587826898010993902

namespace A137331

/-- `A081603(∑{e}[A324467(n), #])` -/
def P6587826898010993902.Spec : Prop :=
  ∀ n, P6587826898010993902.a n = A137331 n

end A137331

/-! ## A137331.P6550840130871492260

`A105700(A000120(n)²)/2`
-/

namespace A137331.P6550840130871492260
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A105700 (A000120 n ^ 2).toNat : ℚ) / 2

end

end A137331.P6550840130871492260

namespace A137331

/-- `A105700(A000120(n)²)/2` -/
def P6550840130871492260.Spec : Prop :=
  ∀ n, P6550840130871492260.a n = (A137331 n : ℚ)

end A137331

/-! ## A137331.P9384658884151100249

`A343229(∑{e}[∑{e}[A071044(n), #], #]+1)`
-/

namespace A137331.P9384658884151100249
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071044 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343229 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p + 1)

end

end A137331.P9384658884151100249

namespace A137331

/-- `A343229(∑{e}[∑{e}[A071044(n), #], #]+1)` -/
def P9384658884151100249.Spec : Prop :=
  ∀ n, P9384658884151100249.a n = A137331 n

end A137331

/-! ## A137331.P14318833412397983133

`char[(n+1)*A387305(n+1)]`
-/

namespace A137331.P14318833412397983133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A387305 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A137331.P14318833412397983133

namespace A137331

/-- `char[(n+1)*A387305(n+1)]` -/
def P14318833412397983133.Spec : Prop :=
  ∀ n, (P14318833412397983133.a n : ℤ) = A137331 n

end A137331

/-! ## A137331.P4160826225397080553

`A307431(A307431(A088512(n))²)`
-/

namespace A137331.P4160826225397080553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307431 (A307431 (A088512 n).toNat ^ 2).toNat

end

end A137331.P4160826225397080553

namespace A137331

/-- `A307431(A307431(A088512(n))²)` -/
def P4160826225397080553.Spec : Prop :=
  ∀ n, P4160826225397080553.a n = A137331 n

end A137331

/-! ## A137331.P2006252200522670532

`A025426(A050315(n))`
-/

namespace A137331.P2006252200522670532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025426 (A050315 n).toNat

end

end A137331.P2006252200522670532

namespace A137331

/-- `A025426(A050315(n))` -/
def P2006252200522670532.Spec : Prop :=
  ∀ n, P2006252200522670532.a n = A137331 n

end A137331

/-! ## A137331.P11081712864165535853

`char[A160899(n+1)]`
-/

namespace A137331.P11081712864165535853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160899 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A137331.P11081712864165535853

namespace A137331

/-- `char[A160899(n+1)]` -/
def P11081712864165535853.Spec : Prop :=
  ∀ n, (P11081712864165535853.a n : ℤ) = A137331 n

end A137331

/-! ## A137331.P17579542780643268725

`A022925(A093659(n))`
-/

namespace A137331.P17579542780643268725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022925 (A093659 n).toNat

end

end A137331.P17579542780643268725

namespace A137331

/-- `A022925(A093659(n))` -/
def P17579542780643268725.Spec : Prop :=
  ∀ n, P17579542780643268725.a n = A137331 n

end A137331

/-!
# A137332: Primes which are equal to the order of 2 modulo a prime q, sorted with respect to the value of q.

The programs for A137332, there is no canonical definition to state claims against.
-/

/-! ## A137332.P15333386252594394898

`A002326((A122094(n+1)-1)/2)`
-/

namespace A137332.P15333386252594394898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002326 (SequenceMachineLib.roundAway ((A122094 (n + 1) - 1 : ℚ) / 2)).toNat

end

end A137332.P15333386252594394898

/-! ## A137332.P7852084721484646516

`A007733(A122094(n+1))`
-/

namespace A137332.P7852084721484646516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007733 (A122094 (n + 1)).toNat

end

end A137332.P7852084721484646516

/-! ## A137332.P1563886016108174301

`p?[A014664(n+2)]`
-/

namespace A137332.P1563886016108174301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014664 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A137332.P1563886016108174301

/-! ## A137332.P16874771908136878143

`p?[gcd(A037166(n+1), A243905(n+2))]`
-/

namespace A137332.P16874771908136878143
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A037166 (n + 1)) (A243905 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A137332.P16874771908136878143

/-! ## A137332.P6953482371839595418

`p?[lcm(A082654(n+1), A211244(n+1))]`
-/

namespace A137332.P6953482371839595418
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A082654 (n + 1)) (A211244 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A137332.P6953482371839595418

/-! ## A137332.P8112582465434801023

`p?[floor(A243905(n+2)/A065091(n+1))]`
-/

namespace A137332.P8112582465434801023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A243905 (n + 2) : ℚ) / (A065091 (n + 1) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A137332.P8112582465434801023

/-! ## A137332.P5192658752922721363

`filter[A014664(n+2), A010051(#)]`
-/

namespace A137332.P5192658752922721363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014664 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A137332.P5192658752922721363

/-! ## A137332.P3663580674963194505

`A118106(2*A122094(n+1))`
-/

namespace A137332.P3663580674963194505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118106 (2 * A122094 (n + 1)).toNat

end

end A137332.P3663580674963194505

/-! ## A137332.P6227349023084620619

`p?[A118106(2*A000040(n+1))]`
-/

namespace A137332.P6227349023084620619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118106 (2 * A000040 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A137332.P6227349023084620619

/-! ## A137332.P9292513663370281775

`p?[A118106(A000040(n+1)+A000040(n+1))]`
-/

namespace A137332.P9292513663370281775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118106 (A000040 (n + 1) + A000040 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A137332.P9292513663370281775

/-! ## A137332.P6010782398971648479

`p?[A002326(A005097(n+1))]`
-/

namespace A137332.P6010782398971648479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002326 (A005097 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A137332.P6010782398971648479

/-! ## A137332.P4289981756916464370

`p?[A002326(A102781(n+1))]`
-/

namespace A137332.P4289981756916464370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002326 (A102781 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A137332.P4289981756916464370

/-! ## A137332.P7443751927963910841

`p?[A002326(A002180(n+2))]`
-/

namespace A137332.P7443751927963910841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002326 (A002180 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A137332.P7443751927963910841

/-! ## A137332.P10486787664306913502

`p?[A336843(A000040(n+1))]`
-/

namespace A137332.P10486787664306913502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336843 (A000040 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A137332.P10486787664306913502

/-! ## A137332.P11895490008037332355

`filter[A014664(n+2), A080339(#)]`
-/

namespace A137332.P11895490008037332355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014664 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A137332.P11895490008037332355

/-! ## A137332.P16836417295027760725

`p?[A007733(p?[A014681(n)])]`
-/

namespace A137332.P16836417295027760725
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007733 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A137332.P16836417295027760725

/-! ## A137332.P4164438731600406744

`p?[A007733(p?[A056847(n)])]`
-/

namespace A137332.P4164438731600406744
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056847 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007733 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A137332.P4164438731600406744

/-! ## A137332.P12379751614106697513

`p?[A007733(p?[A256450(n)])]`
-/

namespace A137332.P12379751614106697513
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256450 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007733 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A137332.P12379751614106697513

/-!
# A137334: Number of n X n crossword puzzles with dihedral symmetry group, for n odd. Acceptable crossword puzzles must have all words of length 3 or more, at least one word in each row and each column and be connected.

The programs for A137334, there is no canonical definition to state claims against.
-/

/-! ## A137334.P1956551997005027595

`A175092(A150029(n))`
-/

namespace A137334.P1956551997005027595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175092 (A150029 n).toNat

end

end A137334.P1956551997005027595

/-!
# A137336: Triangle read by rows, with 2-variable g.f. (-2*x*t+t^2)/(1-2*x*t+t^2).

The programs for A137336, there is no canonical definition to state claims against.
-/

/-! ## A137336.P13656606708121724788

`2*T(n-1,k-1)-T(n-2,k)` with `a(0)=0, a(1)=0, a(2)=-2, a(3)=1`
-/

namespace A137336.P13656606708121724788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, -2, 1] fun n a =>
  2 * SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2 a n

end

end A137336.P13656606708121724788

/-! ## A137336.P13329083830473926638

`floor(acot(n)-A053117(n))`
-/

namespace A137336.P13329083830473926638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (n : ℝ) - (A053117 n : ℝ)⌋

end

end A137336.P13329083830473926638

/-! ## A137336.P17959384460972858276

`-A053117(round(sqrt(1+n²)))`
-/

namespace A137336.P17959384460972858276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A053117 (SequenceMachineLib.roundAway (Real.sqrt (1 + n ^ 2 : ℝ))).toNat

end

end A137336.P17959384460972858276

/-! ## A137336.P7469009230690875622

`A000007(n)-A053117(n)`
-/

namespace A137336.P7469009230690875622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n - A053117 n

end

end A137336.P7469009230690875622

/-! ## A137336.P16769960221012460817

`A151878(n)-A053117(n)`
-/

namespace A137336.P16769960221012460817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151878 n - A053117 n

end

end A137336.P16769960221012460817

/-! ## A137336.P16417150324674099133

`A151909(n)-A053117(n)`
-/

namespace A137336.P16417150324674099133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151909 n - A053117 n

end

end A137336.P16417150324674099133

/-! ## A137336.P10329320920916775026

`A151933(n)-A053117(n)`
-/

namespace A137336.P10329320920916775026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 n - A053117 n

end

end A137336.P10329320920916775026

/-! ## A137336.P1282082298824488357

`A053117(n)*A057428(n)`
-/

namespace A137336.P1282082298824488357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053117 n * A057428 n

end

end A137336.P1282082298824488357

/-! ## A137336.P5278614951412530449

`A053117(n)*A134824(n)`
-/

namespace A137336.P5278614951412530449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053117 n * A134824 n

end

end A137336.P5278614951412530449

/-! ## A137336.P7347816010513217944

`A000038(n)/2-A053117(n)`
-/

namespace A137336.P7347816010513217944
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000038 n : ℚ) / 2 - (A053117 n : ℚ)

end

end A137336.P7347816010513217944

/-!
# A137337: T(i,j) = (-1)^(i+j)*(i+1)*binomial(i,j)*2^(i-j)*4^j.

The programs for A137337, the canonical program `A137337.P10686852196539418959` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137337 has offset 0).

The definition of A137337 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A137337.anchor (n : ℕ) : (A137337 n : ℚ) = ((-1) ^ (SequenceMachineLib.triRow n + SequenceMachineLib.triCol n) * (SequenceMachineLib.triRow n + 1 : ℤ) * (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) : ℚ) * (2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) * (4 ^ SequenceMachineLib.triCol n : ℚ)` in `Proof.A137.A137337`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A137337.P10686852196539418959

`(-1)^(row(n)+col(n))*(row(n)+1)*C(row(n), col(n))*2^(row(n)-col(n))*4^col(n)`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A137337

/-- `(-1)^(row(n)+col(n))*(row(n)+1)*C(row(n), col(n))*2^(row(n)-col(n))*4^col(n)` -/
def P10686852196539418959.Spec : Prop :=
  ∀ n, P10686852196539418959.a n = (A137337 n : ℚ)

end A137337

/-! ## A137337.P3161309944173779608

`A003506(1+n)*A122803(A051162(n))`
-/

namespace A137337.P3161309944173779608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003506 (1 + n) * A122803 (A051162 n).toNat

end

end A137337.P3161309944173779608

namespace A137337

/-- `A003506(1+n)*A122803(A051162(n))` -/
def P3161309944173779608.Spec : Prop :=
  ∀ n, P3161309944173779608.a n = A137337 n

end A137337

/-! ## A137337.P15094659872438708031

`A001787(A002024(1+n))*A303872(n)`
-/

namespace A137337.P15094659872438708031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001787 (A002024 (1 + n)).toNat * A303872 n

end

end A137337.P15094659872438708031

namespace A137337

/-- `A001787(A002024(1+n))*A303872(n)` -/
def P15094659872438708031.Spec : Prop :=
  ∀ n, P15094659872438708031.a n = A137337 n

end A137337

/-! ## A137337.P5418282710686892921

`A001787(A003056(n)+1)*A303872(n)`
-/

namespace A137337.P5418282710686892921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001787 (A003056 n + 1).toNat * A303872 n

end

end A137337.P5418282710686892921

namespace A137337

/-- `A001787(A003056(n)+1)*A303872(n)` -/
def P5418282710686892921.Spec : Prop :=
  ∀ n, P5418282710686892921.a n = A137337 n

end A137337

/-! ## A137337.P16041873439204179849

`A002024(n+1)*A137688(n)*A303872(n)`
-/

namespace A137337.P16041873439204179849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (n + 1) * A137688 n * A303872 n

end

end A137337.P16041873439204179849

namespace A137337

/-- `A002024(n+1)*A137688(n)*A303872(n)` -/
def P16041873439204179849.Spec : Prop :=
  ∀ n, P16041873439204179849.a n = A137337 n

end A137337

/-! ## A137337.P3636273723324793174

`2^A002262(n)*A130595(n)*A001787(A002024(n+1))`
-/

namespace A137337.P3636273723324793174
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A002262 n : ℤ) * (A130595 n : ℚ) * (A001787 (A002024 (n + 1)).toNat : ℚ)

end

end A137337.P3636273723324793174

namespace A137337

/-- `2^A002262(n)*A130595(n)*A001787(A002024(n+1))` -/
def P3636273723324793174.Spec : Prop :=
  ∀ n, P3636273723324793174.a n = (A137337 n : ℚ)

end A137337

/-!
# A137338: Triangle read by rows: T(n,k), 0 <= k <= n, gives the coefficients of the Charlier polynomials (with parameter a=1), ordered by rising powers.

The programs for A137338, there is no canonical definition to state claims against.
-/

/-! ## A137338.P495817989813857702

`T(n-1,k-1)-(T(n-2,k)+T(n-1,k))*row(n)` with `a(0)=1`
-/

namespace A137338.P495817989813857702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triUp2 a n + SequenceMachineLib.triUp a n) * (SequenceMachineLib.triRow n : ℤ)

end

end A137338.P495817989813857702

/-! ## A137338.P5123989453078902514

`T(n-1,k-1)-(T(row(n)-2, col(n))+T(n-1,k))*row(n)` with `a(0)=1`
-/

namespace A137338.P5123989453078902514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) (SequenceMachineLib.triCol n : ℤ) + SequenceMachineLib.triUp a n) * (SequenceMachineLib.triRow n : ℤ)

end

end A137338.P5123989453078902514

/-!
# A137339: A triangular sequence from a functional coefficient expansion of a raising factorial type: p(x,t)=1/(1-t)^(m*x);m=3.

The programs for A137339, there is no canonical definition to state claims against.
-/

/-! ## A137339.P2808718396551456086

`(row(n)-1)*T(n-1,k)+3*T(n-1,k-1)` with `a(0)=1`
-/

namespace A137339.P2808718396551456086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((SequenceMachineLib.triRow n : ℤ) - 1) * SequenceMachineLib.triUp a n + 3 * SequenceMachineLib.triUpLeft a n

end

end A137339.P2808718396551456086

/-! ## A137339.P5526598103403081849

`3*T(n-1,k-1)-(1-row(n))*T(n-1,k)` with `a(0)=1`
-/

namespace A137339.P5526598103403081849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * SequenceMachineLib.triUpLeft a n - (1 - (SequenceMachineLib.triRow n : ℤ)) * SequenceMachineLib.triUp a n

end

end A137339.P5526598103403081849

/-! ## A137339.P14110847595991890894

`3^col(n)*A132393(n)`
-/

namespace A137339.P14110847595991890894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ SequenceMachineLib.triCol n : ℤ) * A132393 n

end

end A137339.P14110847595991890894

/-! ## A137339.P10306496868181306241

`A000244(col(n))*A132393(n)`
-/

namespace A137339.P10306496868181306241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 (SequenceMachineLib.triCol n) * A132393 n

end

end A137339.P10306496868181306241

/-! ## A137339.P5300784362589504277

`3^A002262(n)*A132393(n)`
-/

namespace A137339.P5300784362589504277
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A002262 n : ℤ) * (A132393 n : ℚ)

end

end A137339.P5300784362589504277

/-!
# A137340: a(n) = 2*a(n-1) + 3*a(n-2), with a(0) = 1, a(1) = 9.

The programs for A137340, the canonical program `A137340.P8785401060333508904` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137340 has offset 0).

The definition of A137340 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)+3*a(n-2)` (program `A137340.P8785401060333508904`, by `A137340.P8785401060333508904.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A137340.P4042124180907956594

`ogf((1+7x)/(1-2x-3x^2))`
-/

namespace A137340.P4042124180907956594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 7] [1, -2, -3] n

end

end A137340.P4042124180907956594

namespace A137340

/-- `ogf((1+7x)/(1-2x-3x^2))` -/
def P4042124180907956594.Spec : Prop :=
  ∀ n, P4042124180907956594.a n = A137340 n

/-- Found by the tactic `generating_function`. -/
theorem P4042124180907956594.correct : P4042124180907956594.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137340, Nat.add_sub_cancel, A137340.P4042124180907956594.a, A137340.P8785401060333508904.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A137340

/-! ## A137340.P13779800875112645658

`20*3^(n-2)+a(n-2)` with `a(0)=1, a(1)=9`
-/

namespace A137340.P13779800875112645658
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 9] fun n a =>
  20 * (3 : ℚ) ^ ((n : ℤ) - 2 : ℤ) + a (n - 2)

end

end A137340.P13779800875112645658

namespace A137340

/-- `20*3^(n-2)+a(n-2)` -/
def P13779800875112645658.Spec : Prop :=
  ∀ n, P13779800875112645658.a n = (A137340 n : ℚ)

end A137340

/-! ## A137340.P4349159509918643654

`(5*3^n-3*(-1)^n)/2`
-/

namespace A137340.P4349159509918643654
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 3 ^ n : ℤ) - 3 * (-1) ^ n : ℚ) / 2

end

end A137340.P4349159509918643654

namespace A137340

/-- `(5*3^n-3*(-1)^n)/2` -/
def P4349159509918643654.Spec : Prop :=
  ∀ n, P4349159509918643654.a n = (A137340 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P4349159509918643654.correct : P4349159509918643654.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A137340, Nat.add_sub_cancel, A137340.P4349159509918643654.a, A137340.P8785401060333508904.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A137340, Nat.add_sub_cancel, A137340.P4349159509918643654.a, A137340.P8785401060333508904.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A137340

/-! ## A137340.P8785401060333508904

`2*a(n-1)+3*a(n-2)` with `a(0)=1, a(1)=9`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A137340

/-- `2*a(n-1)+3*a(n-2)` -/
def P8785401060333508904.Spec : Prop :=
  ∀ n, (P8785401060333508904.a n : ℤ) = A137340 n

theorem P8785401060333508904.correct : P8785401060333508904.Spec := by
  intro n
  simp only [A137340]

end A137340

/-! ## A137340.P1405670120779330772

`A096019(n)-2*(-1)^n`
-/

namespace A137340.P1405670120779330772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096019 n - 2 * (-1) ^ n

end

end A137340.P1405670120779330772

namespace A137340

/-- `A096019(n)-2*(-1)^n` -/
def P1405670120779330772.Spec : Prop :=
  ∀ n, P1405670120779330772.a n = A137340 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1405670120779330772.correct : P1405670120779330772.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137340] [A137340.P1405670120779330772.a, A137340.P8785401060333508904.a] [A096019, A096019.P2970911028119401743.a]

end A137340

/-! ## A137340.P5513460819983958090

`Δ[-(3*xor(1, -a(n-1)))]` with `a(0)=2`
-/

namespace A137340.P5513460819983958090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  -(3 * Int.xor 1 (-f1 (n - 1)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137340.P5513460819983958090

namespace A137340

/-- `Δ[-(3*xor(1, -a(n-1)))]` -/
def P5513460819983958090.Spec : Prop :=
  ∀ n, P5513460819983958090.a n = A137340 n

end A137340

/-! ## A137340.P8737508504031169297

`Δ[A135522(n)]`
-/

namespace A137340.P8737508504031169297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135522 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137340.P8737508504031169297

namespace A137340

/-- `Δ[A135522(n)]` -/
def P8737508504031169297.Spec : Prop :=
  ∀ n, P8737508504031169297.a n = A137340 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8737508504031169297.correct : P8737508504031169297.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137340] [A137340.P8737508504031169297.f1, A137340.P8737508504031169297.a, A137340.P8785401060333508904.a] [A135522, A135522.P7897882657442926473.a]

end A137340

/-! ## A137340.P14790142590335989341

`A120471(n)+3^n`
-/

namespace A137340.P14790142590335989341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120471 n + (3 ^ n : ℤ)

end

end A137340.P14790142590335989341

namespace A137340

/-- `A120471(n)+3^n` -/
def P14790142590335989341.Spec : Prop :=
  ∀ n, P14790142590335989341.a n = A137340 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14790142590335989341.correct : P14790142590335989341.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137340] [A137340.P14790142590335989341.a, A137340.P8785401060333508904.a] [A120471, A120471.P1065442861071889028.a, A015518, A015518.P6264788535366608161.a]

end A137340

/-! ## A137340.P14407916838658185805

`abs(5*A165553(n)-6)`
-/

namespace A137340.P14407916838658185805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |5 * A165553 n - 6|

end

end A137340.P14407916838658185805

namespace A137340

/-- `abs(5*A165553(n)-6)` -/
def P14407916838658185805.Spec : Prop :=
  ∀ n, P14407916838658185805.a n = A137340 n

end A137340

/-! ## A137340.P10476438055031343822

`Δ[A081250(n)+gcd(2, n)]`
-/

namespace A137340.P10476438055031343822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081250 n + (Nat.gcd 2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137340.P10476438055031343822

namespace A137340

/-- `Δ[A081250(n)+gcd(2, n)]` -/
def P10476438055031343822.Spec : Prop :=
  ∀ n, P10476438055031343822.a n = A137340 n

end A137340

/-! ## A137340.P8169823813779219773

`Δ[A060925(n)+(-1)^n]`
-/

namespace A137340.P8169823813779219773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060925 n + (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137340.P8169823813779219773

namespace A137340

/-- `Δ[A060925(n)+(-1)^n]` -/
def P8169823813779219773.Spec : Prop :=
  ∀ n, P8169823813779219773.a n = A137340 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8169823813779219773.correct : P8169823813779219773.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137340] [A137340.P8169823813779219773.f1, A137340.P8169823813779219773.a, A137340.P8785401060333508904.a] [A060925, A060925.P14851105397600140994.a]

end A137340

/-! ## A137340.P13439623253253848235

`A134931(n)+A010674(n)`
-/

namespace A137340.P13439623253253848235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134931 n + A010674 n

end

end A137340.P13439623253253848235

namespace A137340

/-- `A134931(n)+A010674(n)` -/
def P13439623253253848235.Spec : Prop :=
  ∀ n, P13439623253253848235.a n = A137340 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13439623253253848235.correct : P13439623253253848235.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137340] [A137340.P13439623253253848235.a, A137340.P8785401060333508904.a] [A010674, A010674.P10505680542551797590.a, A134931, A134931.P9279205162419742414.a]

end A137340

/-! ## A137340.P7671084536932597162

`A164907(n)+A105723(n)`
-/

namespace A137340.P7671084536932597162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164907 n + A105723 n

end

end A137340.P7671084536932597162

namespace A137340

/-- `A164907(n)+A105723(n)` -/
def P7671084536932597162.Spec : Prop :=
  ∀ n, P7671084536932597162.a n = A137340 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7671084536932597162.correct : P7671084536932597162.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137340] [A137340.P7671084536932597162.a, A137340.P8785401060333508904.a] [A105723, A105723.P18140863241470504792.a, A164907, A164907.P5530758451428404576.a]

end A137340

/-! ## A137340.P4660080949834161360

`A105723(n)+A046717(n+1)`
-/

namespace A137340.P4660080949834161360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105723 n + A046717 (n + 1)

end

end A137340.P4660080949834161360

namespace A137340

/-- `A105723(n)+A046717(n+1)` -/
def P4660080949834161360.Spec : Prop :=
  ∀ n, P4660080949834161360.a n = A137340 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4660080949834161360.correct : P4660080949834161360.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137340] [A137340.P4660080949834161360.a, A137340.P8785401060333508904.a] [A046717, A046717.P6816879839242327483.a, A105723, A105723.P18140863241470504792.a]

end A137340

/-! ## A137340.P18064276598068402396

`A105723(n)+A080925(n+1)`
-/

namespace A137340.P18064276598068402396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105723 n + A080925 (n + 1)

end

end A137340.P18064276598068402396

namespace A137340

/-- `A105723(n)+A080925(n+1)` -/
def P18064276598068402396.Spec : Prop :=
  ∀ n, P18064276598068402396.a n = A137340 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18064276598068402396.correct : P18064276598068402396.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137340] [A137340.P18064276598068402396.a, A137340.P8785401060333508904.a] [A080925, A080925.P4293455848562125327.a, A105723, A105723.P18140863241470504792.a]

end A137340

/-! ## A137340.P15406458590889774774

`A084182(n+1)-A046717(n)`
-/

namespace A137340.P15406458590889774774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084182 (n + 1) - A046717 n

end

end A137340.P15406458590889774774

namespace A137340

/-- `A084182(n+1)-A046717(n)` -/
def P15406458590889774774.Spec : Prop :=
  ∀ n, P15406458590889774774.a n = A137340 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15406458590889774774.correct : P15406458590889774774.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137340] [A137340.P15406458590889774774.a, A137340.P8785401060333508904.a] [A046717, A046717.P6816879839242327483.a, A084182, A084182.P908938321505492218.a]

end A137340

/-! ## A137340.P15730791718642179810

`A010685(n)+A134931(n)-1`
-/

namespace A137340.P15730791718642179810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010685 n + (A134931 n - 1)

end

end A137340.P15730791718642179810

namespace A137340

/-- `A010685(n)+A134931(n)-1` -/
def P15730791718642179810.Spec : Prop :=
  ∀ n, P15730791718642179810.a n = A137340 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15730791718642179810.correct : P15730791718642179810.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137340] [A137340.P15730791718642179810.a, A137340.P8785401060333508904.a] [A010685, A010685.P2143068417057673313.a, A134931, A134931.P9279205162419742414.a]

end A137340

/-! ## A137340.P411333878613620379

`A102345(n+1)-A046717(n)`
-/

namespace A137340.P411333878613620379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102345 (n + 1) - A046717 n

end

end A137340.P411333878613620379

namespace A137340

/-- `A102345(n+1)-A046717(n)` -/
def P411333878613620379.Spec : Prop :=
  ∀ n, P411333878613620379.a n = A137340 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P411333878613620379.correct : P411333878613620379.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137340] [A137340.P411333878613620379.a, A137340.P8785401060333508904.a] [A046717, A046717.P6816879839242327483.a, A102345, A102345.P8967953284378148336.a]

end A137340

/-! ## A137340.P1388461885206733225

`A135522(n+1)-A135522(n)`
-/

namespace A137340.P1388461885206733225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135522 (n + 1) - A135522 n

end

end A137340.P1388461885206733225

namespace A137340

/-- `A135522(n+1)-A135522(n)` -/
def P1388461885206733225.Spec : Prop :=
  ∀ n, P1388461885206733225.a n = A137340 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1388461885206733225.correct : P1388461885206733225.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137340] [A137340.P1388461885206733225.a, A137340.P8785401060333508904.a] [A135522, A135522.P7897882657442926473.a]

end A137340

/-! ## A137340.P11997306799594056464

`2*A060925(n)-A033999(n)`
-/

namespace A137340.P11997306799594056464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A060925 n - A033999 n

end

end A137340.P11997306799594056464

namespace A137340

/-- `2*A060925(n)-A033999(n)` -/
def P11997306799594056464.Spec : Prop :=
  ∀ n, P11997306799594056464.a n = A137340 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11997306799594056464.correct : P11997306799594056464.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137340] [A137340.P11997306799594056464.a, A137340.P8785401060333508904.a] [A033999, A033999.P17703899380244199787.a, A060925, A060925.P14851105397600140994.a]

end A137340

/-!
# A137341: a(n) = n! * A000110(n) where A000110 is the sequence of Bell numbers.

The programs for A137341, the canonical program `A137341.P7548027360751488237` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137341 has offset 0).

The definition of A137341 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n!*A000110(n)` (program `A137341.P7548027360751488237`, by `A137341.P7548027360751488237.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A137341.P7548027360751488237

`n!*A000110(n)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A137341

/-- `n!*A000110(n)` -/
def P7548027360751488237.Spec : Prop :=
  ∀ n, P7548027360751488237.a n = A137341 n

theorem P7548027360751488237.correct : P7548027360751488237.Spec := by
  intro n
  simp only [A137341]

end A137341

/-! ## A137341.P14545547441229149520

`abs(n!*A292935(n))`
-/

namespace A137341.P14545547441229149520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(Nat.factorial n : ℤ) * A292935 n|

end

end A137341.P14545547441229149520

namespace A137341

/-- `abs(n!*A292935(n))` -/
def P14545547441229149520.Spec : Prop :=
  ∀ n, P14545547441229149520.a n = A137341 n

end A137341

/-! ## A137341.P3994466206549482838

`sqrt(A001247(n))*n!`
-/

namespace A137341.P3994466206549482838
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001247 n : ℝ) * (Nat.factorial n : ℝ)

end

end A137341.P3994466206549482838

namespace A137341

/-- `sqrt(A001247(n))*n!` -/
def P3994466206549482838.Spec : Prop :=
  ∀ n, P3994466206549482838.a n = (A137341 n : ℝ)

end A137341

/-! ## A137341.P3553441200696836844

`n!*A011971(∑[n])`
-/

namespace A137341.P3553441200696836844
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A011971 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A137341.P3553441200696836844

namespace A137341

/-- `n!*A011971(∑[n])` -/
def P3553441200696836844.Spec : Prop :=
  ∀ n, P3553441200696836844.a n = A137341 n

end A137341

/-! ## A137341.P4145382510310930368

`n!*A049020(∑[n])`
-/

namespace A137341.P4145382510310930368
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A049020 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A137341.P4145382510310930368

namespace A137341

/-- `n!*A049020(∑[n])` -/
def P4145382510310930368.Spec : Prop :=
  ∀ n, P4145382510310930368.a n = A137341 n

end A137341

/-!
# A137344: a(n)=4a(n-2). Also 3*A084221.

The programs for A137344, the canonical program `A137344.P13027439129769656836` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137344 has offset 0).

The definition of A137344 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-2)` (program `A137344.P13027439129769656836`, by `A137344.P13027439129769656836.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A137344.P13027439129769656836

`4*a(n-2)` with `a(0)=3, a(1)=9`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A137344

/-- `4*a(n-2)` -/
def P13027439129769656836.Spec : Prop :=
  ∀ n, (P13027439129769656836.a n : ℤ) = A137344 n

theorem P13027439129769656836.correct : P13027439129769656836.Spec := by
  intro n
  simp only [A137344]

end A137344

/-! ## A137344.P9780776941295634130

`record[4*T(n-1,k-1)]` with `a(0)=3, a(1)=9`
-/

namespace A137344.P9780776941295634130
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 9] fun n f1 =>
  4 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A137344.P9780776941295634130

namespace A137344

/-- `record[4*T(n-1,k-1)]` -/
def P9780776941295634130.Spec : Prop :=
  ∀ n, (P9780776941295634130.a n : ℤ) = A137344 n

end A137344

/-! ## A137344.P1302659284797072486

`record[4*T(n-1,k)]` with `a(0)=3, a(1)=3, a(2)=9`
-/

namespace A137344.P1302659284797072486
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 3, 9] fun n f1 =>
  4 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A137344.P1302659284797072486

namespace A137344

/-- `record[4*T(n-1,k)]` -/
def P1302659284797072486.Spec : Prop :=
  ∀ n, (P1302659284797072486.a n : ℤ) = A137344 n

end A137344

/-! ## A137344.P2329398660067411204

`ogf((3+9x)/(1-4x^2))`
-/

namespace A137344.P2329398660067411204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 9] [1, 0, -4] n

end

end A137344.P2329398660067411204

namespace A137344

/-- `ogf((3+9x)/(1-4x^2))` -/
def P2329398660067411204.Spec : Prop :=
  ∀ n, P2329398660067411204.a n = A137344 n

/-- Found by the tactic `generating_function`. -/
theorem P2329398660067411204.correct : P2329398660067411204.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137344, Nat.add_sub_cancel, A137344.P2329398660067411204.a, A137344.P13027439129769656836.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A137344

/-! ## A137344.P10600080599967588659

`abs(Δ[(-2)^xor(1, n)])`
-/

namespace A137344.P10600080599967588659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A137344.P10600080599967588659

namespace A137344

/-- `abs(Δ[(-2)^xor(1, n)])` -/
def P10600080599967588659.Spec : Prop :=
  ∀ n, P10600080599967588659.a n = A137344 n

end A137344

/-! ## A137344.P17791581184518061521

`∏[4/a(n-1)]` with `a(0)=3, a(1)=3`
-/

namespace A137344.P17791581184518061521
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [3, 3] fun n f1 =>
  4 / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A137344.P17791581184518061521

namespace A137344

/-- `∏[4/a(n-1)]` -/
def P17791581184518061521.Spec : Prop :=
  ∀ n, P17791581184518061521.a n = (A137344 n : ℚ)

end A137344

/-! ## A137344.P11380245929020018451

`lcm(3, Δ[(-2)^xor(1, n)])`
-/

namespace A137344.P11380245929020018451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ Nat.xor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 3 (f1 (n + 1) - f1 n)

end

end A137344.P11380245929020018451

namespace A137344

/-- `lcm(3, Δ[(-2)^xor(1, n)])` -/
def P11380245929020018451.Spec : Prop :=
  ∀ n, (P11380245929020018451.a n : ℤ) = A137344 n

end A137344

/-! ## A137344.P8469448088100213431

`a(n-2)/(1/2)²` with `a(0)=3, a(1)=9`
-/

namespace A137344.P8469448088100213431
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [3, 9] fun n a =>
  a (n - 2) / ((1 : ℚ) / 2) ^ 2

end

end A137344.P8469448088100213431

namespace A137344

/-- `a(n-2)/(1/2)²` -/
def P8469448088100213431.Spec : Prop :=
  ∀ n, P8469448088100213431.a n = (A137344 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P8469448088100213431.correct : P8469448088100213431.Spec := by
  sequence_tactic Tactics.offset_window_closers [A137344] [A137344.P8469448088100213431.a, A137344.P13027439129769656836.a] []

end A137344

/-! ## A137344.P11050819036261738057

`3*A084221(n)`
-/

namespace A137344.P11050819036261738057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A084221 n

end

end A137344.P11050819036261738057

namespace A137344

/-- `3*A084221(n)` -/
def P11050819036261738057.Spec : Prop :=
  ∀ n, P11050819036261738057.a n = A137344 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11050819036261738057.correct : P11050819036261738057.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137344] [A137344.P11050819036261738057.a, A137344.P13027439129769656836.a] [A084221, A084221.P15507329157837771757.a]

end A137344

/-! ## A137344.P5979408079979677622

`3*Δ[A097163(n)]`
-/

namespace A137344.P5979408079979677622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097163 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (f1 (n + 1) - f1 n)

end

end A137344.P5979408079979677622

namespace A137344

/-- `3*Δ[A097163(n)]` -/
def P5979408079979677622.Spec : Prop :=
  ∀ n, P5979408079979677622.a n = A137344 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5979408079979677622.correct : P5979408079979677622.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137344] [A137344.P5979408079979677622.f1, A137344.P5979408079979677622.a, A137344.P13027439129769656836.a] [A097163, A097163.P15039010162723198516.a]

end A137344

/-! ## A137344.P9370526339127473999

`3*Δ[A137208(n)]`
-/

namespace A137344.P9370526339127473999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137208 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (f1 (n + 1) - f1 n)

end

end A137344.P9370526339127473999

namespace A137344

/-- `3*Δ[A137208(n)]` -/
def P9370526339127473999.Spec : Prop :=
  ∀ n, P9370526339127473999.a n = A137344 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9370526339127473999.correct : P9370526339127473999.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137344] [A137344.P9370526339127473999.f1, A137344.P9370526339127473999.a, A137344.P13027439129769656836.a] [A137208, A137208.P17680422444655002418.a]

end A137344

/-! ## A137344.P8457570889657309729

`lcm(3, A074323(n+1)²)`
-/

namespace A137344.P8457570889657309729
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 3 (A074323 (n + 1) ^ 2)

end

end A137344.P8457570889657309729

namespace A137344

/-- `lcm(3, A074323(n+1)²)` -/
def P8457570889657309729.Spec : Prop :=
  ∀ n, (P8457570889657309729.a n : ℤ) = A137344 n

end A137344

/-! ## A137344.P8040454472532952894

`3/2*A122756(n+1)`
-/

namespace A137344.P8040454472532952894
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) / 2 * (A122756 (n + 1) : ℚ)

end

end A137344.P8040454472532952894

namespace A137344

/-- `3/2*A122756(n+1)` -/
def P8040454472532952894.Spec : Prop :=
  ∀ n, P8040454472532952894.a n = (A137344 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8040454472532952894.correct : P8040454472532952894.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137344] [A137344.P8040454472532952894.a, A137344.P13027439129769656836.a] [A122756, A122756.P538582825866431459.a]

end A137344

/-! ## A137344.P717357498962261682

`2^(n-1)*A010725(n)`
-/

namespace A137344.P717357498962261682
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A010725 n : ℚ)

end

end A137344.P717357498962261682

namespace A137344

/-- `2^(n-1)*A010725(n)` -/
def P717357498962261682.Spec : Prop :=
  ∀ n, P717357498962261682.a n = (A137344 n : ℚ)

end A137344

/-! ## A137344.P833634735805624620

`∑[A007283((n*gcd(2, n))%(n+2))]`
-/

namespace A137344.P833634735805624620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007283 (n * Nat.gcd 2 n % (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137344.P833634735805624620

namespace A137344

/-- `∑[A007283((n*gcd(2, n))%(n+2))]` -/
def P833634735805624620.Spec : Prop :=
  ∀ n, P833634735805624620.a n = A137344 n

end A137344

/-! ## A137344.P6282120905408899788

`A134693(A042948(n))`
-/

namespace A137344.P6282120905408899788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134693 (A042948 n).toNat

end

end A137344.P6282120905408899788

namespace A137344

/-- `A134693(A042948(n))` -/
def P6282120905408899788.Spec : Prop :=
  ∀ n, P6282120905408899788.a n = A137344 n

end A137344

/-! ## A137344.P17672353039202040084

`A178715(A047221(n+2))`
-/

namespace A137344.P17672353039202040084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178715 (A047221 (n + 2)).toNat

end

end A137344.P17672353039202040084

namespace A137344

/-- `A178715(A047221(n+2))` -/
def P17672353039202040084.Spec : Prop :=
  ∀ n, P17672353039202040084.a n = A137344 n

end A137344

/-! ## A137344.P11098673188500713237

`A016116(n)*A134693(n)`
-/

namespace A137344.P11098673188500713237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n * A134693 n

end

end A137344.P11098673188500713237

namespace A137344

/-- `A016116(n)*A134693(n)` -/
def P11098673188500713237.Spec : Prop :=
  ∀ n, P11098673188500713237.a n = A137344 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11098673188500713237.correct : P11098673188500713237.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137344] [A137344.P11098673188500713237.a, A137344.P13027439129769656836.a] [A016116, A016116.P661627231399665482.a, A134693, A134693.P17907923423065045904.a, A133806, A133806.P8341543950940897552.a]

end A137344

/-! ## A137344.P4173396394877097522

`A010707(n)*A213173(n)`
-/

namespace A137344.P4173396394877097522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010707 n * A213173 n

end

end A137344.P4173396394877097522

namespace A137344

/-- `A010707(n)*A213173(n)` -/
def P4173396394877097522.Spec : Prop :=
  ∀ n, P4173396394877097522.a n = A137344 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4173396394877097522.correct : P4173396394877097522.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137344] [A137344.P4173396394877097522.a, A137344.P13027439129769656836.a] [A010707, A010707.P13260700574166039602.a, A213173, A213173.P16493910666287653192.a]

end A137344

/-! ## A137344.P9786001151183855670

`lcm(A010707(n), A084221(n))`
-/

namespace A137344.P9786001151183855670
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A010707 n) (A084221 n)

end

end A137344.P9786001151183855670

namespace A137344

/-- `lcm(A010707(n), A084221(n))` -/
def P9786001151183855670.Spec : Prop :=
  ∀ n, (P9786001151183855670.a n : ℤ) = A137344 n

end A137344

/-!
# A137345: a(n) = binomial( n(n+1)/2, n) mod n.

The programs for A137345, the canonical program `A137345.P18290114486492900245` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137345 has offset 1).

The definition of A137345 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C((n+1)*(n+2)/2, n+1)%(n+1)` (program `A137345.P18290114486492900245`, by `A137345.P18290114486492900245.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A137345.P15789791345844233936

`A014068(n+1)%(n+1)`
-/

namespace A137345.P15789791345844233936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014068 (n + 1)) (n + 1 : ℤ)

end

end A137345.P15789791345844233936

namespace A137345

/-- `A014068(n+1)%(n+1)` -/
def P15789791345844233936.Spec : Prop :=
  ∀ n, P15789791345844233936.a n = A137345 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15789791345844233936.correct : P15789791345844233936.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137345] [A137345.P15789791345844233936.a, A137345.P18290114486492900245.a] [A014068, A014068.P13171358390880219621.a]

end A137345

/-! ## A137345.P18290114486492900245

`C((n+1)*(n+2)/2, n+1)%(n+1)`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A137345

/-- `C((n+1)*(n+2)/2, n+1)%(n+1)` -/
def P18290114486492900245.Spec : Prop :=
  ∀ n, (P18290114486492900245.a n : ℤ) = A137345 (n + 1)

theorem P18290114486492900245.correct : P18290114486492900245.Spec := by
  intro n
  simp only [A137345, Nat.add_sub_cancel]

end A137345

/-! ## A137345.P18374970720612250786

`Δ[A139125(floor(acot(n)+n)-1)]`
-/

namespace A137345.P18374970720612250786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139125 (⌊SequenceMachineLib.acot (n : ℝ) + (n : ℝ)⌋ - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137345.P18374970720612250786

namespace A137345

/-- `Δ[A139125(floor(acot(n)+n)-1)]` -/
def P18374970720612250786.Spec : Prop :=
  ∀ n, P18374970720612250786.a n = A137345 (n + 1)

end A137345

/-! ## A137345.P2375103003070441319

`Δ[A139125(round(sqrt(n²+1))-1)]`
-/

namespace A137345.P2375103003070441319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139125 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ)) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137345.P2375103003070441319

namespace A137345

/-- `Δ[A139125(round(sqrt(n²+1))-1)]` -/
def P2375103003070441319.Spec : Prop :=
  ∀ n, P2375103003070441319.a n = A137345 (n + 1)

end A137345

/-! ## A137345.P7141522099151972776

`A139125(n)-A139125(A004273(n)-n)`
-/

namespace A137345.P7141522099151972776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139125 n - A139125 (A004273 n - (n : ℤ)).toNat

end

end A137345.P7141522099151972776

namespace A137345

/-- `A139125(n)-A139125(A004273(n)-n)` -/
def P7141522099151972776.Spec : Prop :=
  ∀ n, P7141522099151972776.a n = A137345 (n + 1)

end A137345

/-! ## A137345.P471993922024131523

`A139125(n)-A139125(A004526(A004273(n)))`
-/

namespace A137345.P471993922024131523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139125 n - A139125 (A004526 (A004273 n).toNat).toNat

end

end A137345.P471993922024131523

namespace A137345

/-- `A139125(n)-A139125(A004526(A004273(n)))` -/
def P471993922024131523.Spec : Prop :=
  ∀ n, P471993922024131523.a n = A137345 (n + 1)

end A137345

/-! ## A137345.P4726142070803941584

`A139125(n)-A139125(A000196(n²-n))`
-/

namespace A137345.P4726142070803941584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139125 n - A139125 (A000196 (n ^ 2 - n)).toNat

end

end A137345.P4726142070803941584

namespace A137345

/-- `A139125(n)-A139125(A000196(n²-n))` -/
def P4726142070803941584.Spec : Prop :=
  ∀ n, P4726142070803941584.a n = A137345 (n + 1)

end A137345

/-!
# A137350: A triangular Sequence of coefficients of a three deep polynomial recursion based on a Chebyshev kind and a Padovan recursion: Chebyshev; p(x,n)=x*p(x,n-1)-p(x,n-2); Padovan: a(n)=a(n-2)+a(n-3); Q(x, n) = x*Q(x, n - 2) - Q(x, n - 3).

The programs for A137350, there is no canonical definition to state claims against.
-/

/-! ## A137350.P13170611027248406815

`Δ[-A260089(A260058(n+1))]`
-/

namespace A137350.P13170611027248406815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A260089 (A260058 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137350.P13170611027248406815

/-! ## A137350.P2960590176553519869

`∏{e}[A002560(2*(n+3)), #-A087011(n+5)]`
-/

namespace A137350.P2960590176553519869
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002560 (2 * (n + 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, ((Nat.factorization (f1 n).natAbs p : ℤ) - A087011 (n + 5))

end

end A137350.P2960590176553519869

/-! ## A137350.P14967764198482553954

`A037012(A152955(n+1)-A353725(n+1))`
-/

namespace A137350.P14967764198482553954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037012 (A152955 (n + 1) - A353725 (n + 1)).toNat

end

end A137350.P14967764198482553954

/-! ## A137350.P4483041093018915394

`A152066(A059611(n+1))`
-/

namespace A137350.P4483041093018915394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152066 (A059611 (n + 1)).toNat

end

end A137350.P4483041093018915394

/-! ## A137350.P17843730155722148965

`A387348(∑[A240234(n+1)]+1)`
-/

namespace A137350.P17843730155722148965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240234 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387348 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A137350.P17843730155722148965

/-!
# A137351: Composite numbers n such that x^2 - n*y^2 represents -1.

The programs for A137351, there is no canonical definition to state claims against.
-/

/-! ## A137351.P16229638734152499721

`∩[A003814(n+1), A174051(n+1)]`
-/

namespace A137351.P16229638734152499721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174051 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A137351.P16229638734152499721

/-! ## A137351.P10392132901566415741

`∩[A031396(n+1), A174051(n+1)]`
-/

namespace A137351.P10392132901566415741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031396 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174051 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A137351.P10392132901566415741

/-! ## A137351.P16461298517087627975

`filter[A003814(1+n), A005171(#)]`
-/

namespace A137351.P16461298517087627975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A137351.P16461298517087627975

/-! ## A137351.P16177037760705817503

`filter[A003814(n+1), A066247(#)]`
-/

namespace A137351.P16177037760705817503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A137351.P16177037760705817503

/-! ## A137351.P8825973872620112521

`filter[A031396(n+1), A066247(#)]`
-/

namespace A137351.P8825973872620112521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031396 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A137351.P8825973872620112521

/-! ## A137351.P4264210281468017771

`filter[A003814(n+1), A202238(#)]`
-/

namespace A137351.P4264210281468017771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A137351.P4264210281468017771

/-! ## A137351.P2190201567702975271

`filter[A031396(n+1), A202238(#)]`
-/

namespace A137351.P2190201567702975271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031396 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A137351.P2190201567702975271

/-! ## A137351.P1116693693202965928

`filter[A003814(n+1), A292438(#)]`
-/

namespace A137351.P1116693693202965928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A137351.P1116693693202965928

/-! ## A137351.P1557991147534667216

`filter[A031396(n+2), A005171(#)]`
-/

namespace A137351.P1557991147534667216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031396 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A137351.P1557991147534667216

/-! ## A137351.P2494244634650193884

`filter[A031396(n+2), A292438(#)]`
-/

namespace A137351.P2494244634650193884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031396 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A137351.P2494244634650193884

/-! ## A137351.P9656606834726633428

`∩[A002808(n+1), A003814(n+1)]`
-/

namespace A137351.P9656606834726633428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A137351.P9656606834726633428

/-! ## A137351.P11438679647132357078

`∩[A003814(n+1), A018252(n+1)]`
-/

namespace A137351.P11438679647132357078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A137351.P11438679647132357078

/-! ## A137351.P16744286838542050498

`∩[A002808(n+1), A031396(n+1)]`
-/

namespace A137351.P16744286838542050498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031396 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A137351.P16744286838542050498

/-! ## A137351.P4274791738240717673

`∩[A003814(n+1), A141468(n+1)]`
-/

namespace A137351.P4274791738240717673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A137351.P4274791738240717673

/-! ## A137351.P5552459103703274180

`∩[A003814(n+1), A171993(n+1)]`
-/

namespace A137351.P5552459103703274180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171993 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A137351.P5552459103703274180

/-! ## A137351.P13924736629247874338

`∩[A003814(n+1), A164098(n+1)]`
-/

namespace A137351.P13924736629247874338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164098 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A137351.P13924736629247874338

/-! ## A137351.P17942884592797737196

`∩[A003814(n+1), A257586(n+1)]`
-/

namespace A137351.P17942884592797737196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257586 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A137351.P17942884592797737196

/-! ## A137351.P16415160527138620594

`∩[A003814(n+1), A121893(n+1)]`
-/

namespace A137351.P16415160527138620594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121893 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A137351.P16415160527138620594

/-! ## A137351.P9687941888610351918

`∩[A031396(n+1), A121893(n+1)]`
-/

namespace A137351.P9687941888610351918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031396 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121893 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A137351.P9687941888610351918

/-! ## A137351.P10109903398457995345

`∩[A003814(n+1), A164276(n+1)]`
-/

namespace A137351.P10109903398457995345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164276 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A137351.P10109903398457995345

/-!
# A137352: Number of labeled graphs with at least one cycle in which every connected component has at most one cycle.

The programs for A137352, there is no canonical definition to state claims against.
-/

/-! ## A137352.P1975558009301596193

`A133686(n+3)-A001858(n+3)`
-/

namespace A137352.P1975558009301596193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133686 (n + 3) - A001858 (n + 3)

end

end A137352.P1975558009301596193

/-!
# A137353: Minimal number of edges in a (P_4,n)-edge stable graph.

The programs for A137353, there is no canonical definition to state claims against.
-/

/-! ## A137353.P5881995178274178195

`∑[log2(a(T(n-1,k)))]` with `a(0)=4, a(1)=2`
-/

namespace A137353.P5881995178274178195
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [4, 2] fun n f1 =>
  Real.logb 2 (f1 (SequenceMachineLib.roundAway (SequenceMachineLib.triUp f1 n)).toNat)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137353.P5881995178274178195

/-! ## A137353.P16134274860732652439

`∑[a(T(n-1,k))/2]` with `a(0)=4, a(1)=2`
-/

namespace A137353.P16134274860732652439
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [4, 2] fun n f1 =>
  f1 (SequenceMachineLib.roundAway (SequenceMachineLib.triUp f1 n)).toNat / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137353.P16134274860732652439

/-! ## A137353.P7388177006714572182

`comp[∑[n-char[3]]]+2`
-/

namespace A137353.P7388177006714572182
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A137353.P7388177006714572182

/-! ## A137353.P18223265772130303987

`∑[(a(T(n-1,k))*2)%3]` with `a(0)=4, a(1)=2`
-/

namespace A137353.P18223265772130303987
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 2] fun n f1 =>
  f1 (SequenceMachineLib.triUp f1 n) * 2 % 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137353.P18223265772130303987

/-! ## A137353.P8529017540896563421

`lt[1, n-T(n,k-1)]` with `a(0)=1, a(1)=-1, a(2)=0, a(3)=-1`
-/

namespace A137353.P8529017540896563421
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 0, -1] fun n f2 =>
  (n : ℤ) - SequenceMachineLib.triLeft f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A137353.P8529017540896563421

/-! ## A137353.P16913928499092860355

`∑[T(n-1,k-1)^T(n,k-1)]` with `a(0)=4, a(1)=2, a(2)=2, a(3)=1, a(4)=1, a(5)=2`
-/

namespace A137353.P16913928499092860355
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 2, 2, 1, 1, 2] fun n f1 =>
  SequenceMachineLib.triUpLeft f1 n ^ SequenceMachineLib.triLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137353.P16913928499092860355

/-! ## A137353.P11276091375623350220

`∑[floor(T(n-1,k-1)/(T(n-1,k)+T(n-1,k-1)))+1]` with `a(0)=4, a(1)=2`
-/

namespace A137353.P11276091375623350220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4, 2] fun n f1 =>
  ⌊((SequenceMachineLib.triUpLeft f1 n : ℤ) : ℚ) / (SequenceMachineLib.triUp f1 n + SequenceMachineLib.triUpLeft f1 n : ℚ)⌋ + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137353.P11276091375623350220

/-! ## A137353.P11295847413120109798

`∑[val(a(col(n+1)), 4)+1]` with `a(0)=4, a(1)=2`
-/

namespace A137353.P11295847413120109798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 2] fun n f1 =>
  SequenceMachineLib.valuation (f1 (SequenceMachineLib.triCol (n + 1))) 4 + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137353.P11295847413120109798

/-! ## A137353.P7886600827686244665

`record[ceil(sqrt(n+a(n-1)))+n]` with `a(0)=4, a(1)=2`
-/

namespace A137353.P7886600827686244665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4, 2] fun n f1 =>
  ⌈Real.sqrt ((n : ℤ) + f1 (n - 1) : ℝ)⌉ + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A137353.P7886600827686244665

/-! ## A137353.P15988781535858005307

`lt[T(n-1,k)%3, 1]` with `a(0)=7, a(1)=5, a(2)=3, a(3)=1, a(4)=-9, a(5)=9, a(6)=0, a(7)=1`
-/

namespace A137353.P15988781535858005307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [7, 5, 3, 1, -9, 9, 0, 1] fun n f1 =>
  Int.tmod (SequenceMachineLib.triUp f1 n) 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A137353.P15988781535858005307

/-!
# A137354: Lexicographically earliest subsequence of the perfect powers in A001597 such that first differences are an increasing sequence of primes.

The programs for A137354, there is no canonical definition to state claims against.
-/

/-! ## A137354.P17648615320829246878

`∑[A137355(n+1)]`
-/

namespace A137354.P17648615320829246878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137355 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137354.P17648615320829246878

/-! ## A137354.P12164924908589668866

`∑[record[A137355(A020986(n))]]`
-/

namespace A137354.P12164924908589668866
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137355 (A020986 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137354.P12164924908589668866

/-! ## A137354.P17445487544134241803

`∑[record[A137355(A028920(n))]]`
-/

namespace A137354.P17445487544134241803
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137355 (A028920 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137354.P17445487544134241803

/-! ## A137354.P11979517741543308637

`∑[record[A137355(A033930(n))]]`
-/

namespace A137354.P11979517741543308637
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137355 (A033930 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137354.P11979517741543308637

/-! ## A137354.P11676163128447834034

`∑[record[A137355(A051340(n))]]`
-/

namespace A137354.P11676163128447834034
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137355 (A051340 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137354.P11676163128447834034

/-!
# A137356: a(n) = Sum_{k <= n/2 } binomial(n-2k, 3k).

The programs for A137356, the canonical program `A137356.P13907592445562574206` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137356 has offset 0).

The definition of A137356 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A137356.P4239709022963166731

`ogf((1-2x+x^2)/(1-3x+3x^2-x^3-x^5))`
-/

namespace A137356.P4239709022963166731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 1] [1, -3, 3, -1, 0, -1] n

end

end A137356.P4239709022963166731

namespace A137356

/-- `ogf((1-2x+x^2)/(1-3x+3x^2-x^3-x^5))` -/
def P4239709022963166731.Spec : Prop :=
  ∀ n, P4239709022963166731.a n = A137356 n

/-- Found by the tactic `generating_function`. -/
theorem P4239709022963166731.correct : P4239709022963166731.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137356, Nat.add_sub_cancel, A137356.P4239709022963166731.a, A137356.P13907592445562574206.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A137356

/-! ## A137356.P13907592445562574206

`3*a(n-1)-3*a(n-2)+a(n-3)+a(n-5)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A137356

/-- `3*a(n-1)-3*a(n-2)+a(n-3)+a(n-5)` -/
def P13907592445562574206.Spec : Prop :=
  ∀ n, P13907592445562574206.a n = A137356 n

theorem P13907592445562574206.correct : P13907592445562574206.Spec := by
  intro n
  simp only [A137356]

end A137356

/-! ## A137356.P5188748880817134010

`A052920(3*n)`
-/

namespace A137356.P5188748880817134010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052920 (3 * n)

end

end A137356.P5188748880817134010

namespace A137356

/-- `A052920(3*n)` -/
def P5188748880817134010.Spec : Prop :=
  ∀ n, P5188748880817134010.a n = A137356 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5188748880817134010.correct : P5188748880817134010.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137356] [A137356.P5188748880817134010.a, A137356.P13907592445562574206.a] [A052920, A052920.P10176569915456252614.a]

end A137356

/-! ## A137356.P15741409030903257111

`A052920(A008486(n))+A000007(n)`
-/

namespace A137356.P15741409030903257111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052920 (A008486 n).toNat + A000007 n

end

end A137356.P15741409030903257111

namespace A137356

/-- `A052920(A008486(n))+A000007(n)` -/
def P15741409030903257111.Spec : Prop :=
  ∀ n, P15741409030903257111.a n = A137356 n

end A137356

/-! ## A137356.P11209281224744087739

`Δ[A137357(n)]`
-/

namespace A137356.P11209281224744087739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137357 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137356.P11209281224744087739

namespace A137356

/-- `Δ[A137357(n)]` -/
def P11209281224744087739.Spec : Prop :=
  ∀ n, P11209281224744087739.a n = A137356 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11209281224744087739.correct : P11209281224744087739.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137356] [A137356.P11209281224744087739.f1, A137356.P11209281224744087739.a, A137356.P13907592445562574206.a] [A137357, A137357.P17162928906693965951.a]

end A137356

/-! ## A137356.P18288387701471052345

`Δ[A052920(A016789(n))]`
-/

namespace A137356.P18288387701471052345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052920 (A016789 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137356.P18288387701471052345

namespace A137356

/-- `Δ[A052920(A016789(n))]` -/
def P18288387701471052345.Spec : Prop :=
  ∀ n, P18288387701471052345.a n = A137356 n

end A137356

/-! ## A137356.P10638162092334501748

`Δ[A052920(A016777(n)+1)]`
-/

namespace A137356.P10638162092334501748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052920 (A016777 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137356.P10638162092334501748

namespace A137356

/-- `Δ[A052920(A016777(n)+1)]` -/
def P10638162092334501748.Spec : Prop :=
  ∀ n, P10638162092334501748.a n = A137356 n

end A137356

/-! ## A137356.P8668295617811331944

`Δ[A052920(A103517(n)+n)]`
-/

namespace A137356.P8668295617811331944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052920 (A103517 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137356.P8668295617811331944

namespace A137356

/-- `Δ[A052920(A103517(n)+n)]` -/
def P8668295617811331944.Spec : Prop :=
  ∀ n, P8668295617811331944.a n = A137356 n

end A137356

/-! ## A137356.P8220055627539057105

`A137357(n+1)-A137357(n)`
-/

namespace A137356.P8220055627539057105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137357 (n + 1) - A137357 n

end

end A137356.P8220055627539057105

namespace A137356

/-- `A137357(n+1)-A137357(n)` -/
def P8220055627539057105.Spec : Prop :=
  ∀ n, P8220055627539057105.a n = A137356 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8220055627539057105.correct : P8220055627539057105.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137356] [A137356.P8220055627539057105.a, A137356.P13907592445562574206.a] [A137357, A137357.P17162928906693965951.a]

end A137356

/-! ## A137356.P3599322692615802999

`Δ[A052920(A008486(n+1)-1)]`
-/

namespace A137356.P3599322692615802999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052920 (A008486 (n + 1) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137356.P3599322692615802999

namespace A137356

/-- `Δ[A052920(A008486(n+1)-1)]` -/
def P3599322692615802999.Spec : Prop :=
  ∀ n, P3599322692615802999.a n = A137356 n

end A137356

/-! ## A137356.P13876046593085220258

`Δ[Δ[A137358(n)]]`
-/

namespace A137356.P13876046593085220258
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137358 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137356.P13876046593085220258

namespace A137356

/-- `Δ[Δ[A137358(n)]]` -/
def P13876046593085220258.Spec : Prop :=
  ∀ n, P13876046593085220258.a n = A137356 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13876046593085220258.correct : P13876046593085220258.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137356] [A137356.P13876046593085220258.f2, A137356.P13876046593085220258.f1, A137356.P13876046593085220258.a, A137356.P13907592445562574206.a] [A137358, A137358.P15206002493302714902.a]

end A137356

/-!
# A137357: a(n) = Sum_{k <= n/2} binomial(n-2k, 3k+1).

The programs for A137357, the canonical program `A137357.P17162928906693965951` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137357 has offset 0).

The definition of A137357 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A137357.P17162928906693965951

`ogf((x-x^2)/(1-3x+3x^2-x^3-x^5))`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A137357

/-- `ogf((x-x^2)/(1-3x+3x^2-x^3-x^5))` -/
def P17162928906693965951.Spec : Prop :=
  ∀ n, P17162928906693965951.a n = A137357 n

theorem P17162928906693965951.correct : P17162928906693965951.Spec := by
  intro n
  simp only [A137357]

end A137357

/-! ## A137357.P7614739847008094532

`A052920(2+3*n)`
-/

namespace A137357.P7614739847008094532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052920 (2 + 3 * n)

end

end A137357.P7614739847008094532

namespace A137357

/-- `A052920(2+3*n)` -/
def P7614739847008094532.Spec : Prop :=
  ∀ n, P7614739847008094532.a n = A137357 n

end A137357

/-! ## A137357.P2021845856309837605

`record[A052920(A152271(3*n))]`
-/

namespace A137357.P2021845856309837605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052920 (A152271 (3 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A137357.P2021845856309837605

namespace A137357

/-- `record[A052920(A152271(3*n))]` -/
def P2021845856309837605.Spec : Prop :=
  ∀ n, P2021845856309837605.a n = A137357 n

end A137357

/-! ## A137357.P17183303198909685946

`∑[A137356(n)]-A137356(n)`
-/

namespace A137357.P17183303198909685946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137356 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A137356 n

end

end A137357.P17183303198909685946

namespace A137357

/-- `∑[A137356(n)]-A137356(n)` -/
def P17183303198909685946.Spec : Prop :=
  ∀ n, P17183303198909685946.a n = A137357 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17183303198909685946.correct : P17183303198909685946.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137357] [A137357.P17183303198909685946.f1, A137357.P17183303198909685946.a, A137357.P17162928906693965951.a] [A137356, A137356.P13907592445562574206.a]

end A137357

/-! ## A137357.P8301721471152111371

`Δ[A137358(n)]`
-/

namespace A137357.P8301721471152111371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137358 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137357.P8301721471152111371

namespace A137357

/-- `Δ[A137358(n)]` -/
def P8301721471152111371.Spec : Prop :=
  ∀ n, P8301721471152111371.a n = A137357 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8301721471152111371.correct : P8301721471152111371.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137357, Nat.add_sub_cancel, A137357.P8301721471152111371.f1, A137357.P8301721471152111371.a, A137357.P17162928906693965951.a, A137358, A137358.P15206002493302714902.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, -1] [1, -3, 3, -1, 0, -1] [1] [1, -3, 3, -1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A137357

/-! ## A137357.P8363407947823085484

`A137358(n+1)-A137358(n)`
-/

namespace A137357.P8363407947823085484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137358 (n + 1) - A137358 n

end

end A137357.P8363407947823085484

namespace A137357

/-- `A137358(n+1)-A137358(n)` -/
def P8363407947823085484.Spec : Prop :=
  ∀ n, P8363407947823085484.a n = A137357 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8363407947823085484.correct : P8363407947823085484.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137357, Nat.add_sub_cancel, A137357.P8363407947823085484.a, A137357.P17162928906693965951.a, A137358, A137358.P15206002493302714902.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, -1] [1, -3, 3, -1, 0, -1] [1] [1, -3, 3, -1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A137357

/-! ## A137357.P17688781905962110744

`A137402(n+1)-A137356(n+2)`
-/

namespace A137357.P17688781905962110744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137402 (n + 1) - A137356 (n + 2)

end

end A137357.P17688781905962110744

namespace A137357

/-- `A137402(n+1)-A137356(n+2)` -/
def P17688781905962110744.Spec : Prop :=
  ∀ n, P17688781905962110744.a n = A137357 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17688781905962110744.correct : P17688781905962110744.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137357, Nat.add_sub_cancel, A137357.P17688781905962110744.a, A137357.P17162928906693965951.a, A137356, A137356.P13907592445562574206.a, A137402, A137402.P15989300082301088798.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, -1] [1, -3, 3, -1, 0, -1] [1] [1, -3, 3, -1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A137357

/-! ## A137357.P5419563966533977148

`Δ[Δ[A137356(n+2)]]`
-/

namespace A137357.P5419563966533977148
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137356 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137357.P5419563966533977148

namespace A137357

/-- `Δ[Δ[A137356(n+2)]]` -/
def P5419563966533977148.Spec : Prop :=
  ∀ n, P5419563966533977148.a n = A137357 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5419563966533977148.correct : P5419563966533977148.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137357, Nat.add_sub_cancel, A137357.P5419563966533977148.f2, A137357.P5419563966533977148.f1, A137357.P5419563966533977148.a, A137357.P17162928906693965951.a, A137356, A137356.P13907592445562574206.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, -1] [1, -3, 3, -1, 0, -1] [1] [1, -3, 3, -1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A137357

/-!
# A137358: a(n) = Sum_{k <= n/2} binomial(n-2k, 3k+2).

The programs for A137358, the canonical program `A137358.P15206002493302714902` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137358 has offset 0).

The definition of A137358 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A137358.P7194643566453497763

`ogf(x^2/(1-3x+3x^2-x^3-x^5))`
-/

namespace A137358.P7194643566453497763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1] [1, -3, 3, -1, 0, -1] n

end

end A137358.P7194643566453497763

namespace A137358

/-- `ogf(x^2/(1-3x+3x^2-x^3-x^5))` -/
def P7194643566453497763.Spec : Prop :=
  ∀ n, P7194643566453497763.a n = A137358 n

/-- Found by the tactic `generating_function`. -/
theorem P7194643566453497763.correct : P7194643566453497763.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137358, Nat.add_sub_cancel, A137358.P7194643566453497763.a, A137358.P15206002493302714902.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A137358

/-! ## A137358.P15206002493302714902

`3*a(n-1)-3*a(n-2)+a(n-3)+a(n-5)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=3, a(4)=6`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A137358

/-- `3*a(n-1)-3*a(n-2)+a(n-3)+a(n-5)` -/
def P15206002493302714902.Spec : Prop :=
  ∀ n, P15206002493302714902.a n = A137358 n

theorem P15206002493302714902.correct : P15206002493302714902.Spec := by
  intro n
  simp only [A137358]

end A137358

/-! ## A137358.P12466741993653086040

`A052920(3*n+4)`
-/

namespace A137358.P12466741993653086040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052920 (3 * n + 4)

end

end A137358.P12466741993653086040

namespace A137358

/-- `A052920(3*n+4)` -/
def P12466741993653086040.Spec : Prop :=
  ∀ n, P12466741993653086040.a n = A137358 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P12466741993653086040.correct : P12466741993653086040.Spec := by
  sequence_tactic Tactics.window7_closers_references [A137358] [A137358.P12466741993653086040.a, A137358.P15206002493302714902.a] [A052920, A052920.P10176569915456252614.a]

end A137358

/-! ## A137358.P737567990394993079

`A137357(n-1)+a(n-1)` with `a(0)=0`
-/

namespace A137358.P737567990394993079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A137357 (n - 1) + a (n - 1)

end

end A137358.P737567990394993079

namespace A137358

/-- `A137357(n-1)+a(n-1)` -/
def P737567990394993079.Spec : Prop :=
  ∀ n, P737567990394993079.a n = A137358 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P737567990394993079.correct : P737567990394993079.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137358] [A137358.P737567990394993079.a, A137358.P15206002493302714902.a] [A137357, A137357.P17162928906693965951.a]

end A137358

/-! ## A137358.P16206907292097046477

`Δ[A137356(n+2)]`
-/

namespace A137358.P16206907292097046477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137356 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137358.P16206907292097046477

namespace A137358

/-- `Δ[A137356(n+2)]` -/
def P16206907292097046477.Spec : Prop :=
  ∀ n, P16206907292097046477.a n = A137358 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16206907292097046477.correct : P16206907292097046477.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137358] [A137358.P16206907292097046477.f1, A137358.P16206907292097046477.a, A137358.P15206002493302714902.a] [A137356, A137356.P13907592445562574206.a]

end A137358

/-! ## A137358.P12077357886737808723

`Δ[A052920(A008486(n+2))]`
-/

namespace A137358.P12077357886737808723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052920 (A008486 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137358.P12077357886737808723

namespace A137358

/-- `Δ[A052920(A008486(n+2))]` -/
def P12077357886737808723.Spec : Prop :=
  ∀ n, P12077357886737808723.a n = A137358 n

end A137358

/-! ## A137358.P14942703928803037492

`A137356(n+3)-A137356(n+2)`
-/

namespace A137358.P14942703928803037492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137356 (n + 3) - A137356 (n + 2)

end

end A137358.P14942703928803037492

namespace A137358

/-- `A137356(n+3)-A137356(n+2)` -/
def P14942703928803037492.Spec : Prop :=
  ∀ n, P14942703928803037492.a n = A137358 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14942703928803037492.correct : P14942703928803037492.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137358] [A137358.P14942703928803037492.a, A137358.P15206002493302714902.a] [A137356, A137356.P13907592445562574206.a]

end A137358

/-! ## A137358.P6398978218707026113

`Δ[Δ[A137357(n+2)]]`
-/

namespace A137358.P6398978218707026113
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137357 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137358.P6398978218707026113

namespace A137358

/-- `Δ[Δ[A137357(n+2)]]` -/
def P6398978218707026113.Spec : Prop :=
  ∀ n, P6398978218707026113.a n = A137358 n

end A137358

/-!
# A137359: a(n) = Sum_{k <= n/2 } k*binomial(n-2k, 3k).

The programs for A137359, the canonical program `A137359.P6562985638298494883` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137359 has offset 0).

The definition of A137359 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A137359.P6562985638298494883

`ogf((x^5-2x^6+x^7)/(1-6x+15x^2-20x^3+15x^4-8x^5+7x^6-6x^7+2x^8+x^10))`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A137359

/-- `ogf((x^5-2x^6+x^7)/(1-6x+15x^2-20x^3+15x^4-8x^5+7x^6-6x^7+2x^8+x^10))` -/
def P6562985638298494883.Spec : Prop :=
  ∀ n, P6562985638298494883.a n = A137359 n

theorem P6562985638298494883.correct : P6562985638298494883.Spec := by
  intro n
  simp only [A137359]

end A137359

/-! ## A137359.P7651332400994114486

`Δ[A137360(n)]`
-/

namespace A137359.P7651332400994114486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137360 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137359.P7651332400994114486

namespace A137359

/-- `Δ[A137360(n)]` -/
def P7651332400994114486.Spec : Prop :=
  ∀ n, P7651332400994114486.a n = A137359 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7651332400994114486.correct : P7651332400994114486.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137359, Nat.add_sub_cancel, A137359.P7651332400994114486.f1, A137359.P7651332400994114486.a, A137359.P6562985638298494883.a, A137360, A137360.P14095552749923948549.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 10 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [0, 0, 0, 0, 0, 1, -2, 1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] [1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [0, 0, 0, 0, 0, 0, 1, -1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] [1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [0, 0, 0, 0, 0, 0, 1, -1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] [1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A137359

/-! ## A137359.P6829198453475870478

`A137360(n+1)-A137360(n)`
-/

namespace A137359.P6829198453475870478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137360 (n + 1) - A137360 n

end

end A137359.P6829198453475870478

namespace A137359

/-- `A137360(n+1)-A137360(n)` -/
def P6829198453475870478.Spec : Prop :=
  ∀ n, P6829198453475870478.a n = A137359 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6829198453475870478.correct : P6829198453475870478.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137359, Nat.add_sub_cancel, A137359.P6829198453475870478.a, A137359.P6562985638298494883.a, A137360, A137360.P14095552749923948549.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 10 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [0, 0, 0, 0, 0, 1, -2, 1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] [1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [0, 0, 0, 0, 0, 0, 1, -1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] [1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [0, 0, 0, 0, 0, 0, 1, -1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] [1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A137359

/-! ## A137359.P10483746355673921491

`Δ[Δ[A137361(n)]]`
-/

namespace A137359.P10483746355673921491
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137361 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137359.P10483746355673921491

namespace A137359

/-- `Δ[Δ[A137361(n)]]` -/
def P10483746355673921491.Spec : Prop :=
  ∀ n, P10483746355673921491.a n = A137359 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10483746355673921491.correct : P10483746355673921491.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137359, Nat.add_sub_cancel, A137359.P10483746355673921491.f2, A137359.P10483746355673921491.f1, A137359.P10483746355673921491.a, A137359.P6562985638298494883.a, A137361, A137361.P3751969065780732628.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 10 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [0, 0, 0, 0, 0, 1, -2, 1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] [1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [0, 0, 0, 0, 0, 0, 0, 1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] [1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [0, 0, 0, 0, 0, 0, 0, 1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] [1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [0, 0, 0, 0, 0, 0, 0, 1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] [1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A137359

/-! ## A137359.P17330828486325820121

`∑{e}[A257273(n), A134987(#)]`
-/

namespace A137359.P17330828486325820121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257273 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A134987 (Nat.factorization (f1 n).natAbs p)

end

end A137359.P17330828486325820121

namespace A137359

/-- `∑{e}[A257273(n), A134987(#)]` -/
def P17330828486325820121.Spec : Prop :=
  ∀ n, P17330828486325820121.a n = A137359 n

end A137359

/-!
# A137360: a(n) = Sum_{k <= n/2 } k*binomial(n-2k, 3k+1).

The programs for A137360, the canonical program `A137360.P14095552749923948549` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137360 has offset 0).

The definition of A137360 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A137360.P14095552749923948549

`ogf((x^6-x^7)/(1-6x+15x^2-20x^3+15x^4-8x^5+7x^6-6x^7+2x^8+x^10))`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A137360

/-- `ogf((x^6-x^7)/(1-6x+15x^2-20x^3+15x^4-8x^5+7x^6-6x^7+2x^8+x^10))` -/
def P14095552749923948549.Spec : Prop :=
  ∀ n, P14095552749923948549.a n = A137360 n

theorem P14095552749923948549.correct : P14095552749923948549.Spec := by
  intro n
  simp only [A137360]

end A137360

/-! ## A137360.P11751471554343069725

`∑[A137359(abs(1-n))]`
-/

namespace A137360.P11751471554343069725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137359 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137360.P11751471554343069725

namespace A137360

/-- `∑[A137359(abs(1-n))]` -/
def P11751471554343069725.Spec : Prop :=
  ∀ n, P11751471554343069725.a n = A137360 n

end A137360

/-! ## A137360.P1873486597271484191

`Δ[A137361(n)]`
-/

namespace A137360.P1873486597271484191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137361 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137360.P1873486597271484191

namespace A137360

/-- `Δ[A137361(n)]` -/
def P1873486597271484191.Spec : Prop :=
  ∀ n, P1873486597271484191.a n = A137360 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1873486597271484191.correct : P1873486597271484191.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137360, Nat.add_sub_cancel, A137360.P1873486597271484191.f1, A137360.P1873486597271484191.a, A137360.P14095552749923948549.a, A137361, A137361.P3751969065780732628.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 10 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [0, 0, 0, 0, 0, 0, 1, -1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] [1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [0, 0, 0, 0, 0, 0, 0, 1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] [1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [0, 0, 0, 0, 0, 0, 0, 1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] [1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A137360

/-! ## A137360.P15055970915971599503

`∑[A137359(n)]-A137359(n)`
-/

namespace A137360.P15055970915971599503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137359 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A137359 n

end

end A137360.P15055970915971599503

namespace A137360

/-- `∑[A137359(n)]-A137359(n)` -/
def P15055970915971599503.Spec : Prop :=
  ∀ n, P15055970915971599503.a n = A137360 n

end A137360

/-! ## A137360.P10535359877724736983

`A137361(n+1)-A137361(n)`
-/

namespace A137360.P10535359877724736983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137361 (n + 1) - A137361 n

end

end A137360.P10535359877724736983

namespace A137360

/-- `A137361(n+1)-A137361(n)` -/
def P10535359877724736983.Spec : Prop :=
  ∀ n, P10535359877724736983.a n = A137360 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10535359877724736983.correct : P10535359877724736983.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137360, Nat.add_sub_cancel, A137360.P10535359877724736983.a, A137360.P14095552749923948549.a, A137361, A137361.P3751969065780732628.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 10 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [0, 0, 0, 0, 0, 0, 1, -1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] [1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [0, 0, 0, 0, 0, 0, 0, 1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] [1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [0, 0, 0, 0, 0, 0, 0, 1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] [1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A137360

/-! ## A137360.P12255840538880461817

`Δ[Δ[A137359(n+2)]]-A137357(n)`
-/

namespace A137360.P12255840538880461817
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137359 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A137357 n

end

end A137360.P12255840538880461817

namespace A137360

/-- `Δ[Δ[A137359(n+2)]]-A137357(n)` -/
def P12255840538880461817.Spec : Prop :=
  ∀ n, P12255840538880461817.a n = A137360 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12255840538880461817.correct : P12255840538880461817.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137360, Nat.add_sub_cancel, A137360.P12255840538880461817.f2, A137360.P12255840538880461817.f1, A137360.P12255840538880461817.a, A137360.P14095552749923948549.a, A137357, A137357.P17162928906693965951.a, A137359, A137359.P6562985638298494883.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 10 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [0, 0, 0, 0, 0, 0, 1, -1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] [1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 14) [0, 0, 0, 0, 0, 1, -2, 1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] [1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 14 - 1 = m + 13 by omega, show m + 14 - 2 = m + 12 by omega, show m + 14 - 3 = m + 11 by omega, show m + 14 - 4 = m + 10 by omega, show m + 14 - 5 = m + 9 by omega, show m + 14 - 6 = m + 8 by omega, show m + 14 - 7 = m + 7 by omega, show m + 14 - 8 = m + 6 by omega, show m + 14 - 9 = m + 5 by omega, show m + 14 - 10 = m + 4 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [0, 0, 0, 0, 0, 1, -2, 1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] [1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [0, 0, 0, 0, 0, 1, -2, 1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] [1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [0, 1, -1] [1, -3, 3, -1, 0, -1] [1, -3, 3, -1, 0, -1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A137360

/-! ## A137360.P18209763755717578364

`Δ[Δ[A137359(n+2)]-A137358(n)]`
-/

namespace A137360.P18209763755717578364
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137359 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A137358 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137360.P18209763755717578364

namespace A137360

/-- `Δ[Δ[A137359(n+2)]-A137358(n)]` -/
def P18209763755717578364.Spec : Prop :=
  ∀ n, P18209763755717578364.a n = A137360 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18209763755717578364.correct : P18209763755717578364.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137360, Nat.add_sub_cancel, A137360.P18209763755717578364.f2, A137360.P18209763755717578364.f1, A137360.P18209763755717578364.a, A137360.P14095552749923948549.a, A137358, A137358.P15206002493302714902.a, A137359, A137359.P6562985638298494883.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 10 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [0, 0, 0, 0, 0, 0, 1, -1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] [1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 14) [0, 0, 0, 0, 0, 1, -2, 1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] [1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 14 - 1 = m + 13 by omega, show m + 14 - 2 = m + 12 by omega, show m + 14 - 3 = m + 11 by omega, show m + 14 - 4 = m + 10 by omega, show m + 14 - 5 = m + 9 by omega, show m + 14 - 6 = m + 8 by omega, show m + 14 - 7 = m + 7 by omega, show m + 14 - 8 = m + 6 by omega, show m + 14 - 9 = m + 5 by omega, show m + 14 - 10 = m + 4 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [0, 0, 0, 0, 0, 1, -2, 1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] [1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [0, 0, 0, 0, 0, 1, -2, 1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] [1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, show m + 11 - 1 = m + 10 by omega, show m + 10 < m + 11 by omega, show m + 11 - 2 = m + 9 by omega, show m + 9 < m + 11 by omega, show m + 11 - 3 = m + 8 by omega, show m + 8 < m + 11 by omega, show m + 11 - 5 = m + 6 by omega, show m + 6 < m + 11 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A137360

/-!
# A137361: a(n) = Sum_{k=0..n/2} k*binomial(n-2*k, 3*k+2).

The programs for A137361, the canonical program `A137361.P3751969065780732628` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137361 has offset 0).

The definition of A137361 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A137361.P3751969065780732628

`ogf(x^7/(1-6x+15x^2-20x^3+15x^4-8x^5+7x^6-6x^7+2x^8+x^10))`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A137361

/-- `ogf(x^7/(1-6x+15x^2-20x^3+15x^4-8x^5+7x^6-6x^7+2x^8+x^10))` -/
def P3751969065780732628.Spec : Prop :=
  ∀ n, P3751969065780732628.a n = A137361 n

theorem P3751969065780732628.correct : P3751969065780732628.Spec := by
  intro n
  simp only [A137361]

end A137361

/-! ## A137361.P8518224171179196285

`∑[A137360(abs(1-n))]`
-/

namespace A137361.P8518224171179196285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137360 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137361.P8518224171179196285

namespace A137361

/-- `∑[A137360(abs(1-n))]` -/
def P8518224171179196285.Spec : Prop :=
  ∀ n, P8518224171179196285.a n = A137361 n

end A137361

/-! ## A137361.P6209657412029848182

`∑[∑[A137359(abs(2-n))]]`
-/

namespace A137361.P6209657412029848182
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137359 |2 - (n : ℤ)|.toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137361.P6209657412029848182

namespace A137361

/-- `∑[∑[A137359(abs(2-n))]]` -/
def P6209657412029848182.Spec : Prop :=
  ∀ n, P6209657412029848182.a n = A137361 n

end A137361

/-! ## A137361.P12508355930573506076

`A137360(n-1)+a(n-1)` with `a(0)=0`
-/

namespace A137361.P12508355930573506076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A137360 (n - 1) + a (n - 1)

end

end A137361.P12508355930573506076

namespace A137361

/-- `A137360(n-1)+a(n-1)` -/
def P12508355930573506076.Spec : Prop :=
  ∀ n, P12508355930573506076.a n = A137361 n

end A137361

/-! ## A137361.P8278628270403730239

`∑[A137360(n)]-A137360(n)`
-/

namespace A137361.P8278628270403730239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137360 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A137360 n

end

end A137361.P8278628270403730239

namespace A137361

/-- `∑[A137360(n)]-A137360(n)` -/
def P8278628270403730239.Spec : Prop :=
  ∀ n, P8278628270403730239.a n = A137361 n

end A137361

/-! ## A137361.P2232341238128024149

`Δ[A137359(n+2)]-A137358(n)`
-/

namespace A137361.P2232341238128024149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137359 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A137358 n

end

end A137361.P2232341238128024149

namespace A137361

/-- `Δ[A137359(n+2)]-A137358(n)` -/
def P2232341238128024149.Spec : Prop :=
  ∀ n, P2232341238128024149.a n = A137361 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2232341238128024149.correct : P2232341238128024149.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137361, Nat.add_sub_cancel, A137361.P2232341238128024149.f1, A137361.P2232341238128024149.a, A137361.P3751969065780732628.a, A137358, A137358.P15206002493302714902.a, A137359, A137359.P6562985638298494883.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 10 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [0, 0, 0, 0, 0, 0, 0, 1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] [1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [0, 0, 0, 0, 0, 1, -2, 1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] [1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [0, 0, 0, 0, 0, 1, -2, 1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] [1] [1, -6, 15, -20, 15, -8, 7, -6, 2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A137361

/-!
# A137362: Positions at which the truncated square root of triangular numbers is unique.

The programs for A137362, the canonical program `A137362.P376097695919881041` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137362 has offset 1).

The definition of A137362 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A137362.P376097695919881041

`2*(round(sqrt(∑[n+1]))+1)+n`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A137362

/-- `2*(round(sqrt(∑[n+1]))+1)+n` -/
def P376097695919881041.Spec : Prop :=
  ∀ n, P376097695919881041.a n = A137362 (n + 1)

theorem P376097695919881041.correct : P376097695919881041.Spec := by
  intro n
  simp only [A137362, Nat.add_sub_cancel]

end A137362

/-! ## A137362.P13309349784456710473

`∩[A022846(n+1)+1, A022846(n)]`
-/

namespace A137362.P13309349784456710473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022846 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022846 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A137362.P13309349784456710473

namespace A137362

/-- `∩[A022846(n+1)+1, A022846(n)]` -/
def P13309349784456710473.Spec : Prop :=
  ∀ n, (P13309349784456710473.a n : ℤ) = A137362 (n + 1)

end A137362

/-! ## A137362.P13040770609215347536

`A022846(A003152(2*n+3)-A186221(n+1))`
-/

namespace A137362.P13040770609215347536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022846 (A003152 (2 * n + 3) - A186221 (n + 1)).toNat

end

end A137362.P13040770609215347536

namespace A137362

/-- `A022846(A003152(2*n+3)-A186221(n+1))` -/
def P13040770609215347536.Spec : Prop :=
  ∀ n, P13040770609215347536.a n = A137362 (n + 1)

end A137362

/-! ## A137362.P14997178612841870623

`∩[A022846(n), A065475(A022846(n+2))]`
-/

namespace A137362.P14997178612841870623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022846 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (A022846 (n + 2)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A137362.P14997178612841870623

namespace A137362

/-- `∩[A022846(n), A065475(A022846(n+2))]` -/
def P14997178612841870623.Spec : Prop :=
  ∀ n, (P14997178612841870623.a n : ℤ) = A137362 (n + 1)

end A137362

/-! ## A137362.P2611352411388950195

`A136119(A369422(A353592(A184119(n+2))))`
-/

namespace A137362.P2611352411388950195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136119 (A369422 (A353592 (A184119 (n + 2)).toNat).toNat).toNat

end

end A137362.P2611352411388950195

namespace A137362

/-- `A136119(A369422(A353592(A184119(n+2))))` -/
def P2611352411388950195.Spec : Prop :=
  ∀ n, P2611352411388950195.a n = A137362 (n + 1)

end A137362

/-!
# A137364: Prime numbers n such that n = p1^2 + p2^2 + p3^2, a sum of squares of 3 distinct prime numbers.

The programs for A137364, there is no canonical definition to state claims against.
-/

/-! ## A137364.P11453157262817172508

`A182479(∑[char[A359893(n+1)]])`
-/

namespace A137364.P11453157262817172508
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359893 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182479 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A137364.P11453157262817172508

/-!
# A137365: Prime numbers n such that n = p1^3 + p2^3 + p3^3, a sum of cubes of 3 distinct prime numbers.

The programs for A137365, there is no canonical definition to state claims against.
-/

/-! ## A137365.P6070832409168859076

`∩[A007490(n+1), A138853(n+1)]`
-/

namespace A137365.P6070832409168859076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007490 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138853 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A137365.P6070832409168859076

/-! ## A137365.P1032724592886012524

`∩[A007490(n+1), A138854(n+1)]`
-/

namespace A137365.P1032724592886012524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007490 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138854 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A137365.P1032724592886012524

/-! ## A137365.P7322879237311462738

`p?[A138853(n+1)]`
-/

namespace A137365.P7322879237311462738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138853 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A137365.P7322879237311462738

/-! ## A137365.P17935728175625820028

`p?[A138854(n+1)]`
-/

namespace A137365.P17935728175625820028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138854 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A137365.P17935728175625820028

/-! ## A137365.P5409172995462999784

`p?[A138853(-xor(n, -1))-A000007(n)]`
-/

namespace A137365.P5409172995462999784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138853 (-Int.xor (n : ℤ) (-1)).toNat - A000007 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A137365.P5409172995462999784

/-! ## A137365.P15510333263619411401

`p?[A138853(-xor(n, -1))-A000038(n)]`
-/

namespace A137365.P15510333263619411401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138853 (-Int.xor (n : ℤ) (-1)).toNat - A000038 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A137365.P15510333263619411401

/-! ## A137365.P1633789658837584420

`p?[A057427(n)*A138853(-xor(n, -1))]`
-/

namespace A137365.P1633789658837584420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A138853 (-Int.xor (n : ℤ) (-1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A137365.P1633789658837584420

/-! ## A137365.P3861848617526674954

`∩[A122723(n+1), A138853(n+1)]`
-/

namespace A137365.P3861848617526674954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138853 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A137365.P3861848617526674954

/-! ## A137365.P3663702247841876402

`∩[A122723(n+1), A138854(n+1)]`
-/

namespace A137365.P3663702247841876402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138854 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A137365.P3663702247841876402

/-! ## A137365.P14674831417869171022

`filter[A138853(n+1), A324290(#)]`
-/

namespace A137365.P14674831417869171022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138853 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A324290 (f1 j).toNat = 1) n)

end

end A137365.P14674831417869171022

/-!
# A137367: Subset of A037165 (p(n)*p(n+1)-p(n)-p(n+1)) for twin primes.

The programs for A137367, the canonical program `A137367.P9315581082478897296` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137367 has offset 1).

The definition of A137367 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A137367.P9315581082478897296

`p?[p?[2*n+1]-2]²-2`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A137367

/-- `p?[p?[2*n+1]-2]²-2` -/
def P9315581082478897296.Spec : Prop :=
  ∀ n, P9315581082478897296.a n = A137367 (n + 1)

theorem P9315581082478897296.correct : P9315581082478897296.Spec := by
  intro n
  simp only [A137367, Nat.add_sub_cancel]

end A137367

/-! ## A137367.P12408328796140608647

`A108570(1+n)-2`
-/

namespace A137367.P12408328796140608647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108570 (1 + n) - 2

end

end A137367.P12408328796140608647

namespace A137367

/-- `A108570(1+n)-2` -/
def P12408328796140608647.Spec : Prop :=
  ∀ n, P12408328796140608647.a n = A137367 (n + 1)

end A137367

/-! ## A137367.P14221488799060997626

`A001359(1+n)²-2`
-/

namespace A137367.P14221488799060997626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (1 + n) ^ 2 - 2

end

end A137367.P14221488799060997626

namespace A137367

/-- `A001359(1+n)²-2` -/
def P14221488799060997626.Spec : Prop :=
  ∀ n, P14221488799060997626.a n = A137367 (n + 1)

end A137367

/-! ## A137367.P10490129485689659852

`A124588(2+n)²-2`
-/

namespace A137367.P10490129485689659852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124588 (2 + n) ^ 2 - 2

end

end A137367.P10490129485689659852

namespace A137367

/-- `A124588(2+n)²-2` -/
def P10490129485689659852.Spec : Prop :=
  ∀ n, P10490129485689659852.a n = A137367 (n + 1)

end A137367

/-! ## A137367.P17760015727573690750

`A181747(2+n)²-2`
-/

namespace A137367.P17760015727573690750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181747 (2 + n) ^ 2 - 2

end

end A137367.P17760015727573690750

namespace A137367

/-- `A181747(2+n)²-2` -/
def P17760015727573690750.Spec : Prop :=
  ∀ n, P17760015727573690750.a n = A137367 (n + 1)

end A137367

/-! ## A137367.P14628502519464812745

`4*A117849(n+1)-1`
-/

namespace A137367.P14628502519464812745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A117849 (n + 1) - 1

end

end A137367.P14628502519464812745

namespace A137367

/-- `4*A117849(n+1)-1` -/
def P14628502519464812745.Spec : Prop :=
  ∀ n, P14628502519464812745.a n = A137367 (n + 1)

end A137367

/-! ## A137367.P17125634006270245751

`p?[A001838(n+1)]²-2`
-/

namespace A137367.P17125634006270245751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001838 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2 - 2

end

end A137367.P17125634006270245751

namespace A137367

/-- `p?[A001838(n+1)]²-2` -/
def P17125634006270245751.Spec : Prop :=
  ∀ n, P17125634006270245751.a n = A137367 (n + 1)

end A137367

/-! ## A137367.P16058097655343497926

`p?[A040976(n+1)]²-2`
-/

namespace A137367.P16058097655343497926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2 - 2

end

end A137367.P16058097655343497926

namespace A137367

/-- `p?[A040976(n+1)]²-2` -/
def P16058097655343497926.Spec : Prop :=
  ∀ n, P16058097655343497926.a n = A137367 (n + 1)

end A137367

/-! ## A137367.P13758122393179843668

`p?[A054799(n+1)]²-2`
-/

namespace A137367.P13758122393179843668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054799 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2 - 2

end

end A137367.P13758122393179843668

namespace A137367

/-- `p?[A054799(n+1)]²-2` -/
def P13758122393179843668.Spec : Prop :=
  ∀ n, P13758122393179843668.a n = A137367 (n + 1)

end A137367

/-! ## A137367.P16708738085432258888

`p?[A063693(n+1)]²-2`
-/

namespace A137367.P16708738085432258888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063693 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2 - 2

end

end A137367.P16708738085432258888

namespace A137367

/-- `p?[A063693(n+1)]²-2` -/
def P16708738085432258888.Spec : Prop :=
  ∀ n, P16708738085432258888.a n = A137367 (n + 1)

end A137367

/-! ## A137367.P2249122810312063485

`p?[A063700(n+1)]²-2`
-/

namespace A137367.P2249122810312063485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063700 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2 - 2

end

end A137367.P2249122810312063485

namespace A137367

/-- `p?[A063700(n+1)]²-2` -/
def P2249122810312063485.Spec : Prop :=
  ∀ n, P2249122810312063485.a n = A137367 (n + 1)

end A137367

/-! ## A137367.P6350565206380899615

`p?[A065873(n+1)]²-2`
-/

namespace A137367.P6350565206380899615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065873 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2 - 2

end

end A137367.P6350565206380899615

namespace A137367

/-- `p?[A065873(n+1)]²-2` -/
def P6350565206380899615.Spec : Prop :=
  ∀ n, P6350565206380899615.a n = A137367 (n + 1)

end A137367

/-! ## A137367.P15687548031470405173

`p?[A066147(n+1)]²-2`
-/

namespace A137367.P15687548031470405173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066147 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2 - 2

end

end A137367.P15687548031470405173

namespace A137367

/-- `p?[A066147(n+1)]²-2` -/
def P15687548031470405173.Spec : Prop :=
  ∀ n, P15687548031470405173.a n = A137367 (n + 1)

end A137367

/-! ## A137367.P1443674280752644341

`p?[A066692(n+1)]²-2`
-/

namespace A137367.P1443674280752644341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066692 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2 - 2

end

end A137367.P1443674280752644341

namespace A137367

/-- `p?[A066692(n+1)]²-2` -/
def P1443674280752644341.Spec : Prop :=
  ∀ n, P1443674280752644341.a n = A137367 (n + 1)

end A137367

/-! ## A137367.P11445011649573497024

`p?[A067532(n+1)]²-2`
-/

namespace A137367.P11445011649573497024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067532 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2 - 2

end

end A137367.P11445011649573497024

namespace A137367

/-- `p?[A067532(n+1)]²-2` -/
def P11445011649573497024.Spec : Prop :=
  ∀ n, P11445011649573497024.a n = A137367 (n + 1)

end A137367

/-! ## A137367.P3436697429658679864

`p?[A069233(n+1)]²-2`
-/

namespace A137367.P3436697429658679864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069233 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2 - 2

end

end A137367.P3436697429658679864

namespace A137367

/-- `p?[A069233(n+1)]²-2` -/
def P3436697429658679864.Spec : Prop :=
  ∀ n, P3436697429658679864.a n = A137367 (n + 1)

end A137367

/-! ## A137367.P17670389504614460609

`p?[A072282(n+1)]²-2`
-/

namespace A137367.P17670389504614460609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072282 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2 - 2

end

end A137367.P17670389504614460609

namespace A137367

/-- `p?[A072282(n+1)]²-2` -/
def P17670389504614460609.Spec : Prop :=
  ∀ n, P17670389504614460609.a n = A137367 (n + 1)

end A137367

/-! ## A137367.P17982940662565339595

`p?[A280590(n+1)]²-2`
-/

namespace A137367.P17982940662565339595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280590 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2 - 2

end

end A137367.P17982940662565339595

namespace A137367

/-- `p?[A280590(n+1)]²-2` -/
def P17982940662565339595.Spec : Prop :=
  ∀ n, P17982940662565339595.a n = A137367 (n + 1)

end A137367

/-! ## A137367.P4079165866960488264

`p?[A078444(n+2)]²-2`
-/

namespace A137367.P4079165866960488264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078444 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2 - 2

end

end A137367.P4079165866960488264

namespace A137367

/-- `p?[A078444(n+2)]²-2` -/
def P4079165866960488264.Spec : Prop :=
  ∀ n, P4079165866960488264.a n = A137367 (n + 1)

end A137367

/-! ## A137367.P13695000725534011804

`p?[A157049(n+2)]²-2`
-/

namespace A137367.P13695000725534011804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157049 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2 - 2

end

end A137367.P13695000725534011804

namespace A137367

/-- `p?[A157049(n+2)]²-2` -/
def P13695000725534011804.Spec : Prop :=
  ∀ n, P13695000725534011804.a n = A137367 (n + 1)

end A137367

/-!
# A137368: a(n) = least m such that sum of m reciprocal primes starting with n-th prime is >1.

The programs for A137368, there is no canonical definition to state claims against.
-/

/-! ## A137368.P3292801910031312247

`1+A327600(n+1)`
-/

namespace A137368.P3292801910031312247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A327600 (n + 1)

end

end A137368.P3292801910031312247

/-! ## A137368.P12686781917365159495

`A092325(n+1)-n`
-/

namespace A137368.P12686781917365159495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092325 (n + 1) - (n : ℤ)

end

end A137368.P12686781917365159495

/-! ## A137368.P9551475382983339112

`A001478(n+1)+A092325(n+1)+1`
-/

namespace A137368.P9551475382983339112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001478 (n + 1) + (A092325 (n + 1) + 1)

end

end A137368.P9551475382983339112

/-! ## A137368.P15689606615151042237

`A092325(n+1)+A024000(n+2)+1`
-/

namespace A137368.P15689606615151042237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092325 (n + 1) + A024000 (n + 2) + 1

end

end A137368.P15689606615151042237

/-! ## A137368.P3421089629555908442

`A020725(A327600(n+1))`
-/

namespace A137368.P3421089629555908442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A327600 (n + 1)).toNat

end

end A137368.P3421089629555908442

/-!
# A137370: Triangle: signed version of A055134.

The programs for A137370, there is no canonical definition to state claims against.
-/

/-! ## A137370.P15499250644272141733

`(and(2, comp[∑[n]]+n)-1)*A055134(n)`
-/

namespace A137370.P15499250644272141733
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.land 2 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n) : ℤ) - 1) * A055134 n

end

end A137370.P15499250644272141733

/-! ## A137370.P4639856521919941972

`A055134(n)*A097807(n)`
-/

namespace A137370.P4639856521919941972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055134 n * A097807 n

end

end A137370.P4639856521919941972

/-! ## A137370.P15295461867712374118

`A055134(abs(1-n)+1)/A097807(n)`
-/

namespace A137370.P15295461867712374118
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055134 (|1 - (n : ℤ)| + 1).toNat : ℚ) / (A097807 n : ℚ)

end

end A137370.P15295461867712374118

/-! ## A137370.P3451273543937942811

`(1-row(n))^A025581(n)*A007318(n)`
-/

namespace A137370.P3451273543937942811
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 - (SequenceMachineLib.triRow n : ℤ) : ℚ) ^ (A025581 n : ℤ) * (A007318 n : ℚ)

end

end A137370.P3451273543937942811

/-! ## A137370.P8918985630069589524

`A015643(A025581(n))*A055134(n)`
-/

namespace A137370.P8918985630069589524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015643 (A025581 n).toNat * A055134 n

end

end A137370.P8918985630069589524

/-! ## A137370.P10512068723797951267

`A033999(A054238(n))*A055134(n)`
-/

namespace A137370.P10512068723797951267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A054238 n).toNat * A055134 n

end

end A137370.P10512068723797951267

/-! ## A137370.P8938811737275183763

`A009531(A099375(n))*A055134(n)`
-/

namespace A137370.P8938811737275183763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009531 (A099375 n).toNat * A055134 n

end

end A137370.P8938811737275183763

/-! ## A137370.P4841699276682634536

`A055134(n)*A080891(A130321(n))`
-/

namespace A137370.P4841699276682634536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055134 n * A080891 (A130321 n).toNat

end

end A137370.P4841699276682634536

/-! ## A137370.P10694391509242551939

`A055134(n)*A087960(A133280(n))`
-/

namespace A137370.P10694391509242551939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055134 n * A087960 (A133280 n).toNat

end

end A137370.P10694391509242551939

/-! ## A137370.P17568854614113613137

`A033999(A025581(n)²)*A055134(n)`
-/

namespace A137370.P17568854614113613137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A025581 n ^ 2).toNat * A055134 n

end

end A137370.P17568854614113613137

/-!
# A137371: a(n) = least semiprime such that all subsets of {a(1),...,a(n)} have a different sum.

The programs for A137371, there is no canonical definition to state claims against.
-/

/-! ## A137371.P7443785113602894155

`∑[A001462(A179116(n)+1)]+2`
-/

namespace A137371.P7443785113602894155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001462 (A179116 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A137371.P7443785113602894155

/-! ## A137371.P7052868833219869016

`A321231(A217132(n+1))+A189626(n+1)`
-/

namespace A137371.P7052868833219869016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321231 (A217132 (n + 1)).toNat + A189626 (n + 1)

end

end A137371.P7052868833219869016

/-!
# A137373: Triangular sequence from coefficients of Gould polynomials for the special case: n=a=b; g(x,n)=(x/(x - n^2))*binomial(x - n^2, n).

The programs for A137373, there is no canonical definition to state claims against.
-/

/-! ## A137373.P2299191934439533605

`A048994(n)*A178252(A025047(n+3))`
-/

namespace A137373.P2299191934439533605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048994 n * A178252 (A025047 (n + 3)).toNat

end

end A137373.P2299191934439533605

/-! ## A137373.P14847921983964342664

`A037012(A093561(n)^A166350(n+1))`
-/

namespace A137373.P14847921983964342664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037012 (SequenceMachineLib.roundAway ((A093561 n : ℚ) ^ (A166350 (n + 1) : ℤ))).toNat

end

end A137373.P14847921983964342664

/-!
# A137376: Triangle: p(x) = (1 - t/c)*(1 - t)^(-x - b); c = 1/2; b = 1.

The programs for A137376, there is no canonical definition to state claims against.
-/

/-! ## A137376.P2580956727188169769

`2*A132393(n)-A130534(n)`
-/

namespace A137376.P2580956727188169769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A132393 n - A130534 n

end

end A137376.P2580956727188169769

/-! ## A137376.P8573387160712413761

`abs(2*A048994(n))-A130534(n)`
-/

namespace A137376.P8573387160712413761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 * A048994 n| - A130534 n

end

end A137376.P8573387160712413761

/-! ## A137376.P5436307916494509325

`2*A132393(n)-A132393(comp[∑[n]])`
-/

namespace A137376.P5436307916494509325
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A132393 n - A132393 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A137376.P5436307916494509325

/-! ## A137376.P15374411716573762611

`2*A132393(n)-abs(A008275(n+1))`
-/

namespace A137376.P15374411716573762611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A132393 n - |A008275 (n + 1)|

end

end A137376.P15374411716573762611

/-! ## A137376.P11243245923056668690

`A132393(n)-A132393(n+1)*row(n)`
-/

namespace A137376.P11243245923056668690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132393 n - A132393 (n + 1) * (SequenceMachineLib.triRow n : ℤ)

end

end A137376.P11243245923056668690

/-! ## A137376.P17769014333284160334

`A132393(n)-A003056(n)*A132393(n+1)`
-/

namespace A137376.P17769014333284160334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132393 n - A003056 n * A132393 (n + 1)

end

end A137376.P17769014333284160334

/-! ## A137376.P14476322576800121787

`A132393(n+1)+A132393(n)-A180013(n+2)`
-/

namespace A137376.P14476322576800121787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132393 (n + 1) + (A132393 n - A180013 (n + 2))

end

end A137376.P14476322576800121787

/-!
# A137377: a(1)=0; for n >= 2, a(n) = a(n-1) + |d(n)-d(n-1)|, where d(n) is the number of positive divisors of n.

The programs for A137377, the canonical program `A137377.P2996303202796642299` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137377 has offset 1).

The definition of A137377 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A137377.P5620591559484661256

`∑[abs(Δ[∏{e}[n, #+1]])]`
-/

namespace A137377.P5620591559484661256
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), (Nat.factorization (f3 n) p + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f2 (n + 1) : ℤ) - (f2 n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137377.P5620591559484661256

namespace A137377

/-- `∑[abs(Δ[∏{e}[n, #+1]])]` -/
def P5620591559484661256.Spec : Prop :=
  ∀ n, P5620591559484661256.a n = A137377 (n + 1)

end A137377

/-! ## A137377.P15337763755094860024

`∑[abs(Δ[∑{d}[n, (n+1)%#]])]`
-/

namespace A137377.P15337763755094860024
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), (n + 1) % d

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f2 (n + 1) : ℤ) - (f2 n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137377.P15337763755094860024

namespace A137377

/-- `∑[abs(Δ[∑{d}[n, (n+1)%#]])]` -/
def P15337763755094860024.Spec : Prop :=
  ∀ n, P15337763755094860024.a n = A137377 (n + 1)

end A137377

/-! ## A137377.P2996303202796642299

`∑[abs(Δ[A032741(n)])]`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A137377

/-- `∑[abs(Δ[A032741(n)])]` -/
def P2996303202796642299.Spec : Prop :=
  ∀ n, P2996303202796642299.a n = A137377 (n + 1)

theorem P2996303202796642299.correct : P2996303202796642299.Spec := by
  intro n
  simp only [A137377, Nat.add_sub_cancel]

end A137377

/-! ## A137377.P15831204993795396732

`∑[abs(A341062(1+n))]-1`
-/

namespace A137377.P15831204993795396732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A341062 (1 + n)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A137377.P15831204993795396732

namespace A137377

/-- `∑[abs(A341062(1+n))]-1` -/
def P15831204993795396732.Spec : Prop :=
  ∀ n, P15831204993795396732.a n = A137377 (n + 1)

end A137377

/-! ## A137377.P1931328324410205848

`a(n-1)+abs(Δ[A000005(gcd(n, n*a(n-1)))])` with `a(0)=0`
-/

namespace A137377.P1931328324410205848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A000005 (Int.gcd (n : ℤ) ((n : ℤ) * f1 (n - 1)))

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + |f1 (n + 1) - f1 n|

end

end A137377.P1931328324410205848

namespace A137377

/-- `a(n-1)+abs(Δ[A000005(gcd(n, n*a(n-1)))])` -/
def P1931328324410205848.Spec : Prop :=
  ∀ n, P1931328324410205848.a n = A137377 (n + 1)

end A137377

/-! ## A137377.P10142128085448161655

`∑[abs(A032741(n+1)-A032741(n))]`
-/

namespace A137377.P10142128085448161655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A032741 (n + 1) - A032741 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137377.P10142128085448161655

namespace A137377

/-- `∑[abs(A032741(n+1)-A032741(n))]` -/
def P10142128085448161655.Spec : Prop :=
  ∀ n, P10142128085448161655.a n = A137377 (n + 1)

/-- Found by the tactic `unfold`. -/
theorem P10142128085448161655.correct : P10142128085448161655.Spec := by
  intro n
  simp only [A137377, Nat.add_sub_cancel, A137377.P10142128085448161655.f1, A137377.P10142128085448161655.a, A137377.P2996303202796642299.f2, A137377.P2996303202796642299.f1, A137377.P2996303202796642299.a, SequenceMachineLib.memo_apply]

end A137377

/-! ## A137377.P7188144386020946636

`∑[abs(Δ[A319410(n)/2])]`
-/

namespace A137377.P7188144386020946636
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A319410 n : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A137377.P7188144386020946636

namespace A137377

/-- `∑[abs(Δ[A319410(n)/2])]` -/
def P7188144386020946636.Spec : Prop :=
  ∀ n, P7188144386020946636.a n = (A137377 (n + 1) : ℚ)

end A137377

/-!
# A137378: Triangle of the coefficient [x^k] of the polynomial 2^n*s_n(x) generated by exp(x*(1 - sqrt(1+t^2))/t) = Sum_{n>=0} s_n(x)*t^k/k! in row n, column k.

The programs for A137378, there is no canonical definition to state claims against.
-/

/-! ## A137378.P2327644307244494064

`A165573(A247712(n))*A256041(n)`
-/

namespace A137378.P2327644307244494064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165573 (A247712 n).toNat * A256041 n

end

end A137378.P2327644307244494064

/-! ## A137378.P1350298052827562662

`A182797(A014580(n+1))*T(n-1,k+1)-T(n-1,k-1)` with `a(0)=1`
-/

namespace A137378.P1350298052827562662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A182797 (A014580 (n + 1)).toNat * SequenceMachineLib.triUpRight a n - SequenceMachineLib.triUpLeft a n

end

end A137378.P1350298052827562662

/-! ## A137378.P10096715063915561003

`A055141(n)*A093996(A000129(n))`
-/

namespace A137378.P10096715063915561003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055141 n * A093996 (A000129 n).toNat

end

end A137378.P10096715063915561003

/-! ## A137378.P14883110851462497895

`A102283(A002524(n))*A256041(n)`
-/

namespace A137378.P14883110851462497895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102283 (A002524 n).toNat * A256041 n

end

end A137378.P14883110851462497895

/-! ## A137378.P17733030542226712781

`A057077(A184277(n+1))*A256041(n)`
-/

namespace A137378.P17733030542226712781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057077 (A184277 (n + 1)).toNat * A256041 n

end

end A137378.P17733030542226712781

/-!
# A137379: Number of primes between (n + 1)^Pi and n^Pi.

The programs for A137379, there is no canonical definition to state claims against.
-/

/-! ## A137379.P3590574964036356070

`Δ[A000720(floor(A028310(n)^π))]`
-/

namespace A137379.P3590574964036356070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 ⌊(A028310 n : ℝ) ^ Real.pi⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137379.P3590574964036356070

/-!
# A137380: Number of primes between (prime(n + 1))^Pi and (prime(n))^Pi.

The programs for A137380, there is no canonical definition to state claims against.
-/

/-! ## A137380.P13898672930200179110

`Δ[A000720(floor(A000040(n+1)^π))]`
-/

namespace A137380.P13898672930200179110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 ⌊(A000040 (n + 1) : ℝ) ^ Real.pi⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137380.P13898672930200179110

/-!
# A137382: Number of primes between Pi^(prime(n)) and Pi^(prime(n+1)).

The programs for A137382, the canonical program `A137382.P7698479652326352668` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137382 has offset 1).

The definition of A137382 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A071973, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A137382.P7698479652326352668

`A071973(A000040(n+2))-A071973(A000040(n+1))`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A137382

/-- `A071973(A000040(n+2))-A071973(A000040(n+1))` -/
def P7698479652326352668.Spec : Prop :=
  ∀ n, P7698479652326352668.a n = A137382 (n + 1)

theorem P7698479652326352668.correct : P7698479652326352668.Spec := by
  intro n
  simp only [A137382, Nat.add_sub_cancel]

end A137382

/-! ## A137382.P1957320712856342677

`Δ[A071973(A000040(n+1))]`
-/

namespace A137382.P1957320712856342677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071973 (A000040 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137382.P1957320712856342677

namespace A137382

/-- `Δ[A071973(A000040(n+1))]` -/
def P1957320712856342677.Spec : Prop :=
  ∀ n, P1957320712856342677.a n = A137382 (n + 1)

/-- Found by the tactic `unfold`. -/
theorem P1957320712856342677.correct : P1957320712856342677.Spec := by
  intro n
  simp only [A137382, Nat.add_sub_cancel, A137382.P1957320712856342677.f1, A137382.P1957320712856342677.a, A137382.P7698479652326352668.a, SequenceMachineLib.memo_apply]

end A137382

/-! ## A137382.P11705122426787215225

`Δ[A071973(A008578(n+2))]`
-/

namespace A137382.P11705122426787215225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071973 (A008578 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137382.P11705122426787215225

namespace A137382

/-- `Δ[A071973(A008578(n+2))]` -/
def P11705122426787215225.Spec : Prop :=
  ∀ n, P11705122426787215225.a n = A137382 (n + 1)

end A137382

/-! ## A137382.P2433189335885094638

`Δ[A071973(record[A020639(n+2)])]`
-/

namespace A137382.P2433189335885094638
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071973 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137382.P2433189335885094638

namespace A137382

/-- `Δ[A071973(record[A020639(n+2)])]` -/
def P2433189335885094638.Spec : Prop :=
  ∀ n, P2433189335885094638.a n = A137382 (n + 1)

end A137382

/-! ## A137382.P10661673009328764698

`record[Δ[A071973(A253591(n+2))]]`
-/

namespace A137382.P10661673009328764698
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071973 (A253591 (n + 2)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A137382.P10661673009328764698

namespace A137382

/-- `record[Δ[A071973(A253591(n+2))]]` -/
def P10661673009328764698.Spec : Prop :=
  ∀ n, P10661673009328764698.a n = A137382 (n + 1)

end A137382

/-!
# A137386: Numbers that when mirrored vertically are still valid characters. Only applies when numbers are scribed in Arabic numerals.

The programs for A137386, there is no canonical definition to state claims against.
-/

/-! ## A137386.P14812956816292162188

`A222234(A084984(1+n))`
-/

namespace A137386.P14812956816292162188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222234 (A084984 (1 + n)).toNat

end

end A137386.P14812956816292162188

/-! ## A137386.P1877530681513261822

`eq[n, A222242(A222229(n))]`
-/

namespace A137386.P1877530681513261822
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222242 (A222229 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A137386.P1877530681513261822

/-! ## A137386.P1990425522169793396

`eq[n, A222240(A222231(n))]`
-/

namespace A137386.P1990425522169793396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222240 (A222231 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A137386.P1990425522169793396

/-! ## A137386.P11566324305867673332

`eq[n, A222246(A222228(n))]`
-/

namespace A137386.P11566324305867673332
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222246 (A222228 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A137386.P11566324305867673332

/-! ## A137386.P282223658307024813

`record[A222252(A107130(n))+A064770(n)]`
-/

namespace A137386.P282223658307024813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222252 (A107130 n).toNat + A064770 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A137386.P282223658307024813

/-! ## A137386.P14667297562425232657

`A235049(A084984(n+1))+A103181(A202267(n+1))`
-/

namespace A137386.P14667297562425232657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235049 (A084984 (n + 1)).toNat + A103181 (A202267 (n + 1)).toNat

end

end A137386.P14667297562425232657

/-! ## A137386.P1712658599739982427

`record[A222241(A222241(2*n)/2)]`
-/

namespace A137386.P1712658599739982427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222241 (SequenceMachineLib.roundAway ((A222241 (2 * n) : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A137386.P1712658599739982427

/-! ## A137386.P13694625504690917106

`record[A222240(2*n)-A222240(n)]`
-/

namespace A137386.P13694625504690917106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222240 (2 * n) - A222240 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A137386.P13694625504690917106

/-!
# A137387: Triangular sequence from coefficients of the expansion of p(x,t)=Exp[2*x*t]*t/(1 - t).

The programs for A137387, there is no canonical definition to state claims against.
-/

/-! ## A137387.P8880369882964584633

`A126064(A080036(n)-A040000(n))%(2^n)`
-/

namespace A137387.P8880369882964584633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A126064 (A080036 n - A040000 n).toNat) (2 ^ n : ℤ)

end

end A137387.P8880369882964584633

/-! ## A137387.P3672337001118764951

`A126064(A080036(n)-A040000(n))-A000007(n)`
-/

namespace A137387.P3672337001118764951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126064 (A080036 n - A040000 n).toNat - A000007 n

end

end A137387.P3672337001118764951

/-! ## A137387.P7157143739668000437

`A126064(A080036(n)-A040000(n))-A151933(n)`
-/

namespace A137387.P7157143739668000437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126064 (A080036 n - A040000 n).toNat - A151933 n

end

end A137387.P7157143739668000437

/-! ## A137387.P9102171827834574475

`A057427(n)*A126064(A080036(n)-A040000(n))`
-/

namespace A137387.P9102171827834574475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A126064 (A080036 n - A040000 n).toNat

end

end A137387.P9102171827834574475

/-! ## A137387.P2190658099289858007

`A000040(n+1)%2*A126064(A080036(n)-A040000(n))`
-/

namespace A137387.P2190658099289858007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 1)) 2 * A126064 (A080036 n - A040000 n).toNat

end

end A137387.P2190658099289858007

/-!
# A137388: Triangle t(n,m)= (m^2-1) * binomial(n,m) * (n+2)/(n+2-m) read by rows, 0<=m<=n.

The programs for A137388, the canonical program `A137388.P995043414285949446` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137388 has offset 0).

The definition of A137388 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A137388.P995043414285949446

`(col(n)²-1)*C(row(n), col(n))*(row(n)+2)/(row(n)+2-col(n))`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A137388

/-- `(col(n)²-1)*C(row(n), col(n))*(row(n)+2)/(row(n)+2-col(n))` -/
def P995043414285949446.Spec : Prop :=
  ∀ n, P995043414285949446.a n = (A137388 n : ℚ)

end A137388

/-! ## A137388.P9941288023544928683

`(col(n)-1)*(col(n)+1)*C(row(n), col(n))*C(row(n)+2, col(n))/C(row(n)+1, col(n))`
-/

namespace A137388.P9941288023544928683
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((SequenceMachineLib.triCol n : ℤ) - 1) * (SequenceMachineLib.triCol n + 1 : ℤ) * (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) * (Nat.choose (SequenceMachineLib.triRow n + 2) (SequenceMachineLib.triCol n) : ℤ) : ℚ) / (Nat.choose (SequenceMachineLib.triRow n + 1) (SequenceMachineLib.triCol n) : ℚ)

end

end A137388.P9941288023544928683

namespace A137388

/-- `(col(n)-1)*(col(n)+1)*C(row(n), col(n))*C(row(n)+2, col(n))/C(row(n)+1, col(n))` -/
def P9941288023544928683.Spec : Prop :=
  ∀ n, P9941288023544928683.a n = (A137388 n : ℚ)

end A137388

/-!
# A137389: a(n) = 2^prime(n) + 2^prime(n+1).

The programs for A137389, the canonical program `A137389.P835049284984156095` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137389 has offset 1).

The definition of A137389 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A137389.anchor (n : ℕ) : (A137389 (n + 1) : ℚ) = (2 : ℚ) ^ (A000040 (n + 1) : ℤ) + (2 : ℚ) ^ (A000040 (n + 2) : ℤ)` in `Proof.A137.A137389`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A137389.P17174402356573233966

`4*A137781(n+1)`
-/

namespace A137389.P17174402356573233966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A137781 (n + 1)

end

end A137389.P17174402356573233966

namespace A137389

/-- `4*A137781(n+1)` -/
def P17174402356573233966.Spec : Prop :=
  ∀ n, P17174402356573233966.a n = A137389 (n + 1)

end A137389

/-! ## A137389.P15135994414756883404

`A034785(n+1)+A034785(n+2)`
-/

namespace A137389.P15135994414756883404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034785 (n + 1) + A034785 (n + 2)

end

end A137389.P15135994414756883404

namespace A137389

/-- `A034785(n+1)+A034785(n+2)` -/
def P15135994414756883404.Spec : Prop :=
  ∀ n, P15135994414756883404.a n = A137389 (n + 1)

end A137389

/-! ## A137389.P835049284984156095

`2^A000040(n+1)+2^A000040(n+2)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A137389

/-- `2^A000040(n+1)+2^A000040(n+2)` -/
def P835049284984156095.Spec : Prop :=
  ∀ n, P835049284984156095.a n = (A137389 (n + 1) : ℚ)

end A137389

/-! ## A137389.P14710923004443438340

`A076793(n+2)-A076793(n)`
-/

namespace A137389.P14710923004443438340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076793 (n + 2) - A076793 n

end

end A137389.P14710923004443438340

namespace A137389

/-- `A076793(n+2)-A076793(n)` -/
def P14710923004443438340.Spec : Prop :=
  ∀ n, P14710923004443438340.a n = A137389 (n + 1)

end A137389

/-! ## A137389.P5858511489715960854

`A320877(n+2)-A320877(n)`
-/

namespace A137389.P5858511489715960854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320877 (n + 2) - A320877 n

end

end A137389.P5858511489715960854

namespace A137389

/-- `A320877(n+2)-A320877(n)` -/
def P5858511489715960854.Spec : Prop :=
  ∀ n, P5858511489715960854.a n = A137389 (n + 1)

end A137389

/-! ## A137389.P4313924095873406632

`∑{p}[A006094(n+1), A000079(#)]`
-/

namespace A137389.P4313924095873406632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006094 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A000079 p

end

end A137389.P4313924095873406632

namespace A137389

/-- `∑{p}[A006094(n+1), A000079(#)]` -/
def P4313924095873406632.Spec : Prop :=
  ∀ n, P4313924095873406632.a n = A137389 (n + 1)

end A137389

/-! ## A137389.P14336562824596501862

`∑{p}[A006094(n+1), A085629(#)]`
-/

namespace A137389.P14336562824596501862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006094 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A085629 p

end

end A137389.P14336562824596501862

namespace A137389

/-- `∑{p}[A006094(n+1), A085629(#)]` -/
def P14336562824596501862.Spec : Prop :=
  ∀ n, P14336562824596501862.a n = A137389 (n + 1)

end A137389

/-!
# A137391: Triangle: let f(t) = 1 + t + t^2 and g(t) = t + t^2, expansion of p(t) = f(t)*exp(x*g(t)).

The programs for A137391, there is no canonical definition to state claims against.
-/

/-! ## A137391.P2309706663570910815

`abs(Δ[T(n-1,k-1)-T(n-2,k-1)])*A094587(n)` with `a(0)=1`
-/

namespace A137391.P2309706663570910815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUpLeft f1 n - SequenceMachineLib.triUp2Left f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n| * A094587 n

end

end A137391.P2309706663570910815

/-! ## A137391.P16956713497015757561

`abs(A094587(n)*A104402(n))`
-/

namespace A137391.P16956713497015757561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A094587 n * A104402 n|

end

end A137391.P16956713497015757561

/-! ## A137391.P16953080949547440257

`abs(Δ[A109466(n)])*A094587(n)`
-/

namespace A137391.P16953080949547440257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109466 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n| * A094587 n

end

end A137391.P16953080949547440257

/-! ## A137391.P700023290193220703

`abs(A008279(A061579(n))*A104402(n))`
-/

namespace A137391.P700023290193220703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A008279 (A061579 n).toNat * A104402 n|

end

end A137391.P700023290193220703

/-! ## A137391.P1030221520295001259

`A094587(n)*A097807(n)*A104402(n)`
-/

namespace A137391.P1030221520295001259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094587 n * A097807 n * A104402 n

end

end A137391.P1030221520295001259

/-! ## A137391.P18164452718360819524

`gcd(A000038(n), A104402(n))*A094587(n)`
-/

namespace A137391.P18164452718360819524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A000038 n) (A104402 n) : ℤ) * A094587 n

end

end A137391.P18164452718360819524

/-! ## A137391.P9134476490011305634

`lcm(A094587(n)*A104402(n), A007318(n))`
-/

namespace A137391.P9134476490011305634
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A094587 n * A104402 n) (A007318 n)

end

end A137391.P9134476490011305634

/-! ## A137391.P9489823847517919558

`A008279(A061579(n))*A097807(n)*A104402(n)`
-/

namespace A137391.P9489823847517919558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008279 (A061579 n).toNat * A097807 n * A104402 n

end

end A137391.P9489823847517919558

/-!
# A137392: (10-n) * Fibonacci(n).

The programs for A137392, the canonical program `A137392.P10684567106505632768` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137392 has offset 1).

The definition of A137392 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(10-(n+1))*A000045(n+1)` (program `A137392.P10684567106505632768`, by `A137392.P10684567106505632768.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A137392.P5361827881999905667

`ogf((9-10x-11x^2)/(1-2x-x^2+2x^3+x^4))`
-/

namespace A137392.P5361827881999905667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [9, -10, -11] [1, -2, -1, 2, 1] n

end

end A137392.P5361827881999905667

namespace A137392

/-- `ogf((9-10x-11x^2)/(1-2x-x^2+2x^3+x^4))` -/
def P5361827881999905667.Spec : Prop :=
  ∀ n, P5361827881999905667.a n = A137392 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5361827881999905667.correct : P5361827881999905667.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137392] [A137392.P5361827881999905667.a, A137392.P10684567106505632768.a] [A000045, A000045.P11838749114346432762.a]

end A137392

/-! ## A137392.P10684567106505632768

`(10-(n+1))*A000045(n+1)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A137392

/-- `(10-(n+1))*A000045(n+1)` -/
def P10684567106505632768.Spec : Prop :=
  ∀ n, P10684567106505632768.a n = A137392 (n + 1)

theorem P10684567106505632768.correct : P10684567106505632768.Spec := by
  intro n
  simp only [A137392, Nat.add_sub_cancel]

end A137392

/-! ## A137392.P12365278727103538235

`(9-n)*∑[A212804(n)]`
-/

namespace A137392.P12365278727103538235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (9 - (n : ℤ)) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A137392.P12365278727103538235

namespace A137392

/-- `(9-n)*∑[A212804(n)]` -/
def P12365278727103538235.Spec : Prop :=
  ∀ n, P12365278727103538235.a n = A137392 (n + 1)

end A137392

/-! ## A137392.P15385409174959554082

`A000045(n+1)*(9-n)`
-/

namespace A137392.P15385409174959554082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) * (9 - (n : ℤ))

end

end A137392.P15385409174959554082

namespace A137392

/-- `A000045(n+1)*(9-n)` -/
def P15385409174959554082.Spec : Prop :=
  ∀ n, P15385409174959554082.a n = A137392 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P15385409174959554082.correct : P15385409174959554082.Spec := by
  intro n
  simp only [A137392, Nat.add_sub_cancel, A137392.P15385409174959554082.a, A137392.P10684567106505632768.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A137392

/-! ## A137392.P10265797597477042472

`(9-n)*A079977(2*n)`
-/

namespace A137392.P10265797597477042472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (9 - (n : ℤ)) * A079977 (2 * n)

end

end A137392.P10265797597477042472

namespace A137392

/-- `(9-n)*A079977(2*n)` -/
def P10265797597477042472.Spec : Prop :=
  ∀ n, P10265797597477042472.a n = A137392 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10265797597477042472.correct : P10265797597477042472.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137392] [A137392.P10265797597477042472.a, A137392.P10684567106505632768.a] [A000045, A000045.P11838749114346432762.a, A079977, A079977.P5176003512458126171.a]

end A137392

/-! ## A137392.P9593012577230700283

`(A000071(n+1)+1)*(9-n)`
-/

namespace A137392.P9593012577230700283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000071 (n + 1) + 1) * (9 - (n : ℤ))

end

end A137392.P9593012577230700283

namespace A137392

/-- `(A000071(n+1)+1)*(9-n)` -/
def P9593012577230700283.Spec : Prop :=
  ∀ n, P9593012577230700283.a n = A137392 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9593012577230700283.correct : P9593012577230700283.Spec := by
  intro n
  simp only [A137392, Nat.add_sub_cancel, A137392.P9593012577230700283.a, A137392.P10684567106505632768.a, A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A137392

/-! ## A137392.P2537664548658282687

`(9-n)*∑[A000045(abs(1-n))]`
-/

namespace A137392.P2537664548658282687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (9 - (n : ℤ)) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A137392.P2537664548658282687

namespace A137392

/-- `(9-n)*∑[A000045(abs(1-n))]` -/
def P2537664548658282687.Spec : Prop :=
  ∀ n, P2537664548658282687.a n = A137392 (n + 1)

end A137392

/-! ## A137392.P9919986127238251649

`A022102(n+1)-A094588(n+2)`
-/

namespace A137392.P9919986127238251649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022102 (n + 1) - A094588 (n + 2)

end

end A137392.P9919986127238251649

namespace A137392

/-- `A022102(n+1)-A094588(n+2)` -/
def P9919986127238251649.Spec : Prop :=
  ∀ n, P9919986127238251649.a n = A137392 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P9919986127238251649.correct : P9919986127238251649.Spec := by
  sequence_tactic Tactics.window7_closers_references [A137392] [A137392.P9919986127238251649.a, A137392.P10684567106505632768.a] [A000045, A000045.P11838749114346432762.a, A022102, A022102.P13140924519174479458.a, A094588, A094588.P7499974636102139960.a]

end A137392

/-! ## A137392.P7600548847468881123

`A022965(n)*A053602(2*(n+1))`
-/

namespace A137392.P7600548847468881123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022965 n * A053602 (2 * (n + 1))

end

end A137392.P7600548847468881123

namespace A137392

/-- `A022965(n)*A053602(2*(n+1))` -/
def P7600548847468881123.Spec : Prop :=
  ∀ n, P7600548847468881123.a n = A137392 (n + 1)

end A137392

/-! ## A137392.P11404647154173849728

`A022115(n+1)+A136376(n+1)-A136376(n+2)`
-/

namespace A137392.P11404647154173849728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022115 (n + 1) + (A136376 (n + 1) - A136376 (n + 2))

end

end A137392.P11404647154173849728

namespace A137392

/-- `A022115(n+1)+A136376(n+1)-A136376(n+2)` -/
def P11404647154173849728.Spec : Prop :=
  ∀ n, P11404647154173849728.a n = A137392 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11404647154173849728.correct : P11404647154173849728.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137392] [A137392.P11404647154173849728.a, A137392.P10684567106505632768.a] [A000045, A000045.P11838749114346432762.a, A022115, A022115.P15621070677135967936.a, A136376, A136376.P9344148242282904408.a]

end A137392

/-! ## A137392.P9544885996657397915

`(9-n)*A054450(∑[n])`
-/

namespace A137392.P9544885996657397915
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (9 - (n : ℤ)) * A054450 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A137392.P9544885996657397915

namespace A137392

/-- `(9-n)*A054450(∑[n])` -/
def P9544885996657397915.Spec : Prop :=
  ∀ n, P9544885996657397915.a n = A137392 (n + 1)

end A137392

/-!
# A137394: Triangular sequence from a Pidduck polynomials expansion: p(t) = (t/(1 - t))*((1 + t)/(1 - t))^x.

The programs for A137394, there is no canonical definition to state claims against.
-/

/-! ## A137394.P12780226068204763040

`A002024(n+1)*A388456(n)`
-/

namespace A137394.P12780226068204763040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (n + 1) * A388456 n

end

end A137394.P12780226068204763040

/-! ## A137394.P4440663829328979178

`A113764(n+1)*A388456(n)`
-/

namespace A137394.P4440663829328979178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113764 (n + 1) * A388456 n

end

end A137394.P4440663829328979178

/-! ## A137394.P1469485727217007243

`A130146(n+1)*A388456(n)`
-/

namespace A137394.P1469485727217007243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130146 (n + 1) * A388456 n

end

end A137394.P1469485727217007243

/-! ## A137394.P12730917561202769526

`A000005(lcm(A052936(n), A127058(n)))`
-/

namespace A137394.P12730917561202769526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (Int.lcm (A052936 n) (A127058 n))

end

end A137394.P12730917561202769526

/-!
# A137395: a(1)=1. a(n) = a(n-1) + (sum of the distinct primes that are <= n and don't divide a(n-1)).

The programs for A137395, there is no canonical definition to state claims against.
-/

/-! ## A137395.P15813198547598255717

`A018412(A006447(n+1))+A006918(n)`
-/

namespace A137395.P15813198547598255717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018412 (A006447 (n + 1)).toNat + A006918 n

end

end A137395.P15813198547598255717

/-!
# A137396: Triangle read by rows: row n gives the coefficients in the expansion of the chromatic polynomial of the n-cycle graphs.

The programs for A137396, there is no canonical definition to state claims against.
-/

/-! ## A137396.P2178084192702269269

`A130595(n)+Δ[A097808(n)]`
-/

namespace A137396.P2178084192702269269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097808 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130595 n + (f1 (n + 1) - f1 n)

end

end A137396.P2178084192702269269

/-! ## A137396.P13531241150507269007

`Δ[A105810(n)-A130595(n)]`
-/

namespace A137396.P13531241150507269007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105810 n - A130595 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137396.P13531241150507269007

/-! ## A137396.P17903481413595817233

`Δ[∑[A130595(n+1)]*A023532(n)]`
-/

namespace A137396.P17903481413595817233
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130595 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * A023532 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137396.P17903481413595817233

/-! ## A137396.P6357665217377387991

`Δ[∑[A130595(n+1)]%A054335(n)]`
-/

namespace A137396.P6357665217377387991
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130595 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f2 j) (A054335 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A137396.P6357665217377387991

/-! ## A137396.P9312832971068161820

`A130595(n)+A097808(n+1)-A097808(n)`
-/

namespace A137396.P9312832971068161820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130595 n + A097808 (n + 1) - A097808 n

end

end A137396.P9312832971068161820

/-!
# A137397: Number of distinct palindromic subwords in the binary representation of n.

The programs for A137397, the canonical program `A137397.P6459499902379031111` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137397 has offset 0).

The definition of A137397 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 127 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A137397.P5186885717550957763

`A324826(A082979(n+1))+ceil(log2(n+1))`
-/

namespace A137397.P5186885717550957763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324826 (A082979 (n + 1)).toNat + ⌈Real.logb 2 (n + 1 : ℝ)⌉

end

end A137397.P5186885717550957763

namespace A137397

/-- `A324826(A082979(n+1))+ceil(log2(n+1))` -/
def P5186885717550957763.Spec : Prop :=
  ∀ n, P5186885717550957763.a n = A137397 n

end A137397

/-! ## A137397.P12516409465881472580

`A054977(A014190(n+1))+A029837(n+1)`
-/

namespace A137397.P12516409465881472580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 (A014190 (n + 1)).toNat + A029837 (n + 1)

end

end A137397.P12516409465881472580

namespace A137397

/-- `A054977(A014190(n+1))+A029837(n+1)` -/
def P12516409465881472580.Spec : Prop :=
  ∀ n, P12516409465881472580.a n = A137397 n

end A137397

/-! ## A137397.P1146689248265302425

`A073429(∑[n])+A029837(n+1)+1`
-/

namespace A137397.P1146689248265302425
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073429 (∑ j ∈ Finset.range (n + 1), f1 j) + (A029837 (n + 1) + 1)

end

end A137397.P1146689248265302425

namespace A137397

/-- `A073429(∑[n])+A029837(n+1)+1` -/
def P1146689248265302425.Spec : Prop :=
  ∀ n, P1146689248265302425.a n = A137397 n

end A137397

/-! ## A137397.P6459499902379031111

`A023416(A124108(n))+1`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A137397

/-- `A023416(A124108(n))+1` -/
def P6459499902379031111.Spec : Prop :=
  ∀ n, P6459499902379031111.a n = A137397 n

theorem P6459499902379031111.correct : P6459499902379031111.Spec := by
  intro n
  simp only [A137397]

end A137397

/-! ## A137397.P9943927476680073004

`A110591(n²)+1`
-/

namespace A137397.P9943927476680073004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110591 (n ^ 2) + 1

end

end A137397.P9943927476680073004

namespace A137397

/-- `A110591(n²)+1` -/
def P9943927476680073004.Spec : Prop :=
  ∀ n, P9943927476680073004.a n = A137397 n

end A137397

/-! ## A137397.P15647584458145888154

`A107609(A062548(n))`
-/

namespace A137397.P15647584458145888154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107609 (A062548 n).toNat

end

end A137397.P15647584458145888154

namespace A137397

/-- `A107609(A062548(n))` -/
def P15647584458145888154.Spec : Prop :=
  ∀ n, P15647584458145888154.a n = A137397 n

end A137397

/-! ## A137397.P8169257787258103360

`fp[record[A117946(n+2)]]`
-/

namespace A137397.P8169257787258103360
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117946 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A137397.P8169257787258103360

namespace A137397

/-- `fp[record[A117946(n+2)]]` -/
def P8169257787258103360.Spec : Prop :=
  ∀ n, (P8169257787258103360.a n : ℤ) = A137397 n

end A137397

/-! ## A137397.P10718742009569882269

`A316714(A090792(n))`
-/

namespace A137397.P10718742009569882269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316714 (A090792 n).toNat

end

end A137397.P10718742009569882269

namespace A137397

/-- `A316714(A090792(n))` -/
def P10718742009569882269.Spec : Prop :=
  ∀ n, P10718742009569882269.a n = A137397 n

end A137397

/-! ## A137397.P8097516692886894859

`A072643(A181325(n))`
-/

namespace A137397.P8097516692886894859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072643 (A181325 n).toNat

end

end A137397.P8097516692886894859

namespace A137397

/-- `A072643(A181325(n))` -/
def P8097516692886894859.Spec : Prop :=
  ∀ n, P8097516692886894859.a n = A137397 n

end A137397

/-!
# A137398: Let S be a strictly monotonic sequence of length 2n and let p and q be subsequences of S each of length n such that the least element belongs to p and every element of S belongs to either p or q. The number of ways to select p such that for any index i the exchange of p(i) and q(i) makes at least one of p and q non-monotonic, is given by a(n).

The programs for A137398, there is no canonical definition to state claims against.
-/

/-! ## A137398.P7376182412978314837

`A341415(∑[n+1])/2`
-/

namespace A137398.P7376182412978314837
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A341415 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / 2

end

end A137398.P7376182412978314837

/-! ## A137398.P8831707263993494935

`A004525(A341415(∑[n+1]))`
-/

namespace A137398.P8831707263993494935
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A341415 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A137398.P8831707263993494935

/-! ## A137398.P6994306381962774685

`A008615(A206603(n)+A109268(n+1))`
-/

namespace A137398.P6994306381962774685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (A206603 n + A109268 (n + 1)).toNat

end

end A137398.P6994306381962774685

/-!
# A137399: a(0) = 1, a(1) = a(2) = 2, a(3) = 1, and a(n) = 4*a(n-4) for n > 3.

The programs for A137399, the canonical program `A137399.P9688238434344963122` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A137399 has offset 0).

The definition of A137399 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-4)` (program `A137399.P9688238434344963122`, by `A137399.P9688238434344963122.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A137399.P9688238434344963122

`4*a(n-4)` with `a(0)=1, a(1)=2, a(2)=2, a(3)=1`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A137399

/-- `4*a(n-4)` -/
def P9688238434344963122.Spec : Prop :=
  ∀ n, (P9688238434344963122.a n : ℤ) = A137399 n

theorem P9688238434344963122.correct : P9688238434344963122.Spec := by
  intro n
  simp only [A137399]

end A137399

/-! ## A137399.P9011829431948038274

`ogf((1+2x+2x^2+x^3)/(1-4x^4))`
-/

namespace A137399.P9011829431948038274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 2, 1] [1, 0, 0, 0, -4] n

end

end A137399.P9011829431948038274

namespace A137399

/-- `ogf((1+2x+2x^2+x^3)/(1-4x^4))` -/
def P9011829431948038274.Spec : Prop :=
  ∀ n, P9011829431948038274.a n = A137399 n

/-- Found by the tactic `generating_function`. -/
theorem P9011829431948038274.correct : P9011829431948038274.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A137399, Nat.add_sub_cancel, A137399.P9011829431948038274.a, A137399.P9688238434344963122.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A137399

/-! ## A137399.P15214371687360328644

`2^(∑[2-n%4]-2)`
-/

namespace A137399.P15214371687360328644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ((n % 4 : ℕ) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j - 2 : ℤ)

end

end A137399.P15214371687360328644

namespace A137399

/-- `2^(∑[2-n%4]-2)` -/
def P15214371687360328644.Spec : Prop :=
  ∀ n, P15214371687360328644.a n = (A137399 n : ℚ)

end A137399

/-! ## A137399.P263170911484766699

`2^(∑[2-and(3, n)]-2)`
-/

namespace A137399.P263170911484766699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (Nat.land 3 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j - 2 : ℤ)

end

end A137399.P263170911484766699

namespace A137399

/-- `2^(∑[2-and(3, n)]-2)` -/
def P263170911484766699.Spec : Prop :=
  ∀ n, P263170911484766699.a n = (A137399 n : ℚ)

end A137399

/-! ## A137399.P7007026962870255271

`2^xor(and(1, n), floor(n/2))`
-/

namespace A137399.P7007026962870255271
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (Int.xor (Nat.land 1 n : ℤ) ⌊(n : ℚ) / 2⌋ : ℤ)

end

end A137399.P7007026962870255271

namespace A137399

/-- `2^xor(and(1, n), floor(n/2))` -/
def P7007026962870255271.Spec : Prop :=
  ∀ n, P7007026962870255271.a n = (A137399 n : ℚ)

end A137399

/-! ## A137399.P10248236985573150356

`a(n-4)/(1/2)²` with `a(0)=1, a(1)=2, a(2)=2, a(3)=1`
-/

namespace A137399.P10248236985573150356
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2, 2, 1] fun n a =>
  a (n - 4) / ((1 : ℚ) / 2) ^ 2

end

end A137399.P10248236985573150356

namespace A137399

/-- `a(n-4)/(1/2)²` -/
def P10248236985573150356.Spec : Prop :=
  ∀ n, P10248236985573150356.a n = (A137399 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P10248236985573150356.correct : P10248236985573150356.Spec := by
  sequence_tactic Tactics.offset_window_closers [A137399] [A137399.P10248236985573150356.a, A137399.P9688238434344963122.a] []

end A137399

/-! ## A137399.P9987513711854916199

`2^∑[floor(a(n-4))]` with `a(0)=0, a(1)=1, a(2)=0, a(3)=-1, a(4)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A137399.P9987513711854916199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 0, -1, 2] fun n f1 =>
  f1 (n - 4)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j : ℤ)

end

end A137399.P9987513711854916199

namespace A137399

/-- `2^∑[floor(a(n-4))]` -/
def P9987513711854916199.Spec : Prop :=
  ∀ n, P9987513711854916199.a n = (A137399 n : ℚ)

end A137399

/-! ## A137399.P11313352624436590131

`2^(A121496(n+1)-1)`
-/

namespace A137399.P11313352624436590131
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A121496 (n + 1) - 1 : ℤ)

end

end A137399.P11313352624436590131

namespace A137399

/-- `2^(A121496(n+1)-1)` -/
def P11313352624436590131.Spec : Prop :=
  ∀ n, P11313352624436590131.a n = (A137399 n : ℚ)

end A137399

/-! ## A137399.P16163959807939063743

`2^(A244953(n+1)-(n+3))`
-/

namespace A137399.P16163959807939063743
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A244953 (n + 1) - (n + 3 : ℤ) : ℤ)

end

end A137399.P16163959807939063743

namespace A137399

/-- `2^(A244953(n+1)-(n+3))` -/
def P16163959807939063743.Spec : Prop :=
  ∀ n, P16163959807939063743.a n = (A137399 n : ℚ)

end A137399

/-! ## A137399.P5795125409371564640

`A016116(A159966(n))`
-/

namespace A137399.P5795125409371564640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 (A159966 n).toNat

end

end A137399.P5795125409371564640

namespace A137399

/-- `A016116(A159966(n))` -/
def P5795125409371564640.Spec : Prop :=
  ∀ n, P5795125409371564640.a n = A137399 n

end A137399

/-! ## A137399.P3564097211697290387

`A300622(A098180(n))`
-/

namespace A137399.P3564097211697290387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300622 (A098180 n).toNat

end

end A137399.P3564097211697290387

namespace A137399

/-- `A300622(A098180(n))` -/
def P3564097211697290387.Spec : Prop :=
  ∀ n, P3564097211697290387.a n = A137399 n

end A137399

/-! ## A137399.P1237213375892786566

`A011782(A121496(n+1))`
-/

namespace A137399.P1237213375892786566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A121496 (n + 1)).toNat

end

end A137399.P1237213375892786566

namespace A137399

/-- `A011782(A121496(n+1))` -/
def P1237213375892786566.Spec : Prop :=
  ∀ n, P1237213375892786566.a n = A137399 n

end A137399

/-! ## A137399.P1555775437177211470

`A131575(xor(n, A000034(n)))`
-/

namespace A137399.P1555775437177211470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131575 (Int.xor (n : ℤ) (A000034 n)).toNat

end

end A137399.P1555775437177211470

namespace A137399

/-- `A131575(xor(n, A000034(n)))` -/
def P1555775437177211470.Spec : Prop :=
  ∀ n, P1555775437177211470.a n = A137399 n

end A137399

/-! ## A137399.P8948064629734411782

`A138191(n+1)*A300622(n)`
-/

namespace A137399.P8948064629734411782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138191 (n + 1) * A300622 n

end

end A137399.P8948064629734411782

namespace A137399

/-- `A138191(n+1)*A300622(n)` -/
def P8948064629734411782.Spec : Prop :=
  ∀ n, P8948064629734411782.a n = A137399 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8948064629734411782.correct : P8948064629734411782.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A137399] [A137399.P8948064629734411782.a, A137399.P9688238434344963122.a] [A138191, A138191.P8735980800387629035.a, A300622, A300622.P9660768521783304710.a]

end A137399

/-! ## A137399.P5338264316929225930

`A060546(n)/A010121(n+1)`
-/

namespace A137399.P5338264316929225930
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060546 n : ℚ) / (A010121 (n + 1) : ℚ)

end

end A137399.P5338264316929225930

namespace A137399

/-- `A060546(n)/A010121(n+1)` -/
def P5338264316929225930.Spec : Prop :=
  ∀ n, P5338264316929225930.a n = (A137399 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5338264316929225930.correct : P5338264316929225930.Spec := by
  sequence_tactic Tactics.window7_closers_references [A137399] [A137399.P5338264316929225930.a, A137399.P9688238434344963122.a] [A010121, A010121.P12688679297124374582.a, A060546, A060546.P1654444225821562750.a, A016116, A016116.P661627231399665482.a]

end A137399

/-! ## A137399.P1607465376416828747

`A016116(n+1)/A177704(n)²`
-/

namespace A137399.P1607465376416828747
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016116 (n + 1) : ℚ) / (A177704 n ^ 2 : ℚ)

end

end A137399.P1607465376416828747

namespace A137399

/-- `A016116(n+1)/A177704(n)²` -/
def P1607465376416828747.Spec : Prop :=
  ∀ n, P1607465376416828747.a n = (A137399 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1607465376416828747.correct : P1607465376416828747.Spec := by
  sequence_tactic Tactics.window7_closers_references [A137399] [A137399.P1607465376416828747.a, A137399.P9688238434344963122.a] [A016116, A016116.P661627231399665482.a, A177704, A177704.P8770811667183017524.a]

end A137399

/-! ## A137399.P7585274093313250864

`A000079(A004525(n))/A177704(n)`
-/

namespace A137399.P7585274093313250864
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 (A004525 n).toNat : ℚ) / (A177704 n : ℚ)

end

end A137399.P7585274093313250864

namespace A137399

/-- `A000079(A004525(n))/A177704(n)` -/
def P7585274093313250864.Spec : Prop :=
  ∀ n, P7585274093313250864.a n = (A137399 n : ℚ)

end A137399

/-! ## A137399.P11037216755387589881

`A000079(xor(A000035(n), A004526(n)))`
-/

namespace A137399.P11037216755387589881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (Int.xor (A000035 n) (A004526 n)).toNat

end

end A137399.P11037216755387589881

namespace A137399

/-- `A000079(xor(A000035(n), A004526(n)))` -/
def P11037216755387589881.Spec : Prop :=
  ∀ n, P11037216755387589881.a n = A137399 n

end A137399

/-! ## A137399.P12536164863087944804

`A164587(n+1)/A146160(n+1)`
-/

namespace A137399.P12536164863087944804
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A164587 (n + 1) : ℚ) / (A146160 (n + 1) : ℚ)

end

end A137399.P12536164863087944804

namespace A137399

/-- `A164587(n+1)/A146160(n+1)` -/
def P12536164863087944804.Spec : Prop :=
  ∀ n, P12536164863087944804.a n = (A137399 n : ℚ)

end A137399

/-! ## A137399.P13446385711022494615

`A163888(n+1)/A142702(n+1)`
-/

namespace A137399.P13446385711022494615
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163888 (n + 1) : ℚ) / (A142702 (n + 1) : ℚ)

end

end A137399.P13446385711022494615

namespace A137399

/-- `A163888(n+1)/A142702(n+1)` -/
def P13446385711022494615.Spec : Prop :=
  ∀ n, P13446385711022494615.a n = (A137399 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13446385711022494615.correct : P13446385711022494615.Spec := by
  sequence_tactic Tactics.window7_closers_references [A137399] [A137399.P13446385711022494615.a, A137399.P9688238434344963122.a] [A142702, A142702.P16333438749252135201.a, A163888, A163888.P1283835642022342625.a]

end A137399

