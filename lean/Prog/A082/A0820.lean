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
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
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
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A082000: First column of array in A081998.

The programs for A082000, there is no canonical definition to state claims against.
-/

/-! ## A082000.P3351213842746190501

`A081998(∑[n]+n*and(1, n))`
-/

namespace A082000.P3351213842746190501
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081998 (∑ j ∈ Finset.range (n + 1), f1 j + n * Nat.land 1 n)

end

end A082000.P3351213842746190501

/-! ## A082000.P3681193750329741010

`record[A010054(A056023(n+1))*A081998(n)]`
-/

namespace A082000.P3681193750329741010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (A056023 (n + 1)).toNat * A081998 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A082000.P3681193750329741010

/-!
# A082001: Sum of n-th antidiagonal of array in A081998.

The programs for A082001, there is no canonical definition to state claims against.
-/

/-! ## A082001.P4269370458546910370

`A289500((n+5)*C(A018252(n+1), n))`
-/

namespace A082001.P4269370458546910370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289500 ((n + 5) * Nat.choose (A018252 (n + 1)).toNat n)

end

end A082001.P4269370458546910370

/-! ## A082001.P4379613853186155617

`A062026(n+1)-A344326(A062024(n))`
-/

namespace A082001.P4379613853186155617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062026 (n + 1) - A344326 (A062024 n).toNat

end

end A082001.P4379613853186155617

/-!
# A082003: First row of array in A082002.

The programs for A082003, there is no canonical definition to state claims against.
-/

/-! ## A082003.P5904436419658737324

`A082002(A128918(n+1))`
-/

namespace A082003.P5904436419658737324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082002 (A128918 (n + 1)).toNat

end

end A082003.P5904436419658737324

/-!
# A082004: First column of array in A082002.

The programs for A082004, there is no canonical definition to state claims against.
-/

/-! ## A082004.P14514418364884808752

`A082002(∑[A266303(n)])`
-/

namespace A082004.P14514418364884808752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266303 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082002 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A082004.P14514418364884808752

/-! ## A082004.P10963727661373087978

`A008486(lt[A002264(n), A057432(n)])`
-/

namespace A082004.P10963727661373087978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057432 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A082004.P10963727661373087978

/-! ## A082004.P2225265456936147038

`A008486(eq[A000007(n), A219200(n)])`
-/

namespace A082004.P2225265456936147038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219200 (n + 41)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A082004.P2225265456936147038

/-! ## A082004.P6846141236281646914

`filter[A119605(n+1), A173857(#)]`
-/

namespace A082004.P6846141236281646914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119605 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A173857 (f1 j).toNat = 1) n)

end

end A082004.P6846141236281646914

/-! ## A082004.P10836837511337193289

`filter[A119605(n+1), A329680(#)]`
-/

namespace A082004.P10836837511337193289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119605 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A329680 (f1 j).toNat = 1) n)

end

end A082004.P10836837511337193289

/-!
# A082005: Sum of n-th antidiagonal of array in A082002.

The programs for A082005, there is no canonical definition to state claims against.
-/

/-! ## A082005.P17131598680052061736

`xor(A115077(n+1), A233307(A125136(3*n+5)))`
-/

namespace A082005.P17131598680052061736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A115077 (n + 1)) (A233307 (A125136 (3 * n + 5)).toNat)

end

end A082005.P17131598680052061736

/-!
# A082007: Triangle (an infinite binary tree) read by rows; see Comments lines for definition.

The programs for A082007, there is no canonical definition to state claims against.
-/

/-! ## A082007.P4824689363409747281

`A082008(1+n)-1`
-/

namespace A082007.P4824689363409747281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082008 (1 + n) - 1

end

end A082007.P4824689363409747281

/-! ## A082007.P16344543871780931072

`A023443(A082008(n+1))`
-/

namespace A082007.P16344543871780931072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A082008 (n + 1)).toNat

end

end A082007.P16344543871780931072

/-!
# A082008: a(n) = A082007(n-1) + 1.

The programs for A082008, there is no canonical definition to state claims against.
-/

/-! ## A082008.P7174818161252491321

`A082007(n)+1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A082008.P7174818161252491321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082007 n + 1

end

end A082008.P7174818161252491321

/-! ## A082008.P6546394250950284248

`A008619(2*A082007(n))`
-/

namespace A082008.P6546394250950284248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * A082007 n).toNat

end

end A082008.P6546394250950284248

/-! ## A082008.P5910498686225028003

`A029579(2*A082007(n))`
-/

namespace A082008.P5910498686225028003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029579 (2 * A082007 n).toNat

end

end A082008.P5910498686225028003

/-! ## A082008.P16038556495963990668

`A052938(2*A082007(n))`
-/

namespace A082008.P16038556495963990668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052938 (2 * A082007 n).toNat

end

end A082008.P16038556495963990668

/-! ## A082008.P7821388318383516919

`A008620(3*A082007(n))`
-/

namespace A082008.P7821388318383516919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (3 * A082007 n).toNat

end

end A082008.P7821388318383516919

/-!
# A082010: a(n) = n/2 if n is even, otherwise floor(8*n/5)+1.

The programs for A082010, the canonical program `A082010.P4205894712217646512` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082010 has offset 0).

The definition of A082010 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A082010.P4205894712217646512

`ogf((2x+x^2+3x^3+x^4+4x^5+x^6+3x^7+x^8+3x^9+x^10+x^11)/(1-x^2-x^10+x^12))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A082010

/-- `ogf((2x+x^2+3x^3+x^4+4x^5+x^6+3x^7+x^8+3x^9+x^10+x^11)/(1-x^2-x^10+x^12))` -/
def P4205894712217646512.Spec : Prop :=
  ∀ n, P4205894712217646512.a n = A082010 n

theorem P4205894712217646512.correct : P4205894712217646512.Spec := by
  intro n
  simp only [A082010]

end A082010

/-! ## A082010.P17959695738523496705

`A047263(∑[n]%(n+1)+1)+A026741(n)`
-/

namespace A082010.P17959695738523496705
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047263 ((∑ j ∈ Finset.range (n + 1), f1 j) % (n + 1) + 1) + A026741 n

end

end A082010.P17959695738523496705

namespace A082010

/-- `A047263(∑[n]%(n+1)+1)+A026741(n)` -/
def P17959695738523496705.Spec : Prop :=
  ∀ n, P17959695738523496705.a n = A082010 n

end A082010

/-! ## A082010.P7884601385014654271

`A014682(n)+A008616(A093178(n))`
-/

namespace A082010.P7884601385014654271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 n + A008616 (A093178 n).toNat

end

end A082010.P7884601385014654271

namespace A082010

/-- `A014682(n)+A008616(A093178(n))` -/
def P7884601385014654271.Spec : Prop :=
  ∀ n, P7884601385014654271.a n = A082010 n

end A082010

/-! ## A082010.P14869996206122999576

`A014682(n)+A002266(A282738(n))`
-/

namespace A082010.P14869996206122999576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 n + A002266 (A282738 n).toNat

end

end A082010.P14869996206122999576

namespace A082010

/-- `A014682(n)+A002266(A282738(n))` -/
def P14869996206122999576.Spec : Prop :=
  ∀ n, P14869996206122999576.a n = A082010 n

end A082010

/-! ## A082010.P12811465149987182895

`A001281(n)-A047367(A093178(n))`
-/

namespace A082010.P12811465149987182895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 n - A047367 (A093178 n).toNat

end

end A082010.P12811465149987182895

namespace A082010

/-- `A001281(n)-A047367(A093178(n))` -/
def P12811465149987182895.Spec : Prop :=
  ∀ n, P12811465149987182895.a n = A082010 n

end A082010

/-! ## A082010.P1276029994974305936

`A014682(n)+A000035(n)*A008616(n)`
-/

namespace A082010.P1276029994974305936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 n + A000035 n * A008616 n

end

end A082010.P1276029994974305936

namespace A082010

/-- `A014682(n)+A000035(n)*A008616(n)` -/
def P1276029994974305936.Spec : Prop :=
  ∀ n, P1276029994974305936.a n = A082010 n

end A082010

/-! ## A082010.P3726009392638313341

`A014682(n)+A008616(n)%A152271(n)`
-/

namespace A082010.P3726009392638313341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 n + Int.tmod (A008616 n) (A152271 n)

end

end A082010.P3726009392638313341

namespace A082010

/-- `A014682(n)+A008616(n)%A152271(n)` -/
def P3726009392638313341.Spec : Prop :=
  ∀ n, P3726009392638313341.a n = A082010 n

end A082010

/-! ## A082010.P16514434461801491453

`A047497(n+1)%(A047497(n+1)+A001057(n))`
-/

namespace A082010.P16514434461801491453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A047497 (n + 1)) (A047497 (n + 1) + A001057 n)

end

end A082010.P16514434461801491453

namespace A082010

/-- `A047497(n+1)%(A047497(n+1)+A001057(n))` -/
def P16514434461801491453.Spec : Prop :=
  ∀ n, P16514434461801491453.a n = A082010 n

end A082010

/-!
# A082011: Square array read by antidiagonals, alternating upwards and downwards: T(1,1) = 2 and every other entry is the smallest prime not already used such that the n-th antidiagonal sum is a multiple of n.

The programs for A082011, there is no canonical definition to state claims against.
-/

/-! ## A082011.P10120886567889134739

`p?[A338265(A338265(n+1))-19]`
-/

namespace A082011.P10120886567889134739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338265 (A338265 (n + 1)).toNat - 19

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A082011.P10120886567889134739

/-! ## A082011.P1398493664394719283

`p?[A338466(A342441(n+1)%A306788(n+1))]`
-/

namespace A082011.P1398493664394719283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338466 (Int.tmod (A342441 (n + 1)) (A306788 (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A082011.P1398493664394719283

/-! ## A082011.P6328226969065880382

`p?[A269445(A187769(n))]`
-/

namespace A082011.P6328226969065880382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269445 (A187769 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A082011.P6328226969065880382

/-! ## A082011.P11296790126039962589

`p?[A269445(A209862(n))]`
-/

namespace A082011.P11296790126039962589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269445 (A209862 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A082011.P11296790126039962589

/-! ## A082011.P18388871125778904889

`p?[∏{d}[A338466(A342441(n+1)), #]]`
-/

namespace A082011.P18388871125778904889
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338466 (A342441 (n + 1)).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f2 n).natAbs, d

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A082011.P18388871125778904889

/-!
# A082012: First row of square array A082011.

The programs for A082012, there is no canonical definition to state claims against.
-/

/-! ## A082012.P1651600562515500995

`A082011(A128918(n+1))`
-/

namespace A082012.P1651600562515500995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082011 (A128918 (n + 1)).toNat

end

end A082012.P1651600562515500995

/-!
# A082013: First column of square array A082011.

The programs for A082013, there is no canonical definition to state claims against.
-/

/-! ## A082013.P16416865736659848948

`A082011(∑[A266303(n)])`
-/

namespace A082013.P16416865736659848948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266303 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082011 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A082013.P16416865736659848948

/-! ## A082013.P17064290156873998306

`p?[A082011(n+1)*A092543(n+1)]`
-/

namespace A082013.P17064290156873998306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082011 (n + 1) * A092543 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A082013.P17064290156873998306

/-!
# A082014: Antidiagonal sums of square array A082011.

The programs for A082014, there is no canonical definition to state claims against.
-/

/-! ## A082014.P3002043587099947529

`(1+n)*A082015(1+n)`
-/

namespace A082014.P3002043587099947529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A082015 (1 + n)

end

end A082014.P3002043587099947529

/-!
# A082015: Antidiagonal sums of square array A082011 divided by the number of the antidiagonal.

The programs for A082015, there is no canonical definition to state claims against.
-/

/-! ## A082015.P12262092699072630757

`A082014(1+n)/(n+1)`
-/

namespace A082015.P12262092699072630757
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A082014 (1 + n) : ℚ) / (n + 1 : ℚ)

end

end A082015.P12262092699072630757

/-!
# A082017: First row of square array T(n,k) with T(1,1) = 1 where antidiagonals are filled alternating upwards and downwards with the smallest number not already used such that the n-th antidiagonal sum is a multiple of n.

The programs for A082017, there is no canonical definition to state claims against.
-/

/-! ## A082017.P17993800304041696585

`A074134(n+1)+A074136(n+1)-A082018(n+1)`
-/

namespace A082017.P17993800304041696585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074134 (n + 1) + (A074136 (n + 1) - A082018 (n + 1))

end

end A082017.P17993800304041696585

/-! ## A082017.P13751474957967358864

`A074135(∑[n+2]-1-lcm(2, n))`
-/

namespace A082017.P13751474957967358864
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074135 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1 - (Nat.lcm 2 n : ℤ)).toNat

end

end A082017.P13751474957967358864

/-!
# A082018: First column of square array T(n,k) with T(1,1) = 1 where antidiagonals are filled alternating upwards and downwards with the smallest number not already used such that the n-th antidiagonal sum is a multiple of n.

The programs for A082018, there is no canonical definition to state claims against.
-/

/-! ## A082018.P3097751764872889356

`A074134(n+1)+A074136(n+1)-A082017(n+1)`
-/

namespace A082018.P3097751764872889356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074134 (n + 1) + (A074136 (n + 1) - A082017 (n + 1))

end

end A082018.P3097751764872889356

/-! ## A082018.P11099448151146646104

`A082017(n+2)-or(1, n+1)`
-/

namespace A082018.P11099448151146646104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082017 (n + 2) - (Nat.lor 1 (n + 1) : ℤ)

end

end A082018.P11099448151146646104

/-! ## A082018.P4536279197197781906

`A082017(n+2)-A109613(n+1)`
-/

namespace A082018.P4536279197197781906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082017 (n + 2) - A109613 (n + 1)

end

end A082018.P4536279197197781906

/-! ## A082018.P501360882377548209

`A082017(n+2)-(A000034(n)+n)`
-/

namespace A082018.P501360882377548209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082017 (n + 2) - (A000034 n + (n : ℤ))

end

end A082018.P501360882377548209

/-! ## A082018.P3609911044706300284

`A082017(n+2)-A005408(round(n/2))`
-/

namespace A082018.P3609911044706300284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082017 (n + 2) - A005408 (SequenceMachineLib.roundAway ((n : ℚ) / 2)).toNat

end

end A082018.P3609911044706300284

/-! ## A082018.P15814084301178615258

`A082017(n+2)-(A000035(n)+1+n)`
-/

namespace A082018.P15814084301178615258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082017 (n + 2) - (A000035 n + 1 + (n : ℤ))

end

end A082018.P15814084301178615258

/-! ## A082018.P15443521586981429738

`A082017(n+2)-A004525(Δ[A005563(n)])`
-/

namespace A082018.P15443521586981429738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005563 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082017 (n + 2) - A004525 (f1 (n + 1) - f1 n).toNat

end

end A082018.P15443521586981429738

/-! ## A082018.P5848393821923951153

`A074135(A131179(n+1))`
-/

namespace A082018.P5848393821923951153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074135 (A131179 (n + 1)).toNat

end

end A082018.P5848393821923951153

/-! ## A082018.P1351951547216052991

`A083920(A082017(n+2))`
-/

namespace A082018.P1351951547216052991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083920 (A082017 (n + 2)).toNat

end

end A082018.P1351951547216052991

/-!
# A082019: Diagonal of square array T(n,k) with T(1,1) = 1 where antidiagonals are filled alternating upwards and downwards with the smallest number not already used such that the n-th antidiagonal sum is a multiple of n.

The programs for A082019, the canonical program `A082019.P8023442530786272007` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082019 has offset 1).

The definition of A082019 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A082019.P10869088368135761294

`∑[4*n]+A132141(n+1)%2`
-/

namespace A082019.P10869088368135761294
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + Int.tmod (A132141 (n + 1)) 2

end

end A082019.P10869088368135761294

namespace A082019

/-- `∑[4*n]+A132141(n+1)%2` -/
def P10869088368135761294.Spec : Prop :=
  ∀ n, P10869088368135761294.a n = A082019 (n + 1)

end A082019

/-! ## A082019.P8023442530786272007

`∑[4*n]+1-A157671(n+1)%2`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A082019

/-- `∑[4*n]+1-A157671(n+1)%2` -/
def P8023442530786272007.Spec : Prop :=
  ∀ n, P8023442530786272007.a n = A082019 (n + 1)

theorem P8023442530786272007.correct : P8023442530786272007.Spec := by
  intro n
  simp only [A082019, Nat.add_sub_cancel]

end A082019

/-! ## A082019.P11567737625927914405

`A000035(A132141(n+1))+∑[4*n]`
-/

namespace A082019.P11567737625927914405
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A132141 (n + 1)).toNat + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A082019.P11567737625927914405

namespace A082019

/-- `A000035(A132141(n+1))+∑[4*n]` -/
def P11567737625927914405.Spec : Prop :=
  ∀ n, P11567737625927914405.a n = A082019 (n + 1)

end A082019

/-! ## A082019.P9990333564777797806

`A000035(A297251(n+1))+∑[4*n]`
-/

namespace A082019.P9990333564777797806
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A297251 (n + 1)).toNat + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A082019.P9990333564777797806

namespace A082019

/-- `A000035(A297251(n+1))+∑[4*n]` -/
def P9990333564777797806.Spec : Prop :=
  ∀ n, P9990333564777797806.a n = A082019 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9990333564777797806.correct : P9990333564777797806.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082019] [A082019.P9990333564777797806.f1, A082019.P9990333564777797806.a, A082019.P8023442530786272007.f1, A082019.P8023442530786272007.a] [A000035, A000035.P2023072528413494694.a, A157671, A157671.P16167228879042950369.f1, A157671.P16167228879042950369.f2, A157671.P16167228879042950369.a, A297251, A297251.P6344271933404297145.a]

end A082019

/-! ## A082019.P1143576994256820171

`A074135(∑[4*n]+1)`
-/

namespace A082019.P1143576994256820171
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074135 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A082019.P1143576994256820171

namespace A082019

/-- `A074135(∑[4*n]+1)` -/
def P1143576994256820171.Spec : Prop :=
  ∀ n, P1143576994256820171.a n = A082019 (n + 1)

end A082019

/-!
# A082022: In the following square array A(i,j) = Least Common Multiple of i and j. Sequence contains the product of the terms of the n-th antidiagonal.

The programs for A082022, there is no canonical definition to state claims against.
-/

/-! ## A082022.P6736324497289371181

`n!*A119619(n+1)`
-/

namespace A082022.P6736324497289371181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A119619 (n + 1)

end

end A082022.P6736324497289371181

/-! ## A082022.P2310342681891493066

`A000142(n)*A119619(n+1)`
-/

namespace A082022.P2310342681891493066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n * A119619 (n + 1)

end

end A082022.P2310342681891493066

/-! ## A082022.P3888682528981804041

`A001044(n)/A051190(n+1)`
-/

namespace A082022.P3888682528981804041
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001044 n : ℚ) / (A051190 (n + 1) : ℚ)

end

end A082022.P3888682528981804041

/-! ## A082022.P11156380666996199942

`A000142(n)²/A051190(n+1)`
-/

namespace A082022.P11156380666996199942
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000142 n ^ 2 : ℚ) / (A051190 (n + 1) : ℚ)

end

end A082022.P11156380666996199942

/-!
# A082023: Number of partitions of n into 2 parts which are not relatively prime.

The programs for A082023, the canonical program `A082023.P820682903743471019` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082023 has offset 0).

The definition of A082023 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A082023.P3596355064621491317

`floor(∑{d}[n, A062790(#)]/2)`
-/

namespace A082023.P3596355064621491317
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ d ∈ Nat.divisors (f1 n), A062790 d : ℤ) : ℚ) / 2⌋

end

end A082023.P3596355064621491317

namespace A082023

/-- `floor(∑{d}[n, A062790(#)]/2)` -/
def P3596355064621491317.Spec : Prop :=
  ∀ n, P3596355064621491317.a n = A082023 n

end A082023

/-! ## A082023.P10366677187291183570

`floor(A051953(abs(1-n)+1)/2)`
-/

namespace A082023.P10366677187291183570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A051953 (|1 - (n : ℤ)| + 1).toNat : ℚ) / 2⌋

end

end A082023.P10366677187291183570

namespace A082023

/-- `floor(A051953(abs(1-n)+1)/2)` -/
def P10366677187291183570.Spec : Prop :=
  ∀ n, P10366677187291183570.a n = A082023 n

end A082023

/-! ## A082023.P820682903743471019

`ceil(A016035(abs(1-n)+1)/2)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A082023

/-- `ceil(A016035(abs(1-n)+1)/2)` -/
def P820682903743471019.Spec : Prop :=
  ∀ n, P820682903743471019.a n = A082023 n

theorem P820682903743471019.correct : P820682903743471019.Spec := by
  intro n
  simp only [A082023]

end A082023

/-! ## A082023.P10186749554822604946

`ceil(A219428(1+abs(1-n))/2)`
-/

namespace A082023.P10186749554822604946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A219428 (1 + |1 - (n : ℤ)|).toNat : ℚ) / 2⌉

end

end A082023.P10186749554822604946

namespace A082023

/-- `ceil(A219428(1+abs(1-n))/2)` -/
def P10186749554822604946.Spec : Prop :=
  ∀ n, P10186749554822604946.a n = A082023 n

end A082023

/-! ## A082023.P5690008174270159245

`A065033(A062830(n))-1`
-/

namespace A082023.P5690008174270159245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A062830 n).toNat - 1

end

end A082023.P5690008174270159245

namespace A082023

/-- `A065033(A062830(n))-1` -/
def P5690008174270159245.Spec : Prop :=
  ∀ n, P5690008174270159245.a n = A082023 n

end A082023

/-! ## A082023.P15818993710715259224

`A004526(∑{d}[n, A062790(#)])`
-/

namespace A082023.P15818993710715259224
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (∑ d ∈ Nat.divisors (f1 n), A062790 d).toNat

end

end A082023.P15818993710715259224

namespace A082023

/-- `A004526(∑{d}[n, A062790(#)])` -/
def P15818993710715259224.Spec : Prop :=
  ∀ n, P15818993710715259224.a n = A082023 n

end A082023

/-! ## A082023.P9934466801735696184

`∑{#}[floor(n/2)-1, 1-floor(1/gcd(#+1, n))]`
-/

namespace A082023.P9934466801735696184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (1 - ⌊1 / (Nat.gcd (k + 1) n : ℚ)⌋)

end

end A082023.P9934466801735696184

namespace A082023

/-- `∑{#}[floor(n/2)-1, 1-floor(1/gcd(#+1, n))]` -/
def P9934466801735696184.Spec : Prop :=
  ∀ n, P9934466801735696184.a n = A082023 n

end A082023

/-! ## A082023.P9817754089888324021

`A140106(2-A225530(n)+n)`
-/

namespace A082023.P9817754089888324021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140106 (2 - A225530 n + (n : ℤ)).toNat

end

end A082023.P9817754089888324021

namespace A082023

/-- `A140106(2-A225530(n)+n)` -/
def P9817754089888324021.Spec : Prop :=
  ∀ n, P9817754089888324021.a n = A082023 n

end A082023

/-!
# A082024: Number of partitions of n into 3 parts which have common divisors.

The programs for A082024, there is no canonical definition to state claims against.
-/

/-! ## A082024.P3385201717099028005

`A337599(n%A327766(n))`
-/

namespace A082024.P3385201717099028005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337599 (Int.tmod (n : ℤ) (A327766 n)).toNat

end

end A082024.P3385201717099028005

/-! ## A082024.P13828670635647485084

`C(A337599(n), A327000(A055672(n)))`
-/

namespace A082024.P13828670635647485084
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A337599 n).toNat (A327000 (A055672 n).toNat).toNat

end

end A082024.P13828670635647485084

/-! ## A082024.P6923584032379714534

`A337599(n)-A102683(A188832(n+1))`
-/

namespace A082024.P6923584032379714534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337599 n - A102683 (A188832 (n + 1)).toNat

end

end A082024.P6923584032379714534

/-! ## A082024.P7894980826348195316

`A337599(n)%A000010(A298422(n+1))`
-/

namespace A082024.P7894980826348195316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A337599 n) (A000010 (A298422 (n + 1)).toNat)

end

end A082024.P7894980826348195316

/-! ## A082024.P4847127788321482913

`A337599(n)-A275926(A381075(3*(n+1)))`
-/

namespace A082024.P4847127788321482913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337599 n - A275926 (A381075 (3 * (n + 1))).toNat

end

end A082024.P4847127788321482913

/-!
# A082028: Expansion of exp(x)*(1+x)/(1-x)^2.

The programs for A082028, there is no canonical definition to state claims against.
-/

/-! ## A082028.P8983982412501933649

`Δ[∑{#}[n, n!/#!*#]]+n!*∑[∑[n/n!]]`
-/

namespace A082028.P8983982412501933649
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), (Nat.factorial n : ℚ) / (Nat.factorial k : ℚ) * (k : ℚ)

def f4 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (Nat.factorial n : ℚ)

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (Nat.factorial n : ℚ) * (∑ j ∈ Finset.range (n + 1), f3 j)

end

end A082028.P8983982412501933649

/-! ## A082028.P14013685285448068713

`∑{#}[n, C(n, #)*#!*#]+Δ[∑{#}[n, n!/#!*#]]`
-/

namespace A082028.P14013685285448068713
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f3 n + 1), (Nat.factorial n : ℚ) / (Nat.factorial k : ℚ) * (k : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k * Nat.factorial k * k : ℕ) : ℚ) + (f2 (n + 1) - f2 n)

end

end A082028.P14013685285448068713

/-! ## A082028.P6218790677753226879

`∑{#}[n, n!/#!*(n-#)]+Δ[∑{#}[n, n!/#!*#]]`
-/

namespace A082028.P6218790677753226879
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f3 n + 1), (Nat.factorial n : ℚ) / (Nat.factorial k : ℚ) * (k : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.factorial n : ℚ) / (Nat.factorial k : ℚ) * ((n : ℤ) - (k : ℤ) : ℚ) + (f2 (n + 1) - f2 n)

end

end A082028.P6218790677753226879

/-! ## A082028.P14438904606114075117

`2+(2*n-1)*A000522(n)`
-/

namespace A082028.P14438904606114075117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + ((2 * n : ℤ) - 1) * A000522 n

end

end A082028.P14438904606114075117

/-! ## A082028.P16787775928474621850

`A093964(n)+floor(Δ[e*n!])+1`
-/

namespace A082028.P16787775928474621850
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp 1 * (Nat.factorial n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093964 n + (⌊f1 (n + 1) - f1 n⌋ + 1)

end

end A082028.P16787775928474621850

/-! ## A082028.P148525589020810035

`A001339(n)+n!*∑[∑[n/n!]]`
-/

namespace A082028.P148525589020810035
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (Nat.factorial n : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001339 n : ℚ) + (Nat.factorial n : ℚ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A082028.P148525589020810035

/-! ## A082028.P11582318092540704027

`Δ[A007526(n)]+n!*∑[∑[n/n!]]`
-/

namespace A082028.P11582318092540704027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007526 n

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (Nat.factorial n : ℚ)

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) + (Nat.factorial n : ℚ) * (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A082028.P11582318092540704027

/-! ## A082028.P6956697729596496987

`A093964(n)+A001339(n)`
-/

namespace A082028.P6956697729596496987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093964 n + A001339 n

end

end A082028.P6956697729596496987

/-! ## A082028.P4289935875307190423

`A093964(n)+Δ[A000522(n)]`
-/

namespace A082028.P4289935875307190423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000522 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093964 n + (f1 (n + 1) - f1 n)

end

end A082028.P4289935875307190423

/-! ## A082028.P10157182394648837649

`A093964(n)+Δ[A007526(n)]`
-/

namespace A082028.P10157182394648837649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093964 n + (f1 (n + 1) - f1 n)

end

end A082028.P10157182394648837649

/-!
# A082029: Expansion of exp(2*x)*(1+x)/(1-x)^2.

The programs for A082029, there is no canonical definition to state claims against.
-/

/-! ## A082029.P10953579408181564552

`2*A081923(n)-A010842(n)`
-/

namespace A082029.P10953579408181564552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A081923 n - A010842 n

end

end A082029.P10953579408181564552

/-! ## A082029.P14267859482883910814

`A066534(n)+A010842(n)+n*a(n-1)` with `a(0)=1`
-/

namespace A082029.P14267859482883910814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A066534 n + (A010842 n + (n : ℤ) * a (n - 1))

end

end A082029.P14267859482883910814

/-!
# A082030: Expansion of e.g.f. exp(x)/(1-x)^3.

The programs for A082030, the canonical program `A082030.P1258226744096547734` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082030 has offset 0).

The definition of A082030 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A082030.P14298876311784717991

`∑{#}[n, C(n, #)*(#+2)!/2]`
-/

namespace A082030.P14298876311784717991
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k * Nat.factorial (k + 2) : ℚ) / 2

end

end A082030.P14298876311784717991

namespace A082030

/-- `∑{#}[n, C(n, #)*(#+2)!/2]` -/
def P14298876311784717991.Spec : Prop :=
  ∀ n, P14298876311784717991.a n = (A082030 n : ℚ)

end A082030

/-! ## A082030.P6546667298711967629

`A001340(n)/2`
-/

namespace A082030.P6546667298711967629
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001340 n : ℚ) / 2

end

end A082030.P6546667298711967629

namespace A082030

/-- `A001340(n)/2` -/
def P6546667298711967629.Spec : Prop :=
  ∀ n, P6546667298711967629.a n = (A082030 n : ℚ)

end A082030

/-! ## A082030.P13693399820808109894

`∑{#}[n, A046716(C(n+1, 2)+#)*3^(n-#)]`
-/

namespace A082030.P13693399820808109894
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (A046716 (Nat.choose (n + 1) 2 + k) : ℚ) * (3 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A082030.P13693399820808109894

namespace A082030

/-- `∑{#}[n, A046716(C(n+1, 2)+#)*3^(n-#)]` -/
def P13693399820808109894.Spec : Prop :=
  ∀ n, P13693399820808109894.a n = (A082030 n : ℚ)

end A082030

/-! ## A082030.P1258226744096547734

`(n*(n²+n+1)*a(n-1)+1)/(n²-n+1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A082030

/-- `(n*(n²+n+1)*a(n-1)+1)/(n²-n+1)` -/
def P1258226744096547734.Spec : Prop :=
  ∀ n, P1258226744096547734.a n = (A082030 n : ℚ)

end A082030

/-! ## A082030.P371070483905884857

`∑{#}[n, C(n, #)*(#+1)^(#+1)*(-#)^(n-#)]`
-/

namespace A082030.P371070483905884857
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k * (k + 1) ^ (k + 1) : ℚ) * (-(k : ℤ) : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A082030.P371070483905884857

namespace A082030

/-- `∑{#}[n, C(n, #)*(#+1)^(#+1)*(-#)^(n-#)]` -/
def P371070483905884857.Spec : Prop :=
  ∀ n, P371070483905884857.a n = (A082030 n : ℚ)

end A082030

/-! ## A082030.P17593091075147010883

`Δ[floor(Δ[e*n!])/2]`
-/

namespace A082030.P17593091075147010883
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp 1 * (Nat.factorial n : ℝ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌊f2 (n + 1) - f2 n⌋ : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082030.P17593091075147010883

namespace A082030

/-- `Δ[floor(Δ[e*n!])/2]` -/
def P17593091075147010883.Spec : Prop :=
  ∀ n, P17593091075147010883.a n = (A082030 n : ℚ)

end A082030

/-! ## A082030.P1894730885354439706

`∑{#}[n, C(n, #)*(#+2)!/2]`
-/

namespace A082030.P1894730885354439706
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℚ) * ((Nat.factorial (k + 2) : ℚ) / 2)

end

end A082030.P1894730885354439706

namespace A082030

/-- `∑{#}[n, C(n, #)*(#+2)!/2]` -/
def P1894730885354439706.Spec : Prop :=
  ∀ n, P1894730885354439706.a n = (A082030 n : ℚ)

end A082030

/-! ## A082030.P12180690609031400084

`∏[n+3-(n-1)/a(n-1)]` with `a(0)=1`
-/

namespace A082030.P12180690609031400084
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (n + 3 : ℚ) - ((n : ℤ) - 1 : ℚ) / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A082030.P12180690609031400084

namespace A082030

/-- `∏[n+3-(n-1)/a(n-1)]` -/
def P12180690609031400084.Spec : Prop :=
  ∀ n, P12180690609031400084.a n = (A082030 n : ℚ)

end A082030

/-! ## A082030.P13693896733825244077

`Δ[A036919(n)]`
-/

namespace A082030.P13693896733825244077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036919 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082030.P13693896733825244077

namespace A082030

/-- `Δ[A036919(n)]` -/
def P13693896733825244077.Spec : Prop :=
  ∀ n, P13693896733825244077.a n = A082030 n

end A082030

/-! ## A082030.P3704285099899400460

`Δ[Δ[A038155(n)]]`
-/

namespace A082030.P3704285099899400460
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038155 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082030.P3704285099899400460

namespace A082030

/-- `Δ[Δ[A038155(n)]]` -/
def P3704285099899400460.Spec : Prop :=
  ∀ n, P3704285099899400460.a n = A082030 n

end A082030

/-!
# A082031: Expansion of e.g.f. exp(2*x)/(1-x)^3.

The programs for A082031, the canonical program `A082031.P6631583927189217085` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082031 has offset 0).

The definition of A082031 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A082031.P6631583927189217085

`1/2*∑{#}[n, (#+2)!*C(n, #)*2^(n-#)]`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A082031

/-- `1/2*∑{#}[n, (#+2)!*C(n, #)*2^(n-#)]` -/
def P6631583927189217085.Spec : Prop :=
  ∀ n, P6631583927189217085.a n = (A082031 n : ℚ)

end A082031

/-! ## A082031.P9738912139487662617

`A081923(n)+n*a(n-1)` with `a(0)=1`
-/

namespace A082031.P9738912139487662617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A081923 n + (n : ℤ) * a (n - 1)

end

end A082031.P9738912139487662617

namespace A082031

/-- `A081923(n)+n*a(n-1)` -/
def P9738912139487662617.Spec : Prop :=
  ∀ n, P9738912139487662617.a n = A082031 n

end A082031

/-! ## A082031.P4801380554993330467

`A081923(n+1)/2-A081923(n)`
-/

namespace A082031.P4801380554993330467
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A081923 (n + 1) : ℚ) / 2 - (A081923 n : ℚ)

end

end A082031.P4801380554993330467

namespace A082031

/-- `A081923(n+1)/2-A081923(n)` -/
def P4801380554993330467.Spec : Prop :=
  ∀ n, P4801380554993330467.a n = (A082031 n : ℚ)

end A082031

/-! ## A082031.P14350452985522649282

`Δ[Δ[A193658(n)/2]]`
-/

namespace A082031.P14350452985522649282
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193658 n : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082031.P14350452985522649282

namespace A082031

/-- `Δ[Δ[A193658(n)/2]]` -/
def P14350452985522649282.Spec : Prop :=
  ∀ n, P14350452985522649282.a n = (A082031 n : ℚ)

end A082031

/-!
# A082032: Expansion of e.g.f.: exp(2*x)/(1-2*x).

The programs for A082032, the canonical program `A082032.P9227803161975649599` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082032 has offset 0).

The definition of A082032 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A082032.P9227803161975649599

`2^n*A000522(n)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A082032

/-- `2^n*A000522(n)` -/
def P9227803161975649599.Spec : Prop :=
  ∀ n, P9227803161975649599.a n = A082032 n

theorem P9227803161975649599.correct : P9227803161975649599.Spec := by
  intro n
  simp only [A082032]

end A082032

/-! ## A082032.P946433497160004002

`∑{#}[n, 2^n/#!]*n!`
-/

namespace A082032.P946433497160004002
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), (2 ^ n : ℚ) / (Nat.factorial k : ℚ)) * (Nat.factorial n : ℚ)

end

end A082032.P946433497160004002

namespace A082032

/-- `∑{#}[n, 2^n/#!]*n!` -/
def P946433497160004002.Spec : Prop :=
  ∀ n, P946433497160004002.a n = (A082032 n : ℚ)

end A082032

/-! ## A082032.P8934024407982048296

`n!*∑[1/n!]*2^n`
-/

namespace A082032.P8934024407982048296
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (Nat.factorial n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) * (∑ j ∈ Finset.range (n + 1), f1 j) * (2 ^ n : ℚ)

end

end A082032.P8934024407982048296

namespace A082032

/-- `n!*∑[1/n!]*2^n` -/
def P8934024407982048296.Spec : Prop :=
  ∀ n, P8934024407982048296.a n = (A082032 n : ℚ)

end A082032

/-! ## A082032.P17901248625233427223

`∑{#}[n, C(n, #)*#!*2^n]`
-/

namespace A082032.P17901248625233427223
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k * Nat.factorial k * 2 ^ n

end

end A082032.P17901248625233427223

namespace A082032

/-- `∑{#}[n, C(n, #)*#!*2^n]` -/
def P17901248625233427223.Spec : Prop :=
  ∀ n, (P17901248625233427223.a n : ℤ) = A082032 n

end A082032

/-! ## A082032.P17957161666943147532

`2*a(n-1)*n+2^n` with `a(0)=1`
-/

namespace A082032.P17957161666943147532
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * (a (n - 1) * n) + 2 ^ n

end

end A082032.P17957161666943147532

namespace A082032

/-- `2*a(n-1)*n+2^n` -/
def P17957161666943147532.Spec : Prop :=
  ∀ n, (P17957161666943147532.a n : ℤ) = A082032 n

end A082032

/-! ## A082032.P4363547569124946049

`2^n+a(n-1)/n^-1+a(n-1)/tan(acot(n))` with `a(0)=1`
-/

namespace A082032.P4363547569124946049
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1] fun n a =>
  (2 ^ n : ℝ) + (a (n - 1) / ((n : ℚ) ^ (-1 : ℤ) : ℝ) + a (n - 1) / Real.tan (SequenceMachineLib.acot (n : ℝ)))

end

end A082032.P4363547569124946049

namespace A082032

/-- `2^n+a(n-1)/n^-1+a(n-1)/tan(acot(n))` -/
def P4363547569124946049.Spec : Prop :=
  ∀ n, P4363547569124946049.a n = (A082032 n : ℝ)

end A082032

/-! ## A082032.P12503895760224884246

`2^n*A143409(∑[n])`
-/

namespace A082032.P12503895760224884246
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A143409 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A082032.P12503895760224884246

namespace A082032

/-- `2^n*A143409(∑[n])` -/
def P12503895760224884246.Spec : Prop :=
  ∀ n, P12503895760224884246.a n = A082032 n

end A082032

/-! ## A082032.P9380552042505153348

`2^n*Δ[A002104(n)]`
-/

namespace A082032.P9380552042505153348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002104 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (f1 (n + 1) - f1 n)

end

end A082032.P9380552042505153348

namespace A082032

/-- `2^n*Δ[A002104(n)]` -/
def P9380552042505153348.Spec : Prop :=
  ∀ n, P9380552042505153348.a n = A082032 n

end A082032

/-! ## A082032.P14191229032039994942

`2^n*record[A143409(n)]`
-/

namespace A082032.P14191229032039994942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143409 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A082032.P14191229032039994942

namespace A082032

/-- `2^n*record[A143409(n)]` -/
def P14191229032039994942.Spec : Prop :=
  ∀ n, P14191229032039994942.a n = A082032 n

end A082032

/-! ## A082032.P2130541309713989054

`∑{#}[n, A046716(C(n+1, 2)+#)*2^n]`
-/

namespace A082032.P2130541309713989054
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A046716 (Nat.choose (n + 1) 2 + k) * (2 ^ n : ℤ)

end

end A082032.P2130541309713989054

namespace A082032

/-- `∑{#}[n, A046716(C(n+1, 2)+#)*2^n]` -/
def P2130541309713989054.Spec : Prop :=
  ∀ n, P2130541309713989054.a n = A082032 n

end A082032

/-!
# A082033: a(n) = (3*n + 1)*n!.

The programs for A082033, the canonical program `A082033.P11367952999440619249` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082033 has offset 0).

The definition of A082033 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(3*n+1)*n!` (program `A082033.P11367952999440619249`, by `A082033.P11367952999440619249.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A082033.P11367952999440619249

`(3*n+1)*n!`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A082033

/-- `(3*n+1)*n!` -/
def P11367952999440619249.Spec : Prop :=
  ∀ n, (P11367952999440619249.a n : ℤ) = A082033 n

theorem P11367952999440619249.correct : P11367952999440619249.Spec := by
  intro n
  simp only [A082033]

end A082033

/-! ## A082033.P12223943032463516395

`∑{#}[1, (3*n)^#*n!]`
-/

namespace A082033.P12223943032463516395
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (3 * n) ^ k * Nat.factorial n

end

end A082033.P12223943032463516395

namespace A082033

/-- `∑{#}[1, (3*n)^#*n!]` -/
def P12223943032463516395.Spec : Prop :=
  ∀ n, (P12223943032463516395.a n : ℤ) = A082033 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12223943032463516395.correct : P12223943032463516395.Spec := by
  sequence_tactic Tactics.keepers_merged [A082033] [A082033.P12223943032463516395.f1, A082033.P12223943032463516395.a, A082033.P11367952999440619249.a] []

end A082033

/-! ## A082033.P2043059027378393197

`Δ[-∏[n-C(2, n+2)]]+Δ[n!]+(n+1)!`
-/

namespace A082033.P2043059027378393197
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.choose 2 (n + 2) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∏ j ∈ Finset.range (n + 1), f2 j)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + ((f3 (n + 1) : ℤ) - (f3 n : ℤ) + (Nat.factorial (n + 1) : ℤ))

end

end A082033.P2043059027378393197

namespace A082033

/-- `Δ[-∏[n-C(2, n+2)]]+Δ[n!]+(n+1)!` -/
def P2043059027378393197.Spec : Prop :=
  ∀ n, P2043059027378393197.a n = A082033 n

end A082033

/-! ## A082033.P16883456584642250485

`(2*n+1)*a(n-1)-(n-1)*((n+2)*a(n-2)-(n-2)*a(n-3))` with `a(0)=1, a(1)=4, a(2)=14`
-/

namespace A082033.P16883456584642250485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 14] fun n a =>
  (2 * n + 1 : ℤ) * a (n - 1) - ((n : ℤ) - 1) * ((n + 2 : ℤ) * a (n - 2) - ((n : ℤ) - 2) * a (n - 3))

end

end A082033.P16883456584642250485

namespace A082033

/-- `(2*n+1)*a(n-1)-(n-1)*((n+2)*a(n-2)-(n-2)*a(n-3))` -/
def P16883456584642250485.Spec : Prop :=
  ∀ n, P16883456584642250485.a n = A082033 n

end A082033

/-! ## A082033.P15038019668106740050

`A052673(n)+n!`
-/

namespace A082033.P15038019668106740050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052673 n + (Nat.factorial n : ℤ)

end

end A082033.P15038019668106740050

namespace A082033

/-- `A052673(n)+n!` -/
def P15038019668106740050.Spec : Prop :=
  ∀ n, P15038019668106740050.a n = A082033 n

/-- Found by the tactic `unfold_references`. -/
theorem P15038019668106740050.correct : P15038019668106740050.Spec := by
  intro n
  simp only [A082033, Nat.add_sub_cancel, A082033.P15038019668106740050.a, A082033.P11367952999440619249.a, A052673, A052673.P12155012864637387162.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082033

/-! ## A082033.P7687868241479718022

`n!*A016777(n)`
-/

namespace A082033.P7687868241479718022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A016777 n

end

end A082033.P7687868241479718022

namespace A082033

/-- `n!*A016777(n)` -/
def P7687868241479718022.Spec : Prop :=
  ∀ n, P7687868241479718022.a n = A082033 n

/-- Found by the tactic `unfold_references`. -/
theorem P7687868241479718022.correct : P7687868241479718022.Spec := by
  intro n
  simp only [A082033, Nat.add_sub_cancel, A082033.P7687868241479718022.a, A082033.P11367952999440619249.a, A016777, A016777.P9931792138852554157.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082033

/-! ## A082033.P8664275511701501830

`A007680(n)+Δ[n!]`
-/

namespace A082033.P8664275511701501830
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007680 n + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A082033.P8664275511701501830

namespace A082033

/-- `A007680(n)+Δ[n!]` -/
def P8664275511701501830.Spec : Prop :=
  ∀ n, P8664275511701501830.a n = A082033 n

end A082033

/-! ## A082033.P69049082045062076

`Δ[A052560(n)]+n!`
-/

namespace A082033.P69049082045062076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052560 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (Nat.factorial n : ℤ)

end

end A082033.P69049082045062076

namespace A082033

/-- `Δ[A052560(n)]+n!` -/
def P69049082045062076.Spec : Prop :=
  ∀ n, P69049082045062076.a n = A082033 n

end A082033

/-! ## A082033.P6032438021904958997

`3*A001563(n)+n!`
-/

namespace A082033.P6032438021904958997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A001563 n + (Nat.factorial n : ℤ)

end

end A082033.P6032438021904958997

namespace A082033

/-- `3*A001563(n)+n!` -/
def P6032438021904958997.Spec : Prop :=
  ∀ n, P6032438021904958997.a n = A082033 n

/-- Found by the tactic `unfold_references`. -/
theorem P6032438021904958997.correct : P6032438021904958997.Spec := by
  intro n
  simp only [A082033, Nat.add_sub_cancel, A082033.P6032438021904958997.a, A082033.P11367952999440619249.a, A001563, A001563.P7265670906522758193.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082033

/-! ## A082033.P17706020883048224325

`A007680(n)+A001563(n)`
-/

namespace A082033.P17706020883048224325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007680 n + A001563 n

end

end A082033.P17706020883048224325

namespace A082033

/-- `A007680(n)+A001563(n)` -/
def P17706020883048224325.Spec : Prop :=
  ∀ n, P17706020883048224325.a n = A082033 n

/-- Found by the tactic `unfold_references`. -/
theorem P17706020883048224325.correct : P17706020883048224325.Spec := by
  intro n
  simp only [A082033, Nat.add_sub_cancel, A082033.P17706020883048224325.a, A082033.P11367952999440619249.a, A001563, A001563.P7265670906522758193.a, A007680, A007680.P14662614683744922745.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082033

/-!
# A082034: a(n) = (4*n + 1)*n!.

The programs for A082034, the canonical program `A082034.P13351584392463274094` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082034 has offset 0).

The definition of A082034 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(4*n+1)*n!` (program `A082034.P13351584392463274094`, by `A082034.P13351584392463274094.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A082034.P13351584392463274094

`(4*n+1)*n!`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A082034

/-- `(4*n+1)*n!` -/
def P13351584392463274094.Spec : Prop :=
  ∀ n, (P13351584392463274094.a n : ℤ) = A082034 n

theorem P13351584392463274094.correct : P13351584392463274094.Spec := by
  intro n
  simp only [A082034]

end A082034

/-! ## A082034.P13519242776788945721

`n!*or(1, 4*n)`
-/

namespace A082034.P13519242776788945721
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n * Nat.lor 1 (4 * n)

end

end A082034.P13519242776788945721

namespace A082034

/-- `n!*or(1, 4*n)` -/
def P13519242776788945721.Spec : Prop :=
  ∀ n, (P13519242776788945721.a n : ℤ) = A082034 n

end A082034

/-! ## A082034.P8974206703307905811

`n!*xor(1, 4*n)`
-/

namespace A082034.P8974206703307905811
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n * Nat.xor 1 (4 * n)

end

end A082034.P8974206703307905811

namespace A082034

/-- `n!*xor(1, 4*n)` -/
def P8974206703307905811.Spec : Prop :=
  ∀ n, (P8974206703307905811.a n : ℤ) = A082034 n

end A082034

/-! ## A082034.P11784567319615432550

`n!*Δ[C(2*n, 2)]`
-/

namespace A082034.P11784567319615432550
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A082034.P11784567319615432550

namespace A082034

/-- `n!*Δ[C(2*n, 2)]` -/
def P11784567319615432550.Spec : Prop :=
  ∀ n, P11784567319615432550.a n = A082034 n

/-- Found by the tactic `unfold_references`. -/
theorem P11784567319615432550.correct : P11784567319615432550.Spec := by
  intro n
  simp only [A082034, Nat.add_sub_cancel, A082034.P11784567319615432550.f1, A082034.P11784567319615432550.a, A082034.P13351584392463274094.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A082034

/-! ## A082034.P8194813302448706095

`∑{#}[1, C(4*n, #)*n!]`
-/

namespace A082034.P8194813302448706095
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (4 * n) k * Nat.factorial n

end

end A082034.P8194813302448706095

namespace A082034

/-- `∑{#}[1, C(4*n, #)*n!]` -/
def P8194813302448706095.Spec : Prop :=
  ∀ n, (P8194813302448706095.a n : ℤ) = A082034 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8194813302448706095.correct : P8194813302448706095.Spec := by
  sequence_tactic Tactics.keepers_merged [A082034] [A082034.P8194813302448706095.f1, A082034.P8194813302448706095.a, A082034.P13351584392463274094.a] []

end A082034

/-! ## A082034.P10787362963540037787

`(4*n+1)*∏[n+1]/(n+1)`
-/

namespace A082034.P10787362963540037787
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * n + 1 : ℚ) * (((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (n + 1 : ℚ))

end

end A082034.P10787362963540037787

namespace A082034

/-- `(4*n+1)*∏[n+1]/(n+1)` -/
def P10787362963540037787.Spec : Prop :=
  ∀ n, P10787362963540037787.a n = (A082034 n : ℚ)

end A082034

/-! ## A082034.P14243181426854804516

`A196532(n)-A288964(n)`
-/

namespace A082034.P14243181426854804516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196532 n - A288964 n

end

end A082034.P14243181426854804516

namespace A082034

/-- `A196532(n)-A288964(n)` -/
def P14243181426854804516.Spec : Prop :=
  ∀ n, P14243181426854804516.a n = A082034 n

end A082034

/-! ## A082034.P11351509652858111250

`A052673(n)+A000142(n+1)`
-/

namespace A082034.P11351509652858111250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052673 n + A000142 (n + 1)

end

end A082034.P11351509652858111250

namespace A082034

/-- `A052673(n)+A000142(n+1)` -/
def P11351509652858111250.Spec : Prop :=
  ∀ n, P11351509652858111250.a n = A082034 n

end A082034

/-! ## A082034.P16445849676882227531

`A052578(n+1)-A052560(n)`
-/

namespace A082034.P16445849676882227531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052578 (n + 1) - A052560 n

end

end A082034.P16445849676882227531

namespace A082034

/-- `A052578(n+1)-A052560(n)` -/
def P16445849676882227531.Spec : Prop :=
  ∀ n, P16445849676882227531.a n = A082034 n

end A082034

/-! ## A082034.P9809621709990328252

`A173321(n+1)-A173323(n)`
-/

namespace A082034.P9809621709990328252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173321 (n + 1) - A173323 n

end

end A082034.P9809621709990328252

namespace A082034

/-- `A173321(n+1)-A173323(n)` -/
def P9809621709990328252.Spec : Prop :=
  ∀ n, P9809621709990328252.a n = A082034 n

end A082034

/-!
# A082035: a(n) = (4n^2+2n+1) * n!.

The programs for A082035, the canonical program `A082035.P5427268236758019140` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082035 has offset 0).

The definition of A082035 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(4*n²+2*n+1)*n!` (program `A082035.P5427268236758019140`, by `A082035.P5427268236758019140.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A082035.P5427268236758019140

`(4*n²+2*n+1)*n!`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A082035

/-- `(4*n²+2*n+1)*n!` -/
def P5427268236758019140.Spec : Prop :=
  ∀ n, (P5427268236758019140.a n : ℤ) = A082035 n

theorem P5427268236758019140.correct : P5427268236758019140.Spec := by
  intro n
  simp only [A082035]

end A082035

/-! ## A082035.P2615047435089753458

`n!*A054569(n+1)`
-/

namespace A082035.P2615047435089753458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A054569 (n + 1)

end

end A082035.P2615047435089753458

namespace A082035

/-- `n!*A054569(n+1)` -/
def P2615047435089753458.Spec : Prop :=
  ∀ n, P2615047435089753458.a n = A082035 n

/-- Found by the tactic `unfold_references`. -/
theorem P2615047435089753458.correct : P2615047435089753458.Spec := by
  intro n
  simp only [A082035, Nat.add_sub_cancel, A082035.P2615047435089753458.a, A082035.P5427268236758019140.a, A054569, A054569.P15731719506517451756.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082035

/-! ## A082035.P5596996100778406939

`4*A002775(n)+A007680(n)`
-/

namespace A082035.P5596996100778406939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A002775 n + A007680 n

end

end A082035.P5596996100778406939

namespace A082035

/-- `4*A002775(n)+A007680(n)` -/
def P5596996100778406939.Spec : Prop :=
  ∀ n, P5596996100778406939.a n = A082035 n

/-- Found by the tactic `unfold_references`. -/
theorem P5596996100778406939.correct : P5596996100778406939.Spec := by
  intro n
  simp only [A082035, Nat.add_sub_cancel, A082035.P5596996100778406939.a, A082035.P5427268236758019140.a, A002775, A002775.P5567253749503335915.a, A007680, A007680.P14662614683744922745.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082035

/-! ## A082035.P7414275506563219306

`n!*record[or(1, n)²-n]`
-/

namespace A082035.P7414275506563219306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 n ^ 2 : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A082035.P7414275506563219306

namespace A082035

/-- `n!*record[or(1, n)²-n]` -/
def P7414275506563219306.Spec : Prop :=
  ∀ n, P7414275506563219306.a n = A082035 n

end A082035

/-! ## A082035.P1680089064739930658

`∑{#}[2, (2*n)^#*n!]`
-/

namespace A082035.P1680089064739930658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (2 * n) ^ k * Nat.factorial n

end

end A082035.P1680089064739930658

namespace A082035

/-- `∑{#}[2, (2*n)^#*n!]` -/
def P1680089064739930658.Spec : Prop :=
  ∀ n, (P1680089064739930658.a n : ℤ) = A082035 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1680089064739930658.correct : P1680089064739930658.Spec := by
  sequence_tactic Tactics.keepers_merged [A082035] [A082035.P1680089064739930658.f1, A082035.P1680089064739930658.a, A082035.P5427268236758019140.a] []

end A082035

/-! ## A082035.P6701038159499635588

`n!*or(1, (2*n+1)*2*n)`
-/

namespace A082035.P6701038159499635588
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n * Nat.lor 1 ((2 * n + 1) * (2 * n))

end

end A082035.P6701038159499635588

namespace A082035

/-- `n!*or(1, (2*n+1)*2*n)` -/
def P6701038159499635588.Spec : Prop :=
  ∀ n, (P6701038159499635588.a n : ℤ) = A082035 n

end A082035

/-! ## A082035.P2340395285155078735

`n!*xor(1, (2*n+1)*2*n)`
-/

namespace A082035.P2340395285155078735
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n * Nat.xor 1 ((2 * n + 1) * (2 * n))

end

end A082035.P2340395285155078735

namespace A082035

/-- `n!*xor(1, (2*n+1)*2*n)` -/
def P2340395285155078735.Spec : Prop :=
  ∀ n, (P2340395285155078735.a n : ℤ) = A082035 n

end A082035

/-! ## A082035.P17645276224332887626

`A082038(∑[n+3])`
-/

namespace A082035.P17645276224332887626
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082038 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A082035.P17645276224332887626

namespace A082035

/-- `A082038(∑[n+3])` -/
def P17645276224332887626.Spec : Prop :=
  ∀ n, P17645276224332887626.a n = A082035 n

end A082035

/-! ## A082035.P13705328674769932764

`n!+n!*A002378(2*n)`
-/

namespace A082035.P13705328674769932764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) + (Nat.factorial n : ℤ) * A002378 (2 * n)

end

end A082035.P13705328674769932764

namespace A082035

/-- `n!+n!*A002378(2*n)` -/
def P13705328674769932764.Spec : Prop :=
  ∀ n, P13705328674769932764.a n = A082035 n

/-- Found by the tactic `unfold_references`. -/
theorem P13705328674769932764.correct : P13705328674769932764.Spec := by
  intro n
  simp only [A082035, Nat.add_sub_cancel, A082035.P13705328674769932764.a, A082035.P5427268236758019140.a, A002378, A002378.P6342434596694243671.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082035

/-! ## A082035.P18186615258773659346

`((2*n)²+2*n+1)*A000142(n)`
-/

namespace A082035.P18186615258773659346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n) ^ 2 + (2 * n + 1) : ℤ) * A000142 n

end

end A082035.P18186615258773659346

namespace A082035

/-- `((2*n)²+2*n+1)*A000142(n)` -/
def P18186615258773659346.Spec : Prop :=
  ∀ n, P18186615258773659346.a n = A082035 n

/-- Found by the tactic `unfold_references`. -/
theorem P18186615258773659346.correct : P18186615258773659346.Spec := by
  intro n
  simp only [A082035, Nat.add_sub_cancel, A082035.P18186615258773659346.a, A082035.P5427268236758019140.a, A000142, A000142.P3272619076580183195.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082035

/-!
# A082036: a(n) = (9*n^2+3*n+1) * n!.

The programs for A082036, the canonical program `A082036.P16492465448424613186` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082036 has offset 0).

The definition of A082036 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(9*n²+3*n+1)*n!` (program `A082036.P16492465448424613186`, by `A082036.P16492465448424613186.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A082036.P16492465448424613186

`(9*n²+3*n+1)*n!`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A082036

/-- `(9*n²+3*n+1)*n!` -/
def P16492465448424613186.Spec : Prop :=
  ∀ n, (P16492465448424613186.a n : ℤ) = A082036 n

theorem P16492465448424613186.correct : P16492465448424613186.Spec := by
  intro n
  simp only [A082036]

end A082036

/-! ## A082036.P16210912964000741516

`n!*A082040(n)`
-/

namespace A082036.P16210912964000741516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A082040 n

end

end A082036.P16210912964000741516

namespace A082036

/-- `n!*A082040(n)` -/
def P16210912964000741516.Spec : Prop :=
  ∀ n, P16210912964000741516.a n = A082036 n

/-- Found by the tactic `unfold_references`. -/
theorem P16210912964000741516.correct : P16210912964000741516.Spec := by
  intro n
  simp only [A082036, Nat.add_sub_cancel, A082036.P16210912964000741516.a, A082036.P16492465448424613186.a, A082040, A082040.P13987900187150890134.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082036

/-! ## A082036.P11707125056877076064

`9*A002775(n)+3*A001563(n)+n!`
-/

namespace A082036.P11707125056877076064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A002775 n + 3 * A001563 n + (Nat.factorial n : ℤ)

end

end A082036.P11707125056877076064

namespace A082036

/-- `9*A002775(n)+3*A001563(n)+n!` -/
def P11707125056877076064.Spec : Prop :=
  ∀ n, P11707125056877076064.a n = A082036 n

/-- Found by the tactic `unfold_references`. -/
theorem P11707125056877076064.correct : P11707125056877076064.Spec := by
  intro n
  simp only [A082036, Nat.add_sub_cancel, A082036.P11707125056877076064.a, A082036.P16492465448424613186.a, A001563, A001563.P7265670906522758193.a, A002775, A002775.P5567253749503335915.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082036

/-! ## A082036.P480355820037526563

`∑{#}[2, (3*n)^#*n!]`
-/

namespace A082036.P480355820037526563
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (3 * n) ^ k * Nat.factorial n

end

end A082036.P480355820037526563

namespace A082036

/-- `∑{#}[2, (3*n)^#*n!]` -/
def P480355820037526563.Spec : Prop :=
  ∀ n, (P480355820037526563.a n : ℤ) = A082036 n

/-- Found by the tactic `keepers_merged`. -/
theorem P480355820037526563.correct : P480355820037526563.Spec := by
  sequence_tactic Tactics.keepers_merged [A082036] [A082036.P480355820037526563.f1, A082036.P480355820037526563.a, A082036.P16492465448424613186.a] []

end A082036

/-! ## A082036.P3718282961231919472

`n!*∑[a(n-1)+18]` with `a(0)=1, a(1)=12`
-/

namespace A082036.P3718282961231919472
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 12] fun n f1 =>
  f1 (n - 1) + 18

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A082036.P3718282961231919472

namespace A082036

/-- `n!*∑[a(n-1)+18]` -/
def P3718282961231919472.Spec : Prop :=
  ∀ n, (P3718282961231919472.a n : ℤ) = A082036 n

end A082036

/-! ## A082036.P13219164270026613212

`n!*∑[A019557(n)]`
-/

namespace A082036.P13219164270026613212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019557 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A082036.P13219164270026613212

namespace A082036

/-- `n!*∑[A019557(n)]` -/
def P13219164270026613212.Spec : Prop :=
  ∀ n, P13219164270026613212.a n = A082036 n

end A082036

/-! ## A082036.P17607308781354803565

`A000142(n)*A082040(n)`
-/

namespace A082036.P17607308781354803565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n * A082040 n

end

end A082036.P17607308781354803565

namespace A082036

/-- `A000142(n)*A082040(n)` -/
def P17607308781354803565.Spec : Prop :=
  ∀ n, P17607308781354803565.a n = A082036 n

/-- Found by the tactic `unfold_references`. -/
theorem P17607308781354803565.correct : P17607308781354803565.Spec := by
  intro n
  simp only [A082036, Nat.add_sub_cancel, A082036.P17607308781354803565.a, A082036.P16492465448424613186.a, A000142, A000142.P3272619076580183195.a, A082040, A082040.P13987900187150890134.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082036

/-! ## A082036.P11894631475531478849

`A000142(n)*A002061(3*n+1)`
-/

namespace A082036.P11894631475531478849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n * A002061 (3 * n + 1)

end

end A082036.P11894631475531478849

namespace A082036

/-- `A000142(n)*A002061(3*n+1)` -/
def P11894631475531478849.Spec : Prop :=
  ∀ n, P11894631475531478849.a n = A082036 n

/-- Found by the tactic `unfold_references`. -/
theorem P11894631475531478849.correct : P11894631475531478849.Spec := by
  intro n
  simp only [A082036, Nat.add_sub_cancel, A082036.P11894631475531478849.a, A082036.P16492465448424613186.a, A000142, A000142.P3272619076580183195.a, A002061, A002061.P13016590216674735232.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082036

/-! ## A082036.P14941793478999576407

`A082035(n)/A054569(n+1)*A082040(n)`
-/

namespace A082036.P14941793478999576407
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A082035 n : ℚ) / (A054569 (n + 1) : ℚ) * (A082040 n : ℚ)

end

end A082036.P14941793478999576407

namespace A082036

/-- `A082035(n)/A054569(n+1)*A082040(n)` -/
def P14941793478999576407.Spec : Prop :=
  ∀ n, P14941793478999576407.a n = (A082036 n : ℚ)

end A082036

/-! ## A082036.P17583255058433116242

`A000142(n)*A016777(n*A016777(n))`
-/

namespace A082036.P17583255058433116242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n * A016777 ((n : ℤ) * A016777 n).toNat

end

end A082036.P17583255058433116242

namespace A082036

/-- `A000142(n)*A016777(n*A016777(n))` -/
def P17583255058433116242.Spec : Prop :=
  ∀ n, P17583255058433116242.a n = A082036 n

end A082036

/-!
# A082037: A square array of linear-factorial numbers, read by antidiagonals.

The programs for A082037, the canonical program `A082037.P18394999940905367011` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082037 has offset 0).

The definition of A082037 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2554 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A082037.P17604132796009260258

`(1+col(n)*(row(n)-col(n)))*col(n)!`
-/

namespace A082037.P17604132796009260258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + (SequenceMachineLib.triCol n : ℤ) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))) * (Nat.factorial (SequenceMachineLib.triCol n) : ℤ)

end

end A082037.P17604132796009260258

namespace A082037

/-- `(1+col(n)*(row(n)-col(n)))*col(n)!` -/
def P17604132796009260258.Spec : Prop :=
  ∀ n, P17604132796009260258.a n = A082037 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17604132796009260258.correct : P17604132796009260258.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082037] [A082037.P17604132796009260258.a, A082037.P18394999940905367011.a] [A002262, A002262.P17823619022233514403.a, A077028, A077028.P18404356772921913843.a]

end A082037

/-! ## A082037.P1495283984900921271

`col(n)!*A077028(n)`
-/

namespace A082037.P1495283984900921271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (SequenceMachineLib.triCol n) : ℤ) * A077028 n

end

end A082037.P1495283984900921271

namespace A082037

/-- `col(n)!*A077028(n)` -/
def P1495283984900921271.Spec : Prop :=
  ∀ n, P1495283984900921271.a n = A082037 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1495283984900921271.correct : P1495283984900921271.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082037] [A082037.P1495283984900921271.a, A082037.P18394999940905367011.a] [A002262, A002262.P17823619022233514403.a, A077028, A077028.P18404356772921913843.a]

end A082037

/-! ## A082037.P17869137081811190815

`(A004247(n)+1)*(n-C(∑[char[∑[n]]], 2))!`
-/

namespace A082037.P17869137081811190815
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004247 n + 1) * (Nat.factorial ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ)).toNat : ℤ)

end

end A082037.P17869137081811190815

namespace A082037

/-- `(A004247(n)+1)*(n-C(∑[char[∑[n]]], 2))!` -/
def P17869137081811190815.Spec : Prop :=
  ∀ n, P17869137081811190815.a n = A082037 n

end A082037

/-! ## A082037.P15802933949533823969

`A077028(n)*A233543(n)`
-/

namespace A082037.P15802933949533823969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077028 n * A233543 n

end

end A082037.P15802933949533823969

namespace A082037

/-- `A077028(n)*A233543(n)` -/
def P15802933949533823969.Spec : Prop :=
  ∀ n, P15802933949533823969.a n = A082037 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15802933949533823969.correct : P15802933949533823969.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082037] [A082037.P15802933949533823969.a, A082037.P18394999940905367011.a] [A002262, A002262.P17823619022233514403.a, A077028, A077028.P18404356772921913843.a, A233543, A233543.P8120853931293690238.a]

end A082037

/-! ## A082037.P18394999940905367011

`A002262(n)!*A077028(n)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A082037

/-- `A002262(n)!*A077028(n)` -/
def P18394999940905367011.Spec : Prop :=
  ∀ n, P18394999940905367011.a n = A082037 n

theorem P18394999940905367011.correct : P18394999940905367011.Spec := by
  intro n
  simp only [A082037]

end A082037

/-! ## A082037.P13572136997400697891

`(A004247(n)+1)*A233543(n)`
-/

namespace A082037.P13572136997400697891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004247 n + 1) * A233543 n

end

end A082037.P13572136997400697891

namespace A082037

/-- `(A004247(n)+1)*A233543(n)` -/
def P13572136997400697891.Spec : Prop :=
  ∀ n, P13572136997400697891.a n = A082037 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13572136997400697891.correct : P13572136997400697891.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082037] [A082037.P13572136997400697891.a, A082037.P18394999940905367011.a] [A002262, A002262.P17823619022233514403.a, A004247, A004247.P2751605162508615148.a, A077028, A077028.P18404356772921913843.a, A233543, A233543.P8120853931293690238.a]

end A082037

/-! ## A082037.P17884903378421918651

`(2-A176270(n))*A233543(n)`
-/

namespace A082037.P17884903378421918651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A176270 n) * A233543 n

end

end A082037.P17884903378421918651

namespace A082037

/-- `(2-A176270(n))*A233543(n)` -/
def P17884903378421918651.Spec : Prop :=
  ∀ n, P17884903378421918651.a n = A082037 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17884903378421918651.correct : P17884903378421918651.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082037] [A082037.P17884903378421918651.a, A082037.P18394999940905367011.a] [A002262, A002262.P17823619022233514403.a, A077028, A077028.P18404356772921913843.a, A176270, A176270.P15264438552937889960.a, A233543, A233543.P8120853931293690238.a]

end A082037

/-! ## A082037.P2556290028916632645

`log2(A059268(n))!*A077028(n)`
-/

namespace A082037.P2556290028916632645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (SequenceMachineLib.roundAway (Real.logb 2 (A059268 n : ℝ))).toNat : ℤ) * A077028 n

end

end A082037.P2556290028916632645

namespace A082037

/-- `log2(A059268(n))!*A077028(n)` -/
def P2556290028916632645.Spec : Prop :=
  ∀ n, P2556290028916632645.a n = A082037 n

end A082037

/-! ## A082037.P17161472710265592289

`(A004247(n)+1)*A002262(n)!`
-/

namespace A082037.P17161472710265592289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004247 n + 1) * (Nat.factorial (A002262 n).toNat : ℤ)

end

end A082037.P17161472710265592289

namespace A082037

/-- `(A004247(n)+1)*A002262(n)!` -/
def P17161472710265592289.Spec : Prop :=
  ∀ n, P17161472710265592289.a n = A082037 n

/-- Found by the tactic `unfold_references`. -/
theorem P17161472710265592289.correct : P17161472710265592289.Spec := by
  intro n
  simp only [A082037, Nat.add_sub_cancel, A082037.P17161472710265592289.a, A082037.P18394999940905367011.a, A002262, A002262.P17823619022233514403.a, A004247, A004247.P2751605162508615148.a, A077028, A077028.P18404356772921913843.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082037

/-!
# A082038: A square array of quadratic-factorial numbers, read by antidiagonals.

The programs for A082038, the canonical program `A082038.P1982626931142953073` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082038 has offset 0).

The definition of A082038 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2483 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A082038.P4831950655110202281

`(n-C(∑[char[∑[n]]], 2))!*A082039(n)`
-/

namespace A082038.P4831950655110202281
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ)).toNat : ℤ) * A082039 n

end

end A082038.P4831950655110202281

namespace A082038

/-- `(n-C(∑[char[∑[n]]], 2))!*A082039(n)` -/
def P4831950655110202281.Spec : Prop :=
  ∀ n, P4831950655110202281.a n = A082038 n

end A082038

/-! ## A082038.P1982626931142953073

`A082039(n)*A233543(n)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A082038

/-- `A082039(n)*A233543(n)` -/
def P1982626931142953073.Spec : Prop :=
  ∀ n, P1982626931142953073.a n = A082038 n

theorem P1982626931142953073.correct : P1982626931142953073.Spec := by
  intro n
  simp only [A082038]

end A082038

/-! ## A082038.P17498152017098552844

`A002262(n)!*A082039(n)`
-/

namespace A082038.P17498152017098552844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A002262 n).toNat : ℤ) * A082039 n

end

end A082038.P17498152017098552844

namespace A082038

/-- `A002262(n)!*A082039(n)` -/
def P17498152017098552844.Spec : Prop :=
  ∀ n, P17498152017098552844.a n = A082038 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17498152017098552844.correct : P17498152017098552844.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082038] [A082038.P17498152017098552844.a, A082038.P1982626931142953073.a] [A002262, A002262.P17823619022233514403.a, A082039, A082039.P10289297583619271704.a, A233543, A233543.P8120853931293690238.a]

end A082038

/-! ## A082038.P3986584858230254688

`A000142(col(n))*A082039(n)`
-/

namespace A082038.P3986584858230254688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (SequenceMachineLib.triCol n) * A082039 n

end

end A082038.P3986584858230254688

namespace A082038

/-- `A000142(col(n))*A082039(n)` -/
def P3986584858230254688.Spec : Prop :=
  ∀ n, P3986584858230254688.a n = A082038 n

/-- Found by the tactic `unfold_references`. -/
theorem P3986584858230254688.correct : P3986584858230254688.Spec := by
  intro n
  simp only [A082038, Nat.add_sub_cancel, A082038.P3986584858230254688.a, A082038.P1982626931142953073.a, A000142, A000142.P3272619076580183195.a, A082039, A082039.P10289297583619271704.a, A233543, A233543.P8120853931293690238.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082038

/-! ## A082038.P3027793619241689254

`A144328(n+1)!*A082039(n)`
-/

namespace A082038.P3027793619241689254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A144328 (n + 1)).toNat : ℤ) * A082039 n

end

end A082038.P3027793619241689254

namespace A082038

/-- `A144328(n+1)!*A082039(n)` -/
def P3027793619241689254.Spec : Prop :=
  ∀ n, P3027793619241689254.a n = A082038 n

end A082038

/-! ## A082038.P13023820243958589266

`(2*C(A077028(n), 2)+1)*A233543(n)`
-/

namespace A082038.P13023820243958589266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * Nat.choose (A077028 n).toNat 2 + 1 : ℤ) * A233543 n

end

end A082038.P13023820243958589266

namespace A082038

/-- `(2*C(A077028(n), 2)+1)*A233543(n)` -/
def P13023820243958589266.Spec : Prop :=
  ∀ n, P13023820243958589266.a n = A082038 n

end A082038

/-! ## A082038.P12869198180722166295

`A200975(A157528(n))*A233543(n)`
-/

namespace A082038.P12869198180722166295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200975 (A157528 n).toNat * A233543 n

end

end A082038.P12869198180722166295

namespace A082038

/-- `A200975(A157528(n))*A233543(n)` -/
def P12869198180722166295.Spec : Prop :=
  ∀ n, P12869198180722166295.a n = A082038 n

end A082038

/-! ## A082038.P12174865570741499797

`(A004247(n)²+2-A176270(n))*A233543(n)`
-/

namespace A082038.P12174865570741499797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004247 n ^ 2 + (2 - A176270 n)) * A233543 n

end

end A082038.P12174865570741499797

namespace A082038

/-- `(A004247(n)²+2-A176270(n))*A233543(n)` -/
def P12174865570741499797.Spec : Prop :=
  ∀ n, P12174865570741499797.a n = A082038 n

/-- Found by the tactic `unfold_references`. -/
theorem P12174865570741499797.correct : P12174865570741499797.Spec := by
  intro n
  simp only [A082038, Nat.add_sub_cancel, A082038.P12174865570741499797.a, A082038.P1982626931142953073.a, A004247, A004247.P2751605162508615148.a, A082039, A082039.P10289297583619271704.a, A176270, A176270.P15264438552937889960.a, A233543, A233543.P8120853931293690238.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082038

/-! ## A082038.P557377922205713559

`A021009(A112367(n))*A082039(n)`
-/

namespace A082038.P557377922205713559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021009 (A112367 n).toNat * A082039 n

end

end A082038.P557377922205713559

namespace A082038

/-- `A021009(A112367(n))*A082039(n)` -/
def P557377922205713559.Spec : Prop :=
  ∀ n, P557377922205713559.a n = A082038 n

end A082038

/-!
# A082039: Symmetric square array defined by T(n,k) = k^2*n^2 + k*n + 1, read by antidiagonals.

The programs for A082039, the canonical program `A082039.P10289297583619271704` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082039 has offset 0).

The definition of A082039 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `col(n)²*(row(n)-col(n))²+col(n)*(row(n)-col(n))+1` (program `A082039.P10289297583619271704`, by `A082039.P10289297583619271704.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A082039.P10289297583619271704

`col(n)²*(row(n)-col(n))²+col(n)*(row(n)-col(n))+1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A082039

/-- `col(n)²*(row(n)-col(n))²+col(n)*(row(n)-col(n))+1` -/
def P10289297583619271704.Spec : Prop :=
  ∀ n, P10289297583619271704.a n = A082039 n

theorem P10289297583619271704.correct : P10289297583619271704.Spec := by
  intro n
  simp only [A082039]

end A082039

/-! ## A082039.P13337751896266644232

`(row(n)-col(n))²*col(n)²+(row(n)-col(n))*col(n)+1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A082039.P13337751896266644232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) ^ 2 * (SequenceMachineLib.triCol n ^ 2 : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * (SequenceMachineLib.triCol n : ℤ) + 1

end

end A082039.P13337751896266644232

namespace A082039

/-- `(row(n)-col(n))²*col(n)²+(row(n)-col(n))*col(n)+1` -/
def P13337751896266644232.Spec : Prop :=
  ∀ n, P13337751896266644232.a n = A082039 n

/-- Found by the tactic `unfold_ring`. -/
theorem P13337751896266644232.correct : P13337751896266644232.Spec := by
  intro n
  simp only [A082039, Nat.add_sub_cancel, A082039.P13337751896266644232.a, A082039.P10289297583619271704.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A082039

/-! ## A082039.P17491945336732980010

`1+col(n)*(row(n)-col(n))+(col(n)*(row(n)-col(n)))²`
-/

namespace A082039.P17491945336732980010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + (SequenceMachineLib.triCol n : ℤ) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) + ((SequenceMachineLib.triCol n : ℤ) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))) ^ 2

end

end A082039.P17491945336732980010

namespace A082039

/-- `1+col(n)*(row(n)-col(n))+(col(n)*(row(n)-col(n)))²` -/
def P17491945336732980010.Spec : Prop :=
  ∀ n, P17491945336732980010.a n = A082039 n

/-- Found by the tactic `unfold_ring`. -/
theorem P17491945336732980010.correct : P17491945336732980010.Spec := by
  intro n
  simp only [A082039, Nat.add_sub_cancel, A082039.P17491945336732980010.a, A082039.P10289297583619271704.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A082039

/-! ## A082039.P1706200198396104013

`2*C(A077028(n), 2)+1`
-/

namespace A082039.P1706200198396104013
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose (A077028 n).toNat 2 + 1

end

end A082039.P1706200198396104013

namespace A082039

/-- `2*C(A077028(n), 2)+1` -/
def P1706200198396104013.Spec : Prop :=
  ∀ n, (P1706200198396104013.a n : ℤ) = A082039 n

end A082039

/-! ## A082039.P8044261391266560463

`ceil((A004247(n)+1/2)²)`
-/

namespace A082039.P8044261391266560463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((A004247 n : ℚ) + (1 : ℚ) / 2) ^ 2⌉

end

end A082039.P8044261391266560463

namespace A082039

/-- `ceil((A004247(n)+1/2)²)` -/
def P8044261391266560463.Spec : Prop :=
  ∀ n, P8044261391266560463.a n = A082039 n

end A082039

/-! ## A082039.P11177962459265174914

`ceil((A130154(n+1)/2)²)`
-/

namespace A082039.P11177962459265174914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((A130154 (n + 1) : ℚ) / 2) ^ 2⌉

end

end A082039.P11177962459265174914

namespace A082039

/-- `ceil((A130154(n+1)/2)²)` -/
def P11177962459265174914.Spec : Prop :=
  ∀ n, P11177962459265174914.a n = A082039 n

end A082039

/-! ## A082039.P15448083390561090140

`A002061(∑[round(sqrt(2*n))²]+1-n²-(n-C(∑[char[∑[n]]], 2)))`
-/

namespace A082039.P15448083390561090140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ)) ^ 2

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002061 (∑ j ∈ Finset.range (n + 1), f1 j + (1 - (n ^ 2 : ℤ)) - ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f2 j) 2 : ℤ))).toNat

end

end A082039.P15448083390561090140

namespace A082039

/-- `A002061(∑[round(sqrt(2*n))²]+1-n²-(n-C(∑[char[∑[n]]], 2)))` -/
def P15448083390561090140.Spec : Prop :=
  ∀ n, P15448083390561090140.a n = A082039 n

end A082039

/-! ## A082039.P5811541751346538028

`A200975(A157528(n))`
-/

namespace A082039.P5811541751346538028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200975 (A157528 n).toNat

end

end A082039.P5811541751346538028

namespace A082039

/-- `A200975(A157528(n))` -/
def P5811541751346538028.Spec : Prop :=
  ∀ n, P5811541751346538028.a n = A082039 n

end A082039

/-! ## A082039.P10351050820111984460

`A004652(A130154(n+1))`
-/

namespace A082039.P10351050820111984460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004652 (A130154 (n + 1)).toNat

end

end A082039.P10351050820111984460

namespace A082039

/-- `A004652(A130154(n+1))` -/
def P10351050820111984460.Spec : Prop :=
  ∀ n, P10351050820111984460.a n = A082039 n

end A082039

/-! ## A082039.P7013780828052690678

`A082043(n)-A004247(n)`
-/

namespace A082039.P7013780828052690678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082043 n - A004247 n

end

end A082039.P7013780828052690678

namespace A082039

/-- `A082043(n)-A004247(n)` -/
def P7013780828052690678.Spec : Prop :=
  ∀ n, P7013780828052690678.a n = A082039 n

/-- Found by the tactic `unfold_references`. -/
theorem P7013780828052690678.correct : P7013780828052690678.Spec := by
  intro n
  simp only [A082039, Nat.add_sub_cancel, A082039.P7013780828052690678.a, A082039.P10289297583619271704.a, A004247, A004247.P2751605162508615148.a, A082043, A082043.P1888788749395997436.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082039

/-! ## A082039.P15016949782169531816

`A077028(n)+A004247(n)²`
-/

namespace A082039.P15016949782169531816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077028 n + A004247 n ^ 2

end

end A082039.P15016949782169531816

namespace A082039

/-- `A077028(n)+A004247(n)²` -/
def P15016949782169531816.Spec : Prop :=
  ∀ n, P15016949782169531816.a n = A082039 n

/-- Found by the tactic `unfold_references`. -/
theorem P15016949782169531816.correct : P15016949782169531816.Spec := by
  intro n
  simp only [A082039, Nat.add_sub_cancel, A082039.P15016949782169531816.a, A082039.P10289297583619271704.a, A004247, A004247.P2751605162508615148.a, A077028, A077028.P18404356772921913843.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082039

/-! ## A082039.P18021311526461863663

`A082046(n)-2*A004247(n)`
-/

namespace A082039.P18021311526461863663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082046 n - 2 * A004247 n

end

end A082039.P18021311526461863663

namespace A082039

/-- `A082046(n)-2*A004247(n)` -/
def P18021311526461863663.Spec : Prop :=
  ∀ n, P18021311526461863663.a n = A082039 n

/-- Found by the tactic `unfold_references`. -/
theorem P18021311526461863663.correct : P18021311526461863663.Spec := by
  intro n
  simp only [A082039, Nat.add_sub_cancel, A082039.P18021311526461863663.a, A082039.P10289297583619271704.a, A004247, A004247.P2751605162508615148.a, A082046, A082046.P3826101076602898823.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082039

/-! ## A082039.P17255628069509035102

`2*A082043(n)-A082046(n)`
-/

namespace A082039.P17255628069509035102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A082043 n - A082046 n

end

end A082039.P17255628069509035102

namespace A082039

/-- `2*A082043(n)-A082046(n)` -/
def P17255628069509035102.Spec : Prop :=
  ∀ n, P17255628069509035102.a n = A082039 n

/-- Found by the tactic `unfold_references`. -/
theorem P17255628069509035102.correct : P17255628069509035102.Spec := by
  intro n
  simp only [A082039, Nat.add_sub_cancel, A082039.P17255628069509035102.a, A082039.P10289297583619271704.a, A082043, A082043.P1888788749395997436.a, A082046, A082046.P3826101076602898823.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082039

/-! ## A082039.P4937782992118102513

`2*A082046(n)-A082110(n)`
-/

namespace A082039.P4937782992118102513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A082046 n - A082110 n

end

end A082039.P4937782992118102513

namespace A082039

/-- `2*A082046(n)-A082110(n)` -/
def P4937782992118102513.Spec : Prop :=
  ∀ n, P4937782992118102513.a n = A082039 n

/-- Found by the tactic `unfold_references`. -/
theorem P4937782992118102513.correct : P4937782992118102513.Spec := by
  intro n
  simp only [A082039, Nat.add_sub_cancel, A082039.P4937782992118102513.a, A082039.P10289297583619271704.a, A082046, A082046.P3826101076602898823.a, A082110, A082110.P2791386172549189163.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082039

/-! ## A082039.P1960917356521788649

`A077028(n)+(1-A176270(n))²`
-/

namespace A082039.P1960917356521788649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077028 n + (1 - A176270 n) ^ 2

end

end A082039.P1960917356521788649

namespace A082039

/-- `A077028(n)+(1-A176270(n))²` -/
def P1960917356521788649.Spec : Prop :=
  ∀ n, P1960917356521788649.a n = A082039 n

/-- Found by the tactic `unfold_references`. -/
theorem P1960917356521788649.correct : P1960917356521788649.Spec := by
  intro n
  simp only [A082039, Nat.add_sub_cancel, A082039.P1960917356521788649.a, A082039.P10289297583619271704.a, A077028, A077028.P18404356772921913843.a, A176270, A176270.P15264438552937889960.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082039

/-! ## A082039.P4770121890567164185

`A004247(n)²+2-A176270(n)`
-/

namespace A082039.P4770121890567164185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004247 n ^ 2 + (2 - A176270 n)

end

end A082039.P4770121890567164185

namespace A082039

/-- `A004247(n)²+2-A176270(n)` -/
def P4770121890567164185.Spec : Prop :=
  ∀ n, P4770121890567164185.a n = A082039 n

/-- Found by the tactic `unfold_references`. -/
theorem P4770121890567164185.correct : P4770121890567164185.Spec := by
  intro n
  simp only [A082039, Nat.add_sub_cancel, A082039.P4770121890567164185.a, A082039.P10289297583619271704.a, A004247, A004247.P2751605162508615148.a, A176270, A176270.P15264438552937889960.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082039

/-! ## A082039.P761168903327738509

`A000290(A004247(n)+1)-A004247(n)`
-/

namespace A082039.P761168903327738509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A004247 n + 1).toNat - A004247 n

end

end A082039.P761168903327738509

namespace A082039

/-- `A000290(A004247(n)+1)-A004247(n)` -/
def P761168903327738509.Spec : Prop :=
  ∀ n, P761168903327738509.a n = A082039 n

end A082039

/-! ## A082039.P11019635527013428558

`A082105(n)+A082043(n)-A082110(n)`
-/

namespace A082039.P11019635527013428558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082105 n + A082043 n - A082110 n

end

end A082039.P11019635527013428558

namespace A082039

/-- `A082105(n)+A082043(n)-A082110(n)` -/
def P11019635527013428558.Spec : Prop :=
  ∀ n, P11019635527013428558.a n = A082039 n

/-- Found by the tactic `unfold_references`. -/
theorem P11019635527013428558.correct : P11019635527013428558.Spec := by
  intro n
  simp only [A082039, Nat.add_sub_cancel, A082039.P11019635527013428558.a, A082039.P10289297583619271704.a, A082043, A082043.P1888788749395997436.a, A082105, A082105.P13591676068290801104.a, A082110, A082110.P2791386172549189163.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082039

/-! ## A082039.P8345722715762246888

`A082038(n)/A233543(n)`
-/

namespace A082039.P8345722715762246888
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A082038 n : ℚ) / (A233543 n : ℚ)

end

end A082039.P8345722715762246888

namespace A082039

/-- `A082038(n)/A233543(n)` -/
def P8345722715762246888.Spec : Prop :=
  ∀ n, P8345722715762246888.a n = (A082039 n : ℚ)

end A082039

/-! ## A082039.P18138776684626386452

`A222405(A285192(n))`
-/

namespace A082039.P18138776684626386452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222405 (A285192 n).toNat

end

end A082039.P18138776684626386452

namespace A082039

/-- `A222405(A285192(n))` -/
def P18138776684626386452.Spec : Prop :=
  ∀ n, P18138776684626386452.a n = A082039 n

end A082039

/-!
# A082040: a(n) = 9*n^2 + 3*n + 1.

The programs for A082040, the canonical program `A082040.P13987900187150890134` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082040 has offset 0).

The definition of A082040 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `9*n²+3*n+1` (program `A082040.P13987900187150890134`, by `A082040.P13987900187150890134.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A082040.P453659737145029021

`ogf((1+10x+7x^2)/(1-3x+3x^2-x^3))`
-/

namespace A082040.P453659737145029021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 10, 7] [1, -3, 3, -1] n

end

end A082040.P453659737145029021

namespace A082040

/-- `ogf((1+10x+7x^2)/(1-3x+3x^2-x^3))` -/
def P453659737145029021.Spec : Prop :=
  ∀ n, P453659737145029021.a n = A082040 n

/-- Found by the tactic `generating_function`. -/
theorem P453659737145029021.correct : P453659737145029021.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A082040, Nat.add_sub_cancel, A082040.P453659737145029021.a, A082040.P13987900187150890134.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A082040

/-! ## A082040.P13987900187150890134

`9*n²+3*n+1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A082040

/-- `9*n²+3*n+1` -/
def P13987900187150890134.Spec : Prop :=
  ∀ n, (P13987900187150890134.a n : ℤ) = A082040 n

theorem P13987900187150890134.correct : P13987900187150890134.Spec := by
  intro n
  simp only [A082040]

end A082040

/-! ## A082040.P14042184379203522143

`18*n+a(n-1)-6` with `a(0)=1`
-/

namespace A082040.P14042184379203522143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (18 * n : ℤ) + a (n - 1) - 6

end

end A082040.P14042184379203522143

namespace A082040

/-- `18*n+a(n-1)-6` -/
def P14042184379203522143.Spec : Prop :=
  ∀ n, P14042184379203522143.a n = A082040 n

/-- Found by the tactic `induction_first_order`. -/
theorem P14042184379203522143.correct : P14042184379203522143.Spec := by
  intro n
  induction n with
  | zero => simp [A082040, A082040.P14042184379203522143.a, A082040.P13987900187150890134.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A082040, Nat.add_sub_cancel, A082040.P14042184379203522143.a, A082040.P13987900187150890134.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A082040

/-! ## A082040.P8177028295053985495

`∑{#}[2, (3*n)^#]`
-/

namespace A082040.P8177028295053985495
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (3 * n) ^ k

end

end A082040.P8177028295053985495

namespace A082040

/-- `∑{#}[2, (3*n)^#]` -/
def P8177028295053985495.Spec : Prop :=
  ∀ n, (P8177028295053985495.a n : ℤ) = A082040 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8177028295053985495.correct : P8177028295053985495.Spec := by
  sequence_tactic Tactics.keepers_merged [A082040] [A082040.P8177028295053985495.f1, A082040.P8177028295053985495.a, A082040.P13987900187150890134.a] []

end A082040

/-! ## A082040.P2395041334711908423

`∑[18+a(n-1)]` with `a(0)=1, a(1)=12`
-/

namespace A082040.P2395041334711908423
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 12] fun n f1 =>
  18 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082040.P2395041334711908423

namespace A082040

/-- `∑[18+a(n-1)]` -/
def P2395041334711908423.Spec : Prop :=
  ∀ n, (P2395041334711908423.a n : ℤ) = A082040 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2395041334711908423.correct : P2395041334711908423.Spec := by
  sequence_tactic Tactics.keepers_merged [A082040] [A082040.P2395041334711908423.f1, A082040.P2395041334711908423.a, A082040.P13987900187150890134.a] []

end A082040

/-! ## A082040.P1042302342498013937

`or(1, (9*n+3)*n)`
-/

namespace A082040.P1042302342498013937
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 ((9 * n + 3) * n)

end

end A082040.P1042302342498013937

namespace A082040

/-- `or(1, (9*n+3)*n)` -/
def P1042302342498013937.Spec : Prop :=
  ∀ n, (P1042302342498013937.a n : ℤ) = A082040 n

end A082040

/-! ## A082040.P958945446339722277

`xor(1, (9*n+3)*n)`
-/

namespace A082040.P958945446339722277
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 ((9 * n + 3) * n)

end

end A082040.P958945446339722277

namespace A082040

/-- `xor(1, (9*n+3)*n)` -/
def P958945446339722277.Spec : Prop :=
  ∀ n, (P958945446339722277.a n : ℤ) = A082040 n

end A082040

/-! ## A082040.P14085384412454430467

`∑[ogf((1+10x+7x^2)/(1-2x+x^2))]`
-/

namespace A082040.P14085384412454430467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 10, 7] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082040.P14085384412454430467

namespace A082040

/-- `∑[ogf((1+10x+7x^2)/(1-2x+x^2))]` -/
def P14085384412454430467.Spec : Prop :=
  ∀ n, P14085384412454430467.a n = A082040 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14085384412454430467.correct : P14085384412454430467.Spec := by
  sequence_tactic Tactics.keepers_merged [A082040] [A082040.P14085384412454430467.f1, A082040.P14085384412454430467.a, A082040.P13987900187150890134.a] []

end A082040

/-! ## A082040.P9862698765926113561

`7-∑[a(n-1)-18]` with `a(0)=6`
-/

namespace A082040.P9862698765926113561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [6] fun n f1 =>
  f1 (n - 1) - 18

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082040.P9862698765926113561

namespace A082040

/-- `7-∑[a(n-1)-18]` -/
def P9862698765926113561.Spec : Prop :=
  ∀ n, P9862698765926113561.a n = A082040 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9862698765926113561.correct : P9862698765926113561.Spec := by
  sequence_tactic Tactics.keepers_merged [A082040] [A082040.P9862698765926113561.f1, A082040.P9862698765926113561.a, A082040.P13987900187150890134.a] []

end A082040

/-! ## A082040.P7633137910486851972

`∑[A019557(n)]`
-/

namespace A082040.P7633137910486851972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019557 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082040.P7633137910486851972

namespace A082040

/-- `∑[A019557(n)]` -/
def P7633137910486851972.Spec : Prop :=
  ∀ n, P7633137910486851972.a n = A082040 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7633137910486851972.correct : P7633137910486851972.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082040] [A082040.P7633137910486851972.f1, A082040.P7633137910486851972.a, A082040.P13987900187150890134.a] [A019557, A019557.P16325923297682815725.a]

end A082040

/-! ## A082040.P4849564809928144852

`ceil(A081272(n)/2)`
-/

namespace A082040.P4849564809928144852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A081272 n : ℚ) / 2⌉

end

end A082040.P4849564809928144852

namespace A082040

/-- `ceil(A081272(n)/2)` -/
def P4849564809928144852.Spec : Prop :=
  ∀ n, P4849564809928144852.a n = A082040 n

end A082040

/-! ## A082040.P5383711480330532539

`(A016922(n)+3)/4`
-/

namespace A082040.P5383711480330532539
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016922 n + 3 : ℚ) / 4

end

end A082040.P5383711480330532539

namespace A082040

/-- `(A016922(n)+3)/4` -/
def P5383711480330532539.Spec : Prop :=
  ∀ n, P5383711480330532539.a n = (A082040 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5383711480330532539.correct : P5383711480330532539.Spec := by
  intro n
  simp only [A082040, Nat.add_sub_cancel, A082040.P5383711480330532539.a, A082040.P13987900187150890134.a, A016922, A016922.P12735287873668454303.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082040

/-! ## A082040.P15920068615560169526

`ceil((A016921(n)/2)²)`
-/

namespace A082040.P15920068615560169526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((A016921 n : ℚ) / 2) ^ 2⌉

end

end A082040.P15920068615560169526

namespace A082040

/-- `ceil((A016921(n)/2)²)` -/
def P15920068615560169526.Spec : Prop :=
  ∀ n, P15920068615560169526.a n = A082040 n

end A082040

/-! ## A082040.P15908951732354930013

`ceil((A271114(n)/2)²)`
-/

namespace A082040.P15908951732354930013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((A271114 n : ℚ) / 2) ^ 2⌉

end

end A082040.P15908951732354930013

namespace A082040

/-- `ceil((A271114(n)/2)²)` -/
def P15908951732354930013.Spec : Prop :=
  ∀ n, P15908951732354930013.a n = A082040 n

end A082040

/-! ## A082040.P4291325164168320957

`ceil(A298037(2*n)/2)`
-/

namespace A082040.P4291325164168320957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A298037 (2 * n) : ℚ) / 2⌉

end

end A082040.P4291325164168320957

namespace A082040

/-- `ceil(A298037(2*n)/2)` -/
def P4291325164168320957.Spec : Prop :=
  ∀ n, P4291325164168320957.a n = A082040 n

end A082040

/-! ## A082040.P2274499866223826617

`∑[A113770(n)+2*n]`
-/

namespace A082040.P2274499866223826617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113770 n + (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082040.P2274499866223826617

namespace A082040

/-- `∑[A113770(n)+2*n]` -/
def P2274499866223826617.Spec : Prop :=
  ∀ n, P2274499866223826617.a n = A082040 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2274499866223826617.correct : P2274499866223826617.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082040] [A082040.P2274499866223826617.f1, A082040.P2274499866223826617.a, A082040.P13987900187150890134.a] [A113770, A113770.P15234837914129290973.a]

end A082040

/-! ## A082040.P17209400990706589904

`floor(A016780(n)/A069131(n+1))`
-/

namespace A082040.P17209400990706589904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A016780 n : ℚ) / (A069131 (n + 1) : ℚ)⌋

end

end A082040.P17209400990706589904

namespace A082040

/-- `floor(A016780(n)/A069131(n+1))` -/
def P17209400990706589904.Spec : Prop :=
  ∀ n, P17209400990706589904.a n = A082040 n

end A082040

/-! ## A082040.P15497753048240520060

`Δ[A064046(n)/5]`
-/

namespace A082040.P15497753048240520060
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064046 n : ℚ) / 5

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082040.P15497753048240520060

namespace A082040

/-- `Δ[A064046(n)/5]` -/
def P15497753048240520060.Spec : Prop :=
  ∀ n, P15497753048240520060.a n = (A082040 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15497753048240520060.correct : P15497753048240520060.Spec := by
  intro n
  simp only [A082040, Nat.add_sub_cancel, A082040.P15497753048240520060.f1, A082040.P15497753048240520060.a, A082040.P13987900187150890134.a, A064046, A064046.P17679552197568254219.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082040

/-! ## A082040.P1925782712078522724

`Δ[(n-1)*A056107(n)]`
-/

namespace A082040.P1925782712078522724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * A056107 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082040.P1925782712078522724

namespace A082040

/-- `Δ[(n-1)*A056107(n)]` -/
def P1925782712078522724.Spec : Prop :=
  ∀ n, P1925782712078522724.a n = A082040 n

/-- Found by the tactic `unfold_references`. -/
theorem P1925782712078522724.correct : P1925782712078522724.Spec := by
  intro n
  simp only [A082040, Nat.add_sub_cancel, A082040.P1925782712078522724.f1, A082040.P1925782712078522724.a, A082040.P13987900187150890134.a, A056107, A056107.P16256314836093114361.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082040

/-! ## A082040.P7736209271586305456

`Δ[n*(A077588(n)-1)]`
-/

namespace A082040.P7736209271586305456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A077588 n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082040.P7736209271586305456

namespace A082040

/-- `Δ[n*(A077588(n)-1)]` -/
def P7736209271586305456.Spec : Prop :=
  ∀ n, P7736209271586305456.a n = A082040 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7736209271586305456.correct : P7736209271586305456.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082040] [A082040.P7736209271586305456.f1, A082040.P7736209271586305456.a, A082040.P13987900187150890134.a] [A077588, A077588.P11579175546406899658.a]

end A082040

/-!
# A082041: a(n) = 16*n^2 + 4*n + 1.

The programs for A082041, the canonical program `A082041.P4769740866210431926` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082041 has offset 0).

The definition of A082041 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `16*n²+4*n+1` (program `A082041.P4769740866210431926`, by `A082041.P4769740866210431926.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A082041.P15948260349755872939

`ogf((1+18x+13x^2)/(1-3x+3x^2-x^3))`
-/

namespace A082041.P15948260349755872939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 18, 13] [1, -3, 3, -1] n

end

end A082041.P15948260349755872939

namespace A082041

/-- `ogf((1+18x+13x^2)/(1-3x+3x^2-x^3))` -/
def P15948260349755872939.Spec : Prop :=
  ∀ n, P15948260349755872939.a n = A082041 n

/-- Found by the tactic `generating_function`. -/
theorem P15948260349755872939.correct : P15948260349755872939.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A082041, Nat.add_sub_cancel, A082041.P15948260349755872939.a, A082041.P4769740866210431926.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A082041

/-! ## A082041.P4769740866210431926

`16*n²+4*n+1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A082041

/-- `16*n²+4*n+1` -/
def P4769740866210431926.Spec : Prop :=
  ∀ n, (P4769740866210431926.a n : ℤ) = A082041 n

theorem P4769740866210431926.correct : P4769740866210431926.Spec := by
  intro n
  simp only [A082041]

end A082041

/-! ## A082041.P13255329608071511307

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=1, a(1)=21, a(2)=73`
-/

namespace A082041.P13255329608071511307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 21, 73] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A082041.P13255329608071511307

namespace A082041

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P13255329608071511307.Spec : Prop :=
  ∀ n, P13255329608071511307.a n = A082041 n

/-- Found by the tactic `recursion_induction`. -/
theorem P13255329608071511307.correct : P13255329608071511307.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A082041, Nat.add_sub_cancel, A082041.P13255329608071511307.a, A082041.P4769740866210431926.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A082041, Nat.add_sub_cancel, A082041.P13255329608071511307.a, A082041.P4769740866210431926.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A082041

/-! ## A082041.P15852108083800997234

`∑{#}[2, (4*n)^#]`
-/

namespace A082041.P15852108083800997234
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (4 * n) ^ k

end

end A082041.P15852108083800997234

namespace A082041

/-- `∑{#}[2, (4*n)^#]` -/
def P15852108083800997234.Spec : Prop :=
  ∀ n, (P15852108083800997234.a n : ℤ) = A082041 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15852108083800997234.correct : P15852108083800997234.Spec := by
  sequence_tactic Tactics.keepers_merged [A082041] [A082041.P15852108083800997234.f1, A082041.P15852108083800997234.a, A082041.P4769740866210431926.a] []

end A082041

/-! ## A082041.P9485682007820272615

`∑[a(n-1)+32]` with `a(0)=1, a(1)=20`
-/

namespace A082041.P9485682007820272615
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 20] fun n f1 =>
  f1 (n - 1) + 32

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082041.P9485682007820272615

namespace A082041

/-- `∑[a(n-1)+32]` -/
def P9485682007820272615.Spec : Prop :=
  ∀ n, (P9485682007820272615.a n : ℤ) = A082041 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9485682007820272615.correct : P9485682007820272615.Spec := by
  sequence_tactic Tactics.keepers_merged [A082041] [A082041.P9485682007820272615.f1, A082041.P9485682007820272615.a, A082041.P4769740866210431926.a] []

end A082041

/-! ## A082041.P16570466677605944241

`or(1, n*(16*n+4))`
-/

namespace A082041.P16570466677605944241
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (n * (16 * n + 4))

end

end A082041.P16570466677605944241

namespace A082041

/-- `or(1, n*(16*n+4))` -/
def P16570466677605944241.Spec : Prop :=
  ∀ n, (P16570466677605944241.a n : ℤ) = A082041 n

end A082041

/-! ## A082041.P5688968574185266719

`xor(1, n*(16*n+4))`
-/

namespace A082041.P5688968574185266719
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (n * (16 * n + 4))

end

end A082041.P5688968574185266719

namespace A082041

/-- `xor(1, n*(16*n+4))` -/
def P5688968574185266719.Spec : Prop :=
  ∀ n, (P5688968574185266719.a n : ℤ) = A082041 n

end A082041

/-! ## A082041.P15870113465047077364

`ceil(or(1, 8*n)²/4)`
-/

namespace A082041.P15870113465047077364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.lor 1 (8 * n) ^ 2 : ℚ) / 4⌉

end

end A082041.P15870113465047077364

namespace A082041

/-- `ceil(or(1, 8*n)²/4)` -/
def P15870113465047077364.Spec : Prop :=
  ∀ n, P15870113465047077364.a n = A082041 n

end A082041

/-! ## A082041.P13659510543108678499

`record[(2-or(3, n))²-n]`
-/

namespace A082041.P13659510543108678499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - (Nat.lor 3 n : ℤ)) ^ 2 - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A082041.P13659510543108678499

namespace A082041

/-- `record[(2-or(3, n))²-n]` -/
def P13659510543108678499.Spec : Prop :=
  ∀ n, P13659510543108678499.a n = A082041 n

end A082041

/-! ## A082041.P14337057350841508631

`record[(2*n+1)^gcd(2, n)-2*n]`
-/

namespace A082041.P14337057350841508631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1) ^ Nat.gcd 2 n : ℤ) - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A082041.P14337057350841508631

namespace A082041

/-- `record[(2*n+1)^gcd(2, n)-2*n]` -/
def P14337057350841508631.Spec : Prop :=
  ∀ n, P14337057350841508631.a n = A082041 n

end A082041

/-! ## A082041.P3656972773785382880

`(A017078(n)+3)/4`
-/

namespace A082041.P3656972773785382880
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A017078 n + 3 : ℚ) / 4

end

end A082041.P3656972773785382880

namespace A082041

/-- `(A017078(n)+3)/4` -/
def P3656972773785382880.Spec : Prop :=
  ∀ n, P3656972773785382880.a n = (A082041 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3656972773785382880.correct : P3656972773785382880.Spec := by
  intro n
  simp only [A082041, Nat.add_sub_cancel, A082041.P3656972773785382880.a, A082041.P4769740866210431926.a, A017078, A017078.P592742087923068107.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082041

/-! ## A082041.P16332162481673166057

`ceil((A017077(n)/2)²)`
-/

namespace A082041.P16332162481673166057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((A017077 n : ℚ) / 2) ^ 2⌉

end

end A082041.P16332162481673166057

namespace A082041

/-- `ceil((A017077(n)/2)²)` -/
def P16332162481673166057.Spec : Prop :=
  ∀ n, P16332162481673166057.a n = A082041 n

end A082041

/-! ## A082041.P9174191499620326121

`abs(n-A143838(n+1))`
-/

namespace A082041.P9174191499620326121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) - A143838 (n + 1)|

end

end A082041.P9174191499620326121

namespace A082041

/-- `abs(n-A143838(n+1))` -/
def P9174191499620326121.Spec : Prop :=
  ∀ n, P9174191499620326121.a n = A082041 n

end A082041

/-! ## A082041.P13411066823071616752

`(A272129(n+1)+1)/2`
-/

namespace A082041.P13411066823071616752
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A272129 (n + 1) + 1 : ℚ) / 2

end

end A082041.P13411066823071616752

namespace A082041

/-- `(A272129(n+1)+1)/2` -/
def P13411066823071616752.Spec : Prop :=
  ∀ n, P13411066823071616752.a n = (A082041 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P13411066823071616752.correct : P13411066823071616752.Spec := by
  intro n
  simp only [A082041, Nat.add_sub_cancel, A082041.P13411066823071616752.a, A082041.P4769740866210431926.a, A272129, A272129.P8632855432401845907.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082041

/-! ## A082041.P5546706829504643419

`A054569(Δ[n²])`
-/

namespace A082041.P5546706829504643419
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054569 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A082041.P5546706829504643419

namespace A082041

/-- `A054569(Δ[n²])` -/
def P5546706829504643419.Spec : Prop :=
  ∀ n, P5546706829504643419.a n = A082041 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5546706829504643419.correct : P5546706829504643419.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082041] [A082041.P5546706829504643419.f1, A082041.P5546706829504643419.a, A082041.P4769740866210431926.a] [A054569, A054569.P15731719506517451756.a]

end A082041

/-! ## A082041.P16270198412572687075

`(A102083(2*n)+1)/2`
-/

namespace A082041.P16270198412572687075
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A102083 (2 * n) + 1 : ℚ) / 2

end

end A082041.P16270198412572687075

namespace A082041

/-- `(A102083(2*n)+1)/2` -/
def P16270198412572687075.Spec : Prop :=
  ∀ n, P16270198412572687075.a n = (A082041 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16270198412572687075.correct : P16270198412572687075.Spec := by
  intro n
  simp only [A082041, Nat.add_sub_cancel, A082041.P16270198412572687075.a, A082041.P4769740866210431926.a, A102083, A102083.P4890678275567249568.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082041

/-! ## A082041.P17723316678633252127

`ceil((A016813(2*n)/2)²)`
-/

namespace A082041.P17723316678633252127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((A016813 (2 * n) : ℚ) / 2) ^ 2⌉

end

end A082041.P17723316678633252127

namespace A082041

/-- `ceil((A016813(2*n)/2)²)` -/
def P17723316678633252127.Spec : Prop :=
  ∀ n, P17723316678633252127.a n = A082041 n

end A082041

/-! ## A082041.P11459624514622737232

`A081348(4*n)`
-/

namespace A082041.P11459624514622737232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081348 (4 * n)

end

end A082041.P11459624514622737232

namespace A082041

/-- `A081348(4*n)` -/
def P11459624514622737232.Spec : Prop :=
  ∀ n, P11459624514622737232.a n = A082041 n

end A082041

/-! ## A082041.P876642719283491920

`A213041(4*n)`
-/

namespace A082041.P876642719283491920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213041 (4 * n)

end

end A082041.P876642719283491920

namespace A082041

/-- `A213041(4*n)` -/
def P876642719283491920.Spec : Prop :=
  ∀ n, P876642719283491920.a n = A082041 n

end A082041

/-! ## A082041.P12190242925430871149

`A190716(4*n+1)`
-/

namespace A082041.P12190242925430871149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190716 (4 * n + 1)

end

end A082041.P12190242925430871149

namespace A082041

/-- `A190716(4*n+1)` -/
def P12190242925430871149.Spec : Prop :=
  ∀ n, P12190242925430871149.a n = A082041 n

end A082041

/-!
# A082042: a(n) = (n^2 + 1)*n!.

The programs for A082042, the canonical program `A082042.P296544515640534810` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082042 has offset 0).

The definition of A082042 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n²+1)*n!` (program `A082042.P296544515640534810`, by `A082042.P296544515640534810.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A082042.P296544515640534810

`(n²+1)*n!`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A082042

/-- `(n²+1)*n!` -/
def P296544515640534810.Spec : Prop :=
  ∀ n, (P296544515640534810.a n : ℤ) = A082042 n

theorem P296544515640534810.correct : P296544515640534810.Spec := by
  intro n
  simp only [A082042]

end A082042

/-! ## A082042.P12723989849502329454

`A002522(n)*A000142(n)`
-/

namespace A082042.P12723989849502329454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 n * A000142 n

end

end A082042.P12723989849502329454

namespace A082042

/-- `A002522(n)*A000142(n)` -/
def P12723989849502329454.Spec : Prop :=
  ∀ n, P12723989849502329454.a n = A082042 n

/-- Found by the tactic `unfold_references`. -/
theorem P12723989849502329454.correct : P12723989849502329454.Spec := by
  intro n
  simp only [A082042, Nat.add_sub_cancel, A082042.P12723989849502329454.a, A082042.P296544515640534810.a, A000142, A000142.P3272619076580183195.a, A002522, A002522.P3778392011853271743.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082042

/-! ## A082042.P5989444142011922687

`n!*fp[sqrt(n)]`
-/

namespace A082042.P5989444142011922687
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n * SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A082042.P5989444142011922687

namespace A082042

/-- `n!*fp[sqrt(n)]` -/
def P5989444142011922687.Spec : Prop :=
  ∀ n, (P5989444142011922687.a n : ℤ) = A082042 n

end A082042

/-! ## A082042.P7473629542720374126

`Δ[(n-1)*n!]`
-/

namespace A082042.P7473629542720374126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * (Nat.factorial n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082042.P7473629542720374126

namespace A082042

/-- `Δ[(n-1)*n!]` -/
def P7473629542720374126.Spec : Prop :=
  ∀ n, P7473629542720374126.a n = A082042 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P7473629542720374126.correct : P7473629542720374126.Spec := by
  intro n
  simp only [A082042, Nat.add_sub_cancel, A082042.P7473629542720374126.f1, A082042.P7473629542720374126.a, A082042.P296544515640534810.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A082042

/-! ## A082042.P5778114233532795661

`Δ[Δ[n!]-n!]`
-/

namespace A082042.P5778114233532795661
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - (Nat.factorial n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082042.P5778114233532795661

namespace A082042

/-- `Δ[Δ[n!]-n!]` -/
def P5778114233532795661.Spec : Prop :=
  ∀ n, P5778114233532795661.a n = A082042 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P5778114233532795661.correct : P5778114233532795661.Spec := by
  intro n
  simp only [A082042, Nat.add_sub_cancel, A082042.P5778114233532795661.f2, A082042.P5778114233532795661.f1, A082042.P5778114233532795661.a, A082042.P296544515640534810.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A082042

/-! ## A082042.P3406655502543093504

`n!/cos(atan(n))²`
-/

namespace A082042.P3406655502543093504
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℝ) / Real.cos (Real.arctan (n : ℝ)) ^ 2

end

end A082042.P3406655502543093504

namespace A082042

/-- `n!/cos(atan(n))²` -/
def P3406655502543093504.Spec : Prop :=
  ∀ n, P3406655502543093504.a n = (A082042 n : ℝ)

end A082042

/-! ## A082042.P5259782887602000906

`n!*(1+n*n)`
-/

namespace A082042.P5259782887602000906
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n * (1 + n * n)

end

end A082042.P5259782887602000906

namespace A082042

/-- `n!*(1+n*n)` -/
def P5259782887602000906.Spec : Prop :=
  ∀ n, (P5259782887602000906.a n : ℤ) = A082042 n

/-- Found by the tactic `unfold_ring`. -/
theorem P5259782887602000906.correct : P5259782887602000906.Spec := by
  intro n
  simp only [A082042, Nat.add_sub_cancel, A082042.P5259782887602000906.a, A082042.P296544515640534810.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A082042

/-! ## A082042.P5060915355552847075

`-((n-1-∑[2*n])*n!)`
-/

namespace A082042.P5060915355552847075
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(((n : ℤ) - 1 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)) * (Nat.factorial n : ℤ))

end

end A082042.P5060915355552847075

namespace A082042

/-- `-((n-1-∑[2*n])*n!)` -/
def P5060915355552847075.Spec : Prop :=
  ∀ n, P5060915355552847075.a n = A082042 n

end A082042

/-! ## A082042.P6976069316217239386

`Δ[Δ[A065355(n)]]`
-/

namespace A082042.P6976069316217239386
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082042.P6976069316217239386

namespace A082042

/-- `Δ[Δ[A065355(n)]]` -/
def P6976069316217239386.Spec : Prop :=
  ∀ n, P6976069316217239386.a n = A082042 n

end A082042

/-! ## A082042.P6887585922310786069

`A002775(n)+A000142(n)`
-/

namespace A082042.P6887585922310786069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002775 n + A000142 n

end

end A082042.P6887585922310786069

namespace A082042

/-- `A002775(n)+A000142(n)` -/
def P6887585922310786069.Spec : Prop :=
  ∀ n, P6887585922310786069.a n = A082042 n

/-- Found by the tactic `unfold_references`. -/
theorem P6887585922310786069.correct : P6887585922310786069.Spec := by
  intro n
  simp only [A082042, Nat.add_sub_cancel, A082042.P6887585922310786069.a, A082042.P296544515640534810.a, A000142, A000142.P3272619076580183195.a, A002775, A002775.P5567253749503335915.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082042

/-!
# A082043: Square array, A(n, k) = (k*n)^2 + 2*k*n + 1, read by antidiagonals.

The programs for A082043, the canonical program `A082043.P1888788749395997436` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082043 has offset 0).

The definition of A082043 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(col(n)*(row(n)-col(n)))²+2*col(n)*(row(n)-col(n))+1` (program `A082043.P1888788749395997436`, by `A082043.P1888788749395997436.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A082043.P1888788749395997436

`(col(n)*(row(n)-col(n)))²+2*col(n)*(row(n)-col(n))+1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A082043

/-- `(col(n)*(row(n)-col(n)))²+2*col(n)*(row(n)-col(n))+1` -/
def P1888788749395997436.Spec : Prop :=
  ∀ n, P1888788749395997436.a n = A082043 n

theorem P1888788749395997436.correct : P1888788749395997436.Spec := by
  intro n
  simp only [A082043]

end A082043

/-! ## A082043.P1028376343462252774

`((row(n)-col(n))*col(n))²+2*(row(n)-col(n))*col(n)+1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A082043.P1028376343462252774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * (SequenceMachineLib.triCol n : ℤ)) ^ 2 + 2 * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * (SequenceMachineLib.triCol n : ℤ) + 1

end

end A082043.P1028376343462252774

namespace A082043

/-- `((row(n)-col(n))*col(n))²+2*(row(n)-col(n))*col(n)+1` -/
def P1028376343462252774.Spec : Prop :=
  ∀ n, P1028376343462252774.a n = A082043 n

/-- Found by the tactic `unfold_ring`. -/
theorem P1028376343462252774.correct : P1028376343462252774.Spec := by
  intro n
  simp only [A082043, Nat.add_sub_cancel, A082043.P1028376343462252774.a, A082043.P1888788749395997436.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A082043

/-! ## A082043.P16848948216056941356

`(1+col(n)*(row(n)-col(n)))²`
-/

namespace A082043.P16848948216056941356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + (SequenceMachineLib.triCol n : ℤ) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))) ^ 2

end

end A082043.P16848948216056941356

namespace A082043

/-- `(1+col(n)*(row(n)-col(n)))²` -/
def P16848948216056941356.Spec : Prop :=
  ∀ n, P16848948216056941356.a n = A082043 n

/-- Found by the tactic `unfold_ring`. -/
theorem P16848948216056941356.correct : P16848948216056941356.Spec := by
  intro n
  simp only [A082043, Nat.add_sub_cancel, A082043.P16848948216056941356.a, A082043.P1888788749395997436.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A082043

/-! ## A082043.P14855917422251992956

`(1-(col(n)-row(n))*col(n))²`
-/

namespace A082043.P14855917422251992956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ)) * (SequenceMachineLib.triCol n : ℤ)) ^ 2

end

end A082043.P14855917422251992956

namespace A082043

/-- `(1-(col(n)-row(n))*col(n))²` -/
def P14855917422251992956.Spec : Prop :=
  ∀ n, P14855917422251992956.a n = A082043 n

/-- Found by the tactic `unfold_ring`. -/
theorem P14855917422251992956.correct : P14855917422251992956.Spec := by
  intro n
  simp only [A082043, Nat.add_sub_cancel, A082043.P14855917422251992956.a, A082043.P1888788749395997436.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A082043

/-! ## A082043.P9035732376461639894

`(1+col(n)*(row(n)-col(n)))^2`
-/

namespace A082043.P9035732376461639894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + (SequenceMachineLib.triCol n : ℤ) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))) ^ 2

end

end A082043.P9035732376461639894

namespace A082043

/-- `(1+col(n)*(row(n)-col(n)))^2` -/
def P9035732376461639894.Spec : Prop :=
  ∀ n, P9035732376461639894.a n = A082043 n

/-- Found by the tactic `unfold_ring`. -/
theorem P9035732376461639894.correct : P9035732376461639894.Spec := by
  intro n
  simp only [A082043, Nat.add_sub_cancel, A082043.P9035732376461639894.a, A082043.P1888788749395997436.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A082043

/-! ## A082043.P2138902925378333216

`((col(n)-row(n))*col(n)-1)^2`
-/

namespace A082043.P2138902925378333216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ)) * (SequenceMachineLib.triCol n : ℤ) - 1) ^ 2

end

end A082043.P2138902925378333216

namespace A082043

/-- `((col(n)-row(n))*col(n)-1)^2` -/
def P2138902925378333216.Spec : Prop :=
  ∀ n, P2138902925378333216.a n = A082043 n

/-- Found by the tactic `unfold_ring`. -/
theorem P2138902925378333216.correct : P2138902925378333216.Spec := by
  intro n
  simp only [A082043, Nat.add_sub_cancel, A082043.P2138902925378333216.a, A082043.P1888788749395997436.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A082043

/-! ## A082043.P1025111469588909891

`(∑[round(sqrt(2*n))²]+1-n²-(n-C(∑[char[∑[n]]], 2)))²`
-/

namespace A082043.P1025111469588909891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ)) ^ 2

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j + (1 - (n ^ 2 : ℤ)) - ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f2 j) 2 : ℤ))) ^ 2

end

end A082043.P1025111469588909891

namespace A082043

/-- `(∑[round(sqrt(2*n))²]+1-n²-(n-C(∑[char[∑[n]]], 2)))²` -/
def P1025111469588909891.Spec : Prop :=
  ∀ n, P1025111469588909891.a n = A082043 n

end A082043

/-! ## A082043.P660603342059149024

`A077028(n)²`
-/

namespace A082043.P660603342059149024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077028 n ^ 2

end

end A082043.P660603342059149024

namespace A082043

/-- `A077028(n)²` -/
def P660603342059149024.Spec : Prop :=
  ∀ n, P660603342059149024.a n = A082043 n

/-- Found by the tactic `unfold_references`. -/
theorem P660603342059149024.correct : P660603342059149024.Spec := by
  intro n
  simp only [A082043, Nat.add_sub_cancel, A082043.P660603342059149024.a, A082043.P1888788749395997436.a, A077028, A077028.P18404356772921913843.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082043

/-! ## A082043.P10553364820529597400

`(A004247(n)+1)²`
-/

namespace A082043.P10553364820529597400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004247 n + 1) ^ 2

end

end A082043.P10553364820529597400

namespace A082043

/-- `(A004247(n)+1)²` -/
def P10553364820529597400.Spec : Prop :=
  ∀ n, P10553364820529597400.a n = A082043 n

/-- Found by the tactic `unfold_references`. -/
theorem P10553364820529597400.correct : P10553364820529597400.Spec := by
  intro n
  simp only [A082043, Nat.add_sub_cancel, A082043.P10553364820529597400.a, A082043.P1888788749395997436.a, A004247, A004247.P2751605162508615148.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082043

/-! ## A082043.P8193745398850785251

`(2-A176270(n))²`
-/

namespace A082043.P8193745398850785251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A176270 n) ^ 2

end

end A082043.P8193745398850785251

namespace A082043

/-- `(2-A176270(n))²` -/
def P8193745398850785251.Spec : Prop :=
  ∀ n, P8193745398850785251.a n = A082043 n

/-- Found by the tactic `unfold_references`. -/
theorem P8193745398850785251.correct : P8193745398850785251.Spec := by
  intro n
  simp only [A082043, Nat.add_sub_cancel, A082043.P8193745398850785251.a, A082043.P1888788749395997436.a, A176270, A176270.P15264438552937889960.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082043

/-! ## A082043.P13260631994222445140

`(2-A309555(n))²`
-/

namespace A082043.P13260631994222445140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A309555 n) ^ 2

end

end A082043.P13260631994222445140

namespace A082043

/-- `(2-A309555(n))²` -/
def P13260631994222445140.Spec : Prop :=
  ∀ n, P13260631994222445140.a n = A082043 n

/-- Found by the tactic `unfold_references`. -/
theorem P13260631994222445140.correct : P13260631994222445140.Spec := by
  intro n
  simp only [A082043, Nat.add_sub_cancel, A082043.P13260631994222445140.a, A082043.P1888788749395997436.a, A309555, A309555.P13111641592475178072.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082043

/-! ## A082043.P16089506778778778693

`floor(sqrt(A082046(n)))²`
-/

namespace A082043.P16089506778778778693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A082046 n) ^ 2

end

end A082043.P16089506778778778693

namespace A082043

/-- `floor(sqrt(A082046(n)))²` -/
def P16089506778778778693.Spec : Prop :=
  ∀ n, P16089506778778778693.a n = A082043 n

end A082043

/-! ## A082043.P12164941565671582831

`ceil(sqrt(A082039(n)))²`
-/

namespace A082043.P12164941565671582831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A082039 n : ℝ)⌉ ^ 2

end

end A082043.P12164941565671582831

namespace A082043

/-- `ceil(sqrt(A082039(n)))²` -/
def P12164941565671582831.Spec : Prop :=
  ∀ n, P12164941565671582831.a n = A082043 n

end A082043

/-! ## A082043.P8886705191707017158

`ceil(A130154(n+1)/2)²`
-/

namespace A082043.P8886705191707017158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A130154 (n + 1) : ℚ) / 2⌉ ^ 2

end

end A082043.P8886705191707017158

namespace A082043

/-- `ceil(A130154(n+1)/2)²` -/
def P8886705191707017158.Spec : Prop :=
  ∀ n, P8886705191707017158.a n = A082043 n

end A082043

/-! ## A082043.P3538433953174105012

`A008619(A157528(n))²`
-/

namespace A082043.P3538433953174105012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A157528 n).toNat ^ 2

end

end A082043.P3538433953174105012

namespace A082043

/-- `A008619(A157528(n))²` -/
def P3538433953174105012.Spec : Prop :=
  ∀ n, P3538433953174105012.a n = A082043 n

end A082043

/-! ## A082043.P2869373958589522195

`A128139(A056943(n))²`
-/

namespace A082043.P2869373958589522195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128139 (A056943 n).toNat ^ 2

end

end A082043.P2869373958589522195

namespace A082043

/-- `A128139(A056943(n))²` -/
def P2869373958589522195.Spec : Prop :=
  ∀ n, P2869373958589522195.a n = A082043 n

end A082043

/-! ## A082043.P8723298596385308402

`A128139(A083920(n))²`
-/

namespace A082043.P8723298596385308402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128139 (A083920 n).toNat ^ 2

end

end A082043.P8723298596385308402

namespace A082043

/-- `A128139(A083920(n))²` -/
def P8723298596385308402.Spec : Prop :=
  ∀ n, P8723298596385308402.a n = A082043 n

end A082043

/-! ## A082043.P11512714370146980555

`A023444(A309555(n))²`
-/

namespace A082043.P11512714370146980555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A309555 n).toNat ^ 2

end

end A082043.P11512714370146980555

namespace A082043

/-- `A023444(A309555(n))²` -/
def P11512714370146980555.Spec : Prop :=
  ∀ n, P11512714370146980555.a n = A082043 n

end A082043

/-! ## A082043.P18213766142645103475

`A128139(A271439(n))²`
-/

namespace A082043.P18213766142645103475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128139 (A271439 n).toNat ^ 2

end

end A082043.P18213766142645103475

namespace A082043

/-- `A128139(A271439(n))²` -/
def P18213766142645103475.Spec : Prop :=
  ∀ n, P18213766142645103475.a n = A082043 n

end A082043

/-! ## A082043.P13413494796677534682

`A000290(A004247(n)+1)`
-/

namespace A082043.P13413494796677534682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A004247 n + 1).toNat

end

end A082043.P13413494796677534682

namespace A082043

/-- `A000290(A004247(n)+1)` -/
def P13413494796677534682.Spec : Prop :=
  ∀ n, P13413494796677534682.a n = A082043 n

end A082043

/-!
# A082044: Main diagonal of A082043: a(n) = n^4 + 2*n^2 + 1.

The programs for A082044, the canonical program `A082044.P12148917754316249360` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082044 has offset 0).

The definition of A082044 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^4+2*n²+1` (program `A082044.P12148917754316249360`, by `A082044.P12148917754316249360.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A082044.P7522329940687138782

`(n²+1)²`
-/

namespace A082044.P7522329940687138782
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + 1) ^ 2

end

end A082044.P7522329940687138782

namespace A082044

/-- `(n²+1)²` -/
def P7522329940687138782.Spec : Prop :=
  ∀ n, (P7522329940687138782.a n : ℤ) = A082044 n

/-- Found by the tactic `unfold_ring`. -/
theorem P7522329940687138782.correct : P7522329940687138782.Spec := by
  intro n
  simp only [A082044, Nat.add_sub_cancel, A082044.P7522329940687138782.a, A082044.P12148917754316249360.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A082044

/-! ## A082044.P12148917754316249360

`n^4+2*n²+1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A082044

/-- `n^4+2*n²+1` -/
def P12148917754316249360.Spec : Prop :=
  ∀ n, (P12148917754316249360.a n : ℤ) = A082044 n

theorem P12148917754316249360.correct : P12148917754316249360.Spec := by
  intro n
  simp only [A082044]

end A082044

/-!
# A082045: Diagonal sums of number array A082043.

The programs for A082045, the canonical program `A082045.P15761849082746882601` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082045 has offset 0).

The definition of A082045 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A082045.P15761849082746882601

`ogf((1-4x+9x^2-6x^3+4x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A082045

/-- `ogf((1-4x+9x^2-6x^3+4x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P15761849082746882601.Spec : Prop :=
  ∀ n, P15761849082746882601.a n = A082045 n

theorem P15761849082746882601.correct : P15761849082746882601.Spec := by
  intro n
  simp only [A082045]

end A082045

/-! ## A082045.P6271115322043612730

`(n^5+10*n^3+19*n+30)/30`
-/

namespace A082045.P6271115322043612730
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 5 + 10 * n ^ 3 + 19 * n + 30 : ℚ) / 30

end

end A082045.P6271115322043612730

namespace A082045

/-- `(n^5+10*n^3+19*n+30)/30` -/
def P6271115322043612730.Spec : Prop :=
  ∀ n, P6271115322043612730.a n = (A082045 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6271115322043612730.correct : P6271115322043612730.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A082045, Nat.add_sub_cancel, A082045.P6271115322043612730.a, A082045.P15761849082746882601.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A082045

/-! ## A082045.P17081218616934965112

`A082047(n)-∑[C(n, 2)]`
-/

namespace A082045.P17081218616934965112
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082047 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A082045.P17081218616934965112

namespace A082045

/-- `A082047(n)-∑[C(n, 2)]` -/
def P17081218616934965112.Spec : Prop :=
  ∀ n, P17081218616934965112.a n = A082045 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17081218616934965112.correct : P17081218616934965112.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082045] [A082045.P17081218616934965112.f1, A082045.P17081218616934965112.a, A082045.P15761849082746882601.a] [A082047, A082047.P15169976491730658364.a]

end A082045

/-! ## A082045.P4363542377119618585

`∑[A006484(n)+(1-n)²]`
-/

namespace A082045.P4363542377119618585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006484 n + (1 - (n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082045.P4363542377119618585

namespace A082045

/-- `∑[A006484(n)+(1-n)²]` -/
def P4363542377119618585.Spec : Prop :=
  ∀ n, P4363542377119618585.a n = A082045 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4363542377119618585.correct : P4363542377119618585.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A082045, Nat.add_sub_cancel, A082045.P4363542377119618585.f1, A082045.P4363542377119618585.a, A082045.P15761849082746882601.a, A006484, A006484.P1599834729797112259.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -4, 9, -6, 4] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A082045

/-! ## A082045.P3375610126408113960

`A082107(n)-∑[n²-n]`
-/

namespace A082045.P3375610126408113960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082107 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082045.P3375610126408113960

namespace A082045

/-- `A082107(n)-∑[n²-n]` -/
def P3375610126408113960.Spec : Prop :=
  ∀ n, P3375610126408113960.a n = A082045 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3375610126408113960.correct : P3375610126408113960.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082045] [A082045.P3375610126408113960.f1, A082045.P3375610126408113960.a, A082045.P15761849082746882601.a] [A082107, A082107.P16610369451763257318.a]

end A082045

/-! ## A082045.P16238291565589637833

`∑[A103290(n)+C(n, 2)+1]`
-/

namespace A082045.P16238291565589637833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103290 n + (Nat.choose n 2 + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082045.P16238291565589637833

namespace A082045

/-- `∑[A103290(n)+C(n, 2)+1]` -/
def P16238291565589637833.Spec : Prop :=
  ∀ n, P16238291565589637833.a n = A082045 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16238291565589637833.correct : P16238291565589637833.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082045] [A082045.P16238291565589637833.f1, A082045.P16238291565589637833.a, A082045.P15761849082746882601.a] [A103290, A103290.P8332542490144600548.a]

end A082045

/-! ## A082045.P8839086765963427161

`A082114(n)-A135503(n)`
-/

namespace A082045.P8839086765963427161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082114 n - A135503 n

end

end A082045.P8839086765963427161

namespace A082045

/-- `A082114(n)-A135503(n)` -/
def P8839086765963427161.Spec : Prop :=
  ∀ n, P8839086765963427161.a n = A082045 n

end A082045

/-! ## A082045.P4605284795892809014

`∑[A006325(n)+A002061(n)]`
-/

namespace A082045.P4605284795892809014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006325 n + A002061 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082045.P4605284795892809014

namespace A082045

/-- `∑[A006325(n)+A002061(n)]` -/
def P4605284795892809014.Spec : Prop :=
  ∀ n, P4605284795892809014.a n = A082045 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4605284795892809014.correct : P4605284795892809014.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A082045, Nat.add_sub_cancel, A082045.P4605284795892809014.f1, A082045.P4605284795892809014.a, A082045.P15761849082746882601.a, A002061, A002061.P13016590216674735232.a, A006325, A006325.P18271760623299916430.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -4, 9, -6, 4] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A082045

/-! ## A082045.P11779191717201110317

`A000125(n)+∑[A103290(n)]`
-/

namespace A082045.P11779191717201110317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103290 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000125 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082045.P11779191717201110317

namespace A082045

/-- `A000125(n)+∑[A103290(n)]` -/
def P11779191717201110317.Spec : Prop :=
  ∀ n, P11779191717201110317.a n = A082045 n

end A082045

/-! ## A082045.P14278377910436274591

`A082047(n)-∑[A161680(n)]`
-/

namespace A082045.P14278377910436274591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082047 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082045.P14278377910436274591

namespace A082045

/-- `A082047(n)-∑[A161680(n)]` -/
def P14278377910436274591.Spec : Prop :=
  ∀ n, P14278377910436274591.a n = A082045 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14278377910436274591.correct : P14278377910436274591.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082045] [A082045.P14278377910436274591.f1, A082045.P14278377910436274591.a, A082045.P15761849082746882601.a] [A082047, A082047.P15169976491730658364.a, A161680, A161680.P17206074215489759881.a]

end A082045

/-! ## A082045.P13157690716496638576

`A082114(n)-Δ[A050534(n)]`
-/

namespace A082045.P13157690716496638576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050534 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082114 n - (f1 (n + 1) - f1 n)

end

end A082045.P13157690716496638576

namespace A082045

/-- `A082114(n)-Δ[A050534(n)]` -/
def P13157690716496638576.Spec : Prop :=
  ∀ n, P13157690716496638576.a n = A082045 n

end A082045

/-! ## A082045.P16708861754068866926

`2*A082047(n)-A082107(n)`
-/

namespace A082045.P16708861754068866926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A082047 n - A082107 n

end

end A082045.P16708861754068866926

namespace A082045

/-- `2*A082047(n)-A082107(n)` -/
def P16708861754068866926.Spec : Prop :=
  ∀ n, P16708861754068866926.a n = A082045 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16708861754068866926.correct : P16708861754068866926.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A082045, Nat.add_sub_cancel, A082045.P16708861754068866926.a, A082045.P15761849082746882601.a, A082047, A082047.P15169976491730658364.a, A082107, A082107.P16610369451763257318.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -4, 9, -6, 4] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -4, 11, -10, 6] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -4, 10, -8, 5] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A082045

/-! ## A082045.P4911237389220381226

`A082047(n)+n-A004006(n)`
-/

namespace A082045.P4911237389220381226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082047 n + ((n : ℤ) - A004006 n)

end

end A082045.P4911237389220381226

namespace A082045

/-- `A082047(n)+n-A004006(n)` -/
def P4911237389220381226.Spec : Prop :=
  ∀ n, P4911237389220381226.a n = A082045 n

end A082045

/-! ## A082045.P5854532696662030869

`∑[A006325(n)+A051890(n)/2]`
-/

namespace A082045.P5854532696662030869
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006325 n : ℚ) + (A051890 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082045.P5854532696662030869

namespace A082045

/-- `∑[A006325(n)+A051890(n)/2]` -/
def P5854532696662030869.Spec : Prop :=
  ∀ n, P5854532696662030869.a n = (A082045 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P5854532696662030869.correct : P5854532696662030869.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A082045, Nat.add_sub_cancel, A082045.P5854532696662030869.f1, A082045.P5854532696662030869.a, A082045.P15761849082746882601.a, A006325, A006325.P18271760623299916430.a, A051890, A051890.P17202989188408252135.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -4, 9, -6, 4] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A082045

/-! ## A082045.P13661576341889605196

`∑[A002061(n)+A006484(n)-n]`
-/

namespace A082045.P13661576341889605196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002061 n + (A006484 n - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082045.P13661576341889605196

namespace A082045

/-- `∑[A002061(n)+A006484(n)-n]` -/
def P13661576341889605196.Spec : Prop :=
  ∀ n, P13661576341889605196.a n = A082045 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13661576341889605196.correct : P13661576341889605196.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A082045, Nat.add_sub_cancel, A082045.P13661576341889605196.f1, A082045.P13661576341889605196.a, A082045.P15761849082746882601.a, A002061, A002061.P13016590216674735232.a, A006484, A006484.P1599834729797112259.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -4, 9, -6, 4] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A082045

/-! ## A082045.P210357130101432825

`∑[A000124(n)+A103290(n)-n]`
-/

namespace A082045.P210357130101432825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n + (A103290 n - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082045.P210357130101432825

namespace A082045

/-- `∑[A000124(n)+A103290(n)-n]` -/
def P210357130101432825.Spec : Prop :=
  ∀ n, P210357130101432825.a n = A082045 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P210357130101432825.correct : P210357130101432825.Spec := by
  sequence_tactic Tactics.window7_closers_references [A082045] [A082045.P210357130101432825.f1, A082045.P210357130101432825.a, A082045.P15761849082746882601.a] [A000124, A000124.P675563980313077261.a, A103290, A103290.P8332542490144600548.a]

end A082045

/-! ## A082045.P17138610769887390457

`A082047(n)+A082107(n)-A082114(n)`
-/

namespace A082045.P17138610769887390457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082047 n + (A082107 n - A082114 n)

end

end A082045.P17138610769887390457

namespace A082045

/-- `A082047(n)+A082107(n)-A082114(n)` -/
def P17138610769887390457.Spec : Prop :=
  ∀ n, P17138610769887390457.a n = A082045 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17138610769887390457.correct : P17138610769887390457.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A082045, Nat.add_sub_cancel, A082045.P17138610769887390457.a, A082045.P15761849082746882601.a, A082047, A082047.P15169976491730658364.a, A082107, A082107.P16610369451763257318.a, A082114, A082114.P3899548458834920556.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -4, 9, -6, 4] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -4, 12, -12, 7] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -4, 11, -10, 6] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -4, 10, -8, 5] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A082045

/-! ## A082045.P2374168335899073465

`A154324(2*n)-A050534(n)`
-/

namespace A082045.P2374168335899073465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154324 (2 * n) - A050534 n

end

end A082045.P2374168335899073465

namespace A082045

/-- `A154324(2*n)-A050534(n)` -/
def P2374168335899073465.Spec : Prop :=
  ∀ n, P2374168335899073465.a n = A082045 n

end A082045

/-! ## A082045.P11674523569202250464

`A011842(2*n)+Δ[A011827(n+1)]`
-/

namespace A082045.P11674523569202250464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011827 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011842 (2 * n) + (f1 (n + 1) - f1 n)

end

end A082045.P11674523569202250464

namespace A082045

/-- `A011842(2*n)+Δ[A011827(n+1)]` -/
def P11674523569202250464.Spec : Prop :=
  ∀ n, P11674523569202250464.a n = A082045 n

end A082045

/-! ## A082045.P2776361160694496778

`∑[A027625((1-n)²+n)]`
-/

namespace A082045.P2776361160694496778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027625 ((1 - (n : ℤ)) ^ 2 + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082045.P2776361160694496778

namespace A082045

/-- `∑[A027625((1-n)²+n)]` -/
def P2776361160694496778.Spec : Prop :=
  ∀ n, P2776361160694496778.a n = A082045 n

end A082045

/-!
# A082046: Square array, A(n, k) = (k*n)^2 + 3*k*n + 1, read by antidiagonals.

The programs for A082046, the canonical program `A082046.P3826101076602898823` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082046 has offset 0).

The definition of A082046 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(col(n)*(row(n)-col(n)))²+3*col(n)*(row(n)-col(n))+1` (program `A082046.P3826101076602898823`, by `A082046.P3826101076602898823.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A082046.P3826101076602898823

`(col(n)*(row(n)-col(n)))²+3*col(n)*(row(n)-col(n))+1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A082046

/-- `(col(n)*(row(n)-col(n)))²+3*col(n)*(row(n)-col(n))+1` -/
def P3826101076602898823.Spec : Prop :=
  ∀ n, P3826101076602898823.a n = A082046 n

theorem P3826101076602898823.correct : P3826101076602898823.Spec := by
  intro n
  simp only [A082046]

end A082046

/-! ## A082046.P1104864010251561111

`((row(n)-col(n))*col(n))²+3*(row(n)-col(n))*col(n)+1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A082046.P1104864010251561111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * (SequenceMachineLib.triCol n : ℤ)) ^ 2 + 3 * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * (SequenceMachineLib.triCol n : ℤ) + 1

end

end A082046.P1104864010251561111

namespace A082046

/-- `((row(n)-col(n))*col(n))²+3*(row(n)-col(n))*col(n)+1` -/
def P1104864010251561111.Spec : Prop :=
  ∀ n, P1104864010251561111.a n = A082046 n

/-- Found by the tactic `unfold_ring`. -/
theorem P1104864010251561111.correct : P1104864010251561111.Spec := by
  intro n
  simp only [A082046, Nat.add_sub_cancel, A082046.P1104864010251561111.a, A082046.P3826101076602898823.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A082046

/-! ## A082046.P12276949597277932962

`2*A285192(n)+1`
-/

namespace A082046.P12276949597277932962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A285192 n + 1

end

end A082046.P12276949597277932962

namespace A082046

/-- `2*A285192(n)+1` -/
def P12276949597277932962.Spec : Prop :=
  ∀ n, P12276949597277932962.a n = A082046 n

end A082046

/-! ## A082046.P5913462765147390219

`A028387(col(n)*(row(n)-col(n)))`
-/

namespace A082046.P5913462765147390219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028387 ((SequenceMachineLib.triCol n : ℤ) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))).toNat

end

end A082046.P5913462765147390219

namespace A082046

/-- `A028387(col(n)*(row(n)-col(n)))` -/
def P5913462765147390219.Spec : Prop :=
  ∀ n, P5913462765147390219.a n = A082046 n

end A082046

/-! ## A082046.P17005605142776272219

`2*C(A077028(n)+1, 2)-1`
-/

namespace A082046.P17005605142776272219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * Nat.choose (A077028 n + 1).toNat 2 : ℤ) - 1

end

end A082046.P17005605142776272219

namespace A082046

/-- `2*C(A077028(n)+1, 2)-1` -/
def P17005605142776272219.Spec : Prop :=
  ∀ n, P17005605142776272219.a n = A082046 n

end A082046

/-! ## A082046.P17783360286869309044

`2*C(A004247(n)+2, 2)-1`
-/

namespace A082046.P17783360286869309044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * Nat.choose (A004247 n + 2).toNat 2 : ℤ) - 1

end

end A082046.P17783360286869309044

namespace A082046

/-- `2*C(A004247(n)+2, 2)-1` -/
def P17783360286869309044.Spec : Prop :=
  ∀ n, P17783360286869309044.a n = A082046 n

end A082046

/-! ## A082046.P17579805977566531367

`A140144(A130154(n+1))`
-/

namespace A082046.P17579805977566531367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140144 (A130154 (n + 1)).toNat

end

end A082046.P17579805977566531367

namespace A082046

/-- `A140144(A130154(n+1))` -/
def P17579805977566531367.Spec : Prop :=
  ∀ n, P17579805977566531367.a n = A082046 n

end A082046

/-! ## A082046.P4969022299110607380

`A002378(A077028(n))-1`
-/

namespace A082046.P4969022299110607380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 (A077028 n).toNat - 1

end

end A082046.P4969022299110607380

namespace A082046

/-- `A002378(A077028(n))-1` -/
def P4969022299110607380.Spec : Prop :=
  ∀ n, P4969022299110607380.a n = A082046 n

end A082046

/-! ## A082046.P10282283044498739744

`A082043(n)+A004247(n)`
-/

namespace A082046.P10282283044498739744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082043 n + A004247 n

end

end A082046.P10282283044498739744

namespace A082046

/-- `A082043(n)+A004247(n)` -/
def P10282283044498739744.Spec : Prop :=
  ∀ n, P10282283044498739744.a n = A082046 n

/-- Found by the tactic `unfold_references`. -/
theorem P10282283044498739744.correct : P10282283044498739744.Spec := by
  intro n
  simp only [A082046, Nat.add_sub_cancel, A082046.P10282283044498739744.a, A082046.P3826101076602898823.a, A004247, A004247.P2751605162508615148.a, A082043, A082043.P1888788749395997436.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082046

/-! ## A082046.P7768115138171092761

`A082105(n)-A004247(n)`
-/

namespace A082046.P7768115138171092761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082105 n - A004247 n

end

end A082046.P7768115138171092761

namespace A082046

/-- `A082105(n)-A004247(n)` -/
def P7768115138171092761.Spec : Prop :=
  ∀ n, P7768115138171092761.a n = A082046 n

/-- Found by the tactic `unfold_references`. -/
theorem P7768115138171092761.correct : P7768115138171092761.Spec := by
  intro n
  simp only [A082046, Nat.add_sub_cancel, A082046.P7768115138171092761.a, A082046.P3826101076602898823.a, A004247, A004247.P2751605162508615148.a, A082105, A082105.P13591676068290801104.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082046

/-! ## A082046.P12655886369343664121

`A004247(n)+A077028(n)²`
-/

namespace A082046.P12655886369343664121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004247 n + A077028 n ^ 2

end

end A082046.P12655886369343664121

namespace A082046

/-- `A004247(n)+A077028(n)²` -/
def P12655886369343664121.Spec : Prop :=
  ∀ n, P12655886369343664121.a n = A082046 n

/-- Found by the tactic `unfold_references`. -/
theorem P12655886369343664121.correct : P12655886369343664121.Spec := by
  intro n
  simp only [A082046, Nat.add_sub_cancel, A082046.P12655886369343664121.a, A082046.P3826101076602898823.a, A004247, A004247.P2751605162508615148.a, A077028, A077028.P18404356772921913843.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082046

/-! ## A082046.P1107781128232120048

`A296180(n)+A004247(n)²`
-/

namespace A082046.P1107781128232120048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296180 n + A004247 n ^ 2

end

end A082046.P1107781128232120048

namespace A082046

/-- `A296180(n)+A004247(n)²` -/
def P1107781128232120048.Spec : Prop :=
  ∀ n, P1107781128232120048.a n = A082046 n

/-- Found by the tactic `unfold_references`. -/
theorem P1107781128232120048.correct : P1107781128232120048.Spec := by
  intro n
  simp only [A082046, Nat.add_sub_cancel, A082046.P1107781128232120048.a, A082046.P3826101076602898823.a, A004247, A004247.P2751605162508615148.a, A296180, A296180.P14152267377895258393.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082046

/-! ## A082046.P3109068448420112808

`A002378(A004247(n)+1)-1`
-/

namespace A082046.P3109068448420112808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 (A004247 n + 1).toNat - 1

end

end A082046.P3109068448420112808

namespace A082046

/-- `A002378(A004247(n)+1)-1` -/
def P3109068448420112808.Spec : Prop :=
  ∀ n, P3109068448420112808.a n = A082046 n

end A082046

/-! ## A082046.P17668510727006069188

`A002061(A077028(n)+1)-2`
-/

namespace A082046.P17668510727006069188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002061 (A077028 n + 1).toNat - 2

end

end A082046.P17668510727006069188

namespace A082046

/-- `A002061(A077028(n)+1)-2` -/
def P17668510727006069188.Spec : Prop :=
  ∀ n, P17668510727006069188.a n = A082046 n

end A082046

/-! ## A082046.P3224010548263900120

`A002061(A004247(n)+2)-2`
-/

namespace A082046.P3224010548263900120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002061 (A004247 n + 2).toNat - 2

end

end A082046.P3224010548263900120

namespace A082046

/-- `A002061(A004247(n)+2)-2` -/
def P3224010548263900120.Spec : Prop :=
  ∀ n, P3224010548263900120.a n = A082046 n

end A082046

/-! ## A082046.P17039922098130107711

`A082039(n)+2*A004247(n)`
-/

namespace A082046.P17039922098130107711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082039 n + 2 * A004247 n

end

end A082046.P17039922098130107711

namespace A082046

/-- `A082039(n)+2*A004247(n)` -/
def P17039922098130107711.Spec : Prop :=
  ∀ n, P17039922098130107711.a n = A082046 n

/-- Found by the tactic `unfold_references`. -/
theorem P17039922098130107711.correct : P17039922098130107711.Spec := by
  intro n
  simp only [A082046, Nat.add_sub_cancel, A082046.P17039922098130107711.a, A082046.P3826101076602898823.a, A004247, A004247.P2751605162508615148.a, A082039, A082039.P10289297583619271704.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082046

/-! ## A082046.P3561202864542311658

`A082110(n)-2*A004247(n)`
-/

namespace A082046.P3561202864542311658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082110 n - 2 * A004247 n

end

end A082046.P3561202864542311658

namespace A082046

/-- `A082110(n)-2*A004247(n)` -/
def P3561202864542311658.Spec : Prop :=
  ∀ n, P3561202864542311658.a n = A082046 n

/-- Found by the tactic `unfold_references`. -/
theorem P3561202864542311658.correct : P3561202864542311658.Spec := by
  intro n
  simp only [A082046, Nat.add_sub_cancel, A082046.P3561202864542311658.a, A082046.P3826101076602898823.a, A004247, A004247.P2751605162508615148.a, A082110, A082110.P2791386172549189163.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082046

/-! ## A082046.P14431274461847527932

`2*A082043(n)-A082039(n)`
-/

namespace A082046.P14431274461847527932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A082043 n - A082039 n

end

end A082046.P14431274461847527932

namespace A082046

/-- `2*A082043(n)-A082039(n)` -/
def P14431274461847527932.Spec : Prop :=
  ∀ n, P14431274461847527932.a n = A082046 n

/-- Found by the tactic `unfold_references`. -/
theorem P14431274461847527932.correct : P14431274461847527932.Spec := by
  intro n
  simp only [A082046, Nat.add_sub_cancel, A082046.P14431274461847527932.a, A082046.P3826101076602898823.a, A082039, A082039.P10289297583619271704.a, A082043, A082043.P1888788749395997436.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082046

/-! ## A082046.P18089526589542825774

`A082110(n)+A082043(n)-A082105(n)`
-/

namespace A082046.P18089526589542825774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082110 n + A082043 n - A082105 n

end

end A082046.P18089526589542825774

namespace A082046

/-- `A082110(n)+A082043(n)-A082105(n)` -/
def P18089526589542825774.Spec : Prop :=
  ∀ n, P18089526589542825774.a n = A082046 n

/-- Found by the tactic `unfold_references`. -/
theorem P18089526589542825774.correct : P18089526589542825774.Spec := by
  intro n
  simp only [A082046, Nat.add_sub_cancel, A082046.P18089526589542825774.a, A082046.P3826101076602898823.a, A082043, A082043.P1888788749395997436.a, A082105, A082105.P13591676068290801104.a, A082110, A082110.P2791386172549189163.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082046

/-! ## A082046.P18344773042587705420

`A228941(A296180(n))`
-/

namespace A082046.P18344773042587705420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228941 (A296180 n).toNat

end

end A082046.P18344773042587705420

namespace A082046

/-- `A228941(A296180(n))` -/
def P18344773042587705420.Spec : Prop :=
  ∀ n, P18344773042587705420.a n = A082046 n

end A082046

/-!
# A082047: Diagonal sums of number array A082046.

The programs for A082047, the canonical program `A082047.P15169976491730658364` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082047 has offset 0).

The definition of A082047 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A082047.P15169976491730658364

`ogf((1-4x+10x^2-8x^3+5x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A082047

/-- `ogf((1-4x+10x^2-8x^3+5x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P15169976491730658364.Spec : Prop :=
  ∀ n, P15169976491730658364.a n = A082047 n

theorem P15169976491730658364.correct : P15169976491730658364.Spec := by
  intro n
  simp only [A082047]

end A082047

/-! ## A082047.P9786080861743806878

`(n^5+15*n^3+14*n+30)/30`
-/

namespace A082047.P9786080861743806878
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 5 + 15 * n ^ 3 + 14 * n + 30 : ℚ) / 30

end

end A082047.P9786080861743806878

namespace A082047

/-- `(n^5+15*n^3+14*n+30)/30` -/
def P9786080861743806878.Spec : Prop :=
  ∀ n, P9786080861743806878.a n = (A082047 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P9786080861743806878.correct : P9786080861743806878.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A082047, Nat.add_sub_cancel, A082047.P9786080861743806878.a, A082047.P15169976491730658364.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A082047

/-! ## A082047.P6772520596293680850

`A082045(n)+∑[C(n, 2)]`
-/

namespace A082047.P6772520596293680850
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082045 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A082047.P6772520596293680850

namespace A082047

/-- `A082045(n)+∑[C(n, 2)]` -/
def P6772520596293680850.Spec : Prop :=
  ∀ n, P6772520596293680850.a n = A082047 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6772520596293680850.correct : P6772520596293680850.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082047] [A082047.P6772520596293680850.f1, A082047.P6772520596293680850.a, A082047.P15169976491730658364.a] [A082045, A082045.P15761849082746882601.a]

end A082047

/-! ## A082047.P9647570055558145738

`A082114(n)-∑[n²-n]`
-/

namespace A082047.P9647570055558145738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082114 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082047.P9647570055558145738

namespace A082047

/-- `A082114(n)-∑[n²-n]` -/
def P9647570055558145738.Spec : Prop :=
  ∀ n, P9647570055558145738.a n = A082047 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9647570055558145738.correct : P9647570055558145738.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082047] [A082047.P9647570055558145738.f1, A082047.P9647570055558145738.a, A082047.P15169976491730658364.a] [A082114, A082114.P3899548458834920556.a]

end A082047

/-! ## A082047.P8761777916298321725

`∑[A103290(n)+A002061(n)]`
-/

namespace A082047.P8761777916298321725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103290 n + A002061 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082047.P8761777916298321725

namespace A082047

/-- `∑[A103290(n)+A002061(n)]` -/
def P8761777916298321725.Spec : Prop :=
  ∀ n, P8761777916298321725.a n = A082047 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8761777916298321725.correct : P8761777916298321725.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A082047, Nat.add_sub_cancel, A082047.P8761777916298321725.f1, A082047.P8761777916298321725.a, A082047.P15169976491730658364.a, A002061, A002061.P13016590216674735232.a, A103290, A103290.P8332542490144600548.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -4, 10, -8, 5] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A082047

/-! ## A082047.P14923294783234583643

`A082045(n)+∑[A161680(n)]`
-/

namespace A082047.P14923294783234583643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082045 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082047.P14923294783234583643

namespace A082047

/-- `A082045(n)+∑[A161680(n)]` -/
def P14923294783234583643.Spec : Prop :=
  ∀ n, P14923294783234583643.a n = A082047 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14923294783234583643.correct : P14923294783234583643.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082047] [A082047.P14923294783234583643.f1, A082047.P14923294783234583643.a, A082047.P15169976491730658364.a] [A082045, A082045.P15761849082746882601.a, A161680, A161680.P17206074215489759881.a]

end A082047

/-! ## A082047.P15223556269260583862

`A082107(n)-∑[A161680(n)]`
-/

namespace A082047.P15223556269260583862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082107 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082047.P15223556269260583862

namespace A082047

/-- `A082107(n)-∑[A161680(n)]` -/
def P15223556269260583862.Spec : Prop :=
  ∀ n, P15223556269260583862.a n = A082047 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15223556269260583862.correct : P15223556269260583862.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082047] [A082047.P15223556269260583862.f1, A082047.P15223556269260583862.a, A082047.P15169976491730658364.a] [A082107, A082107.P16610369451763257318.a, A161680, A161680.P17206074215489759881.a]

end A082047

/-! ## A082047.P10994315624124686465

`∑[A132366(n)-A155965(n)]`
-/

namespace A082047.P10994315624124686465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132366 n - A155965 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082047.P10994315624124686465

namespace A082047

/-- `∑[A132366(n)-A155965(n)]` -/
def P10994315624124686465.Spec : Prop :=
  ∀ n, P10994315624124686465.a n = A082047 n

end A082047

/-! ## A082047.P346401460812869233

`2*A082107(n)-A082114(n)`
-/

namespace A082047.P346401460812869233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A082107 n - A082114 n

end

end A082047.P346401460812869233

namespace A082047

/-- `2*A082107(n)-A082114(n)` -/
def P346401460812869233.Spec : Prop :=
  ∀ n, P346401460812869233.a n = A082047 n

/-- Found by the tactic `common_recurrence`. -/
theorem P346401460812869233.correct : P346401460812869233.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A082047, Nat.add_sub_cancel, A082047.P346401460812869233.a, A082047.P15169976491730658364.a, A082107, A082107.P16610369451763257318.a, A082114, A082114.P3899548458834920556.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -4, 10, -8, 5] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -4, 12, -12, 7] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -4, 11, -10, 6] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A082047

/-! ## A082047.P7207716719965992479

`A006003(n)+∑[A006325(n)]+1`
-/

namespace A082047.P7207716719965992479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006325 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006003 n + (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A082047.P7207716719965992479

namespace A082047

/-- `A006003(n)+∑[A006325(n)]+1` -/
def P7207716719965992479.Spec : Prop :=
  ∀ n, P7207716719965992479.a n = A082047 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7207716719965992479.correct : P7207716719965992479.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082047] [A082047.P7207716719965992479.f1, A082047.P7207716719965992479.a, A082047.P15169976491730658364.a] [A006003, A006003.P11212673743670392388.a, A006325, A006325.P18271760623299916430.a]

end A082047

/-! ## A082047.P13735769480568199454

`A082045(n)+A082114(n)-A082107(n)`
-/

namespace A082047.P13735769480568199454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082045 n + (A082114 n - A082107 n)

end

end A082047.P13735769480568199454

namespace A082047

/-- `A082045(n)+A082114(n)-A082107(n)` -/
def P13735769480568199454.Spec : Prop :=
  ∀ n, P13735769480568199454.a n = A082047 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13735769480568199454.correct : P13735769480568199454.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A082047, Nat.add_sub_cancel, A082047.P13735769480568199454.a, A082047.P15169976491730658364.a, A082045, A082045.P15761849082746882601.a, A082107, A082107.P16610369451763257318.a, A082114, A082114.P3899548458834920556.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -4, 10, -8, 5] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -4, 12, -12, 7] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -4, 11, -10, 6] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -4, 9, -6, 4] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A082047

/-! ## A082047.P14846791367370116972

`∑[4*A006522(n+1)+1]`
-/

namespace A082047.P14846791367370116972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A006522 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082047.P14846791367370116972

namespace A082047

/-- `∑[4*A006522(n+1)+1]` -/
def P14846791367370116972.Spec : Prop :=
  ∀ n, P14846791367370116972.a n = A082047 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14846791367370116972.correct : P14846791367370116972.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A082047, Nat.add_sub_cancel, A082047.P14846791367370116972.f1, A082047.P14846791367370116972.a, A082047.P15169976491730658364.a, A006522, A006522.P47590687387500014.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -4, 10, -8, 5] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, -5, 10, -9, 4] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A082047

/-!
# A082048: a(n) = least number greater than n having greater smallest prime factor than that of n.

The programs for A082048, there is no canonical definition to state claims against.
-/

/-! ## A082048.P12728225703733161118

`or(A000035(A375073(n+4)), A126762(n+1))`
-/

namespace A082048.P12728225703733161118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000035 (A375073 (n + 4)).toNat) (A126762 (n + 1))

end

end A082048.P12728225703733161118

/-! ## A082048.P2915875519362110245

`or(A000035(A296603(n+2)), A126762(n+1))`
-/

namespace A082048.P2915875519362110245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000035 (A296603 (n + 2)).toNat) (A126762 (n + 1))

end

end A082048.P2915875519362110245

/-! ## A082048.P16499093107050368122

`or(A000035(A341454(3*(n+3))), A126762(n+1))`
-/

namespace A082048.P16499093107050368122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000035 (A341454 (3 * (n + 3))).toNat) (A126762 (n + 1))

end

end A082048.P16499093107050368122

/-! ## A082048.P9359043278971916248

`A126762(n+1)+A011655(A126801(3*n+5))`
-/

namespace A082048.P9359043278971916248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126762 (n + 1) + A011655 (A126801 (3 * n + 5)).toNat

end

end A082048.P9359043278971916248

/-!
# A082050: Sum of divisors of n that are not of the form 3k+1.

The programs for A082050, the canonical program `A082050.P7404403862460474574` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082050 has offset 1).

The definition of A082050 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A082050.P2360878703991427023

`∑{d}[n+1, #]-A078181(n+1)`
-/

namespace A082050.P2360878703991427023
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - A078181 (n + 1)

end

end A082050.P2360878703991427023

namespace A082050

/-- `∑{d}[n+1, #]-A078181(n+1)` -/
def P2360878703991427023.Spec : Prop :=
  ∀ n, P2360878703991427023.a n = A082050 (n + 1)

end A082050

/-! ## A082050.P7404403862460474574

`∑{d}[n+1, #*A011655(#-1)]`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A082050

/-- `∑{d}[n+1, #*A011655(#-1)]` -/
def P7404403862460474574.Spec : Prop :=
  ∀ n, P7404403862460474574.a n = A082050 (n + 1)

theorem P7404403862460474574.correct : P7404403862460474574.Spec := by
  intro n
  simp only [A082050, Nat.add_sub_cancel]

end A082050

/-! ## A082050.P14180323368521618203

`A000203(n+1)-A078181(n+1)`
-/

namespace A082050.P14180323368521618203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A078181 (n + 1)

end

end A082050.P14180323368521618203

namespace A082050

/-- `A000203(n+1)-A078181(n+1)` -/
def P14180323368521618203.Spec : Prop :=
  ∀ n, P14180323368521618203.a n = A082050 (n + 1)

end A082050

/-! ## A082050.P1337643374157378805

`A082051(1+n)-A326503(n+1)`
-/

namespace A082050.P1337643374157378805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082051 (1 + n) - A326503 (n + 1)

end

end A082050.P1337643374157378805

namespace A082050

/-- `A082051(1+n)-A326503(n+1)` -/
def P1337643374157378805.Spec : Prop :=
  ∀ n, P1337643374157378805.a n = A082050 (n + 1)

end A082050

/-! ## A082050.P6124930599914275990

`∑[A340793(n+1)]-A078181(n+1)`
-/

namespace A082050.P6124930599914275990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340793 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A078181 (n + 1)

end

end A082050.P6124930599914275990

namespace A082050

/-- `∑[A340793(n+1)]-A078181(n+1)` -/
def P6124930599914275990.Spec : Prop :=
  ∀ n, P6124930599914275990.a n = A082050 (n + 1)

end A082050

/-! ## A082050.P15445457706267475940

`A074400(n+1)/2-A078181(n+1)`
-/

namespace A082050.P15445457706267475940
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074400 (n + 1) : ℚ) / 2 - (A078181 (n + 1) : ℚ)

end

end A082050.P15445457706267475940

namespace A082050

/-- `A074400(n+1)/2-A078181(n+1)` -/
def P15445457706267475940.Spec : Prop :=
  ∀ n, P15445457706267475940.a n = (A082050 (n + 1) : ℚ)

end A082050

/-! ## A082050.P6296305507291711921

`A000203(n+1)+A078182(n+1)-A046913(n+1)`
-/

namespace A082050.P6296305507291711921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + (A078182 (n + 1) - A046913 (n + 1))

end

end A082050.P6296305507291711921

namespace A082050

/-- `A000203(n+1)+A078182(n+1)-A046913(n+1)` -/
def P6296305507291711921.Spec : Prop :=
  ∀ n, P6296305507291711921.a n = A082050 (n + 1)

end A082050

/-! ## A082050.P6099541232458229112

`A050449(n+1)+A082052(n+1)-A078181(n+1)`
-/

namespace A082050.P6099541232458229112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050449 (n + 1) + (A082052 (n + 1) - A078181 (n + 1))

end

end A082050.P6099541232458229112

namespace A082050

/-- `A050449(n+1)+A082052(n+1)-A078181(n+1)` -/
def P6099541232458229112.Spec : Prop :=
  ∀ n, P6099541232458229112.a n = A082050 (n + 1)

end A082050

/-! ## A082050.P17172140357803558856

`A050452(n+1)+A082053(n+1)-A078181(n+1)`
-/

namespace A082050.P17172140357803558856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050452 (n + 1) + (A082053 (n + 1) - A078181 (n + 1))

end

end A082050.P17172140357803558856

namespace A082050

/-- `A050452(n+1)+A082053(n+1)-A078181(n+1)` -/
def P17172140357803558856.Spec : Prop :=
  ∀ n, P17172140357803558856.a n = A082050 (n + 1)

end A082050

/-! ## A082050.P193944626053353663

`A078182(n+1)+A082051(n+1)-A078181(n+1)`
-/

namespace A082050.P193944626053353663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078182 (n + 1) + (A082051 (n + 1) - A078181 (n + 1))

end

end A082050.P193944626053353663

namespace A082050

/-- `A078182(n+1)+A082051(n+1)-A078181(n+1)` -/
def P193944626053353663.Spec : Prop :=
  ∀ n, P193944626053353663.a n = A082050 (n + 1)

end A082050

/-! ## A082050.P4107891332441338773

`A272027(n+1)-(A078181(n+1)+A074400(n+1))`
-/

namespace A082050.P4107891332441338773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272027 (n + 1) - (A078181 (n + 1) + A074400 (n + 1))

end

end A082050.P4107891332441338773

namespace A082050

/-- `A272027(n+1)-(A078181(n+1)+A074400(n+1))` -/
def P4107891332441338773.Spec : Prop :=
  ∀ n, P4107891332441338773.a n = A082050 (n + 1)

end A082050

/-! ## A082050.P4724546152764885490

`∑{d}[n+1, #*A204418(#)]`
-/

namespace A082050.P4724546152764885490
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A204418 d

end

end A082050.P4724546152764885490

namespace A082050

/-- `∑{d}[n+1, #*A204418(#)]` -/
def P4724546152764885490.Spec : Prop :=
  ∀ n, P4724546152764885490.a n = A082050 (n + 1)

end A082050

/-!
# A082051: Sum of divisors of n that are not of the form 3k+2.

The programs for A082051, the canonical program `A082051.P7351969605481444092` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082051 has offset 1).

The definition of A082051 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A082051.P7351969605481444092

`∑{d}[n+1, #*(#+1)²%3]`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A082051

/-- `∑{d}[n+1, #*(#+1)²%3]` -/
def P7351969605481444092.Spec : Prop :=
  ∀ n, (P7351969605481444092.a n : ℤ) = A082051 (n + 1)

theorem P7351969605481444092.correct : P7351969605481444092.Spec := by
  intro n
  simp only [A082051, Nat.add_sub_cancel]

end A082051

/-! ## A082051.P4655209902000850330

`∑{d}[n+1, #]-A078182(n+1)`
-/

namespace A082051.P4655209902000850330
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - A078182 (n + 1)

end

end A082051.P4655209902000850330

namespace A082051

/-- `∑{d}[n+1, #]-A078182(n+1)` -/
def P4655209902000850330.Spec : Prop :=
  ∀ n, P4655209902000850330.a n = A082051 (n + 1)

end A082051

/-! ## A082051.P10855456005580598364

`∑{d}[n+1, #*A204418(#-1)]`
-/

namespace A082051.P10855456005580598364
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A204418 (d - 1)

end

end A082051.P10855456005580598364

namespace A082051

/-- `∑{d}[n+1, #*A204418(#-1)]` -/
def P10855456005580598364.Spec : Prop :=
  ∀ n, P10855456005580598364.a n = A082051 (n + 1)

end A082051

/-! ## A082051.P15160496989959230527

`A326503(1+n)+A082050(n+1)`
-/

namespace A082051.P15160496989959230527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326503 (1 + n) + A082050 (n + 1)

end

end A082051.P15160496989959230527

namespace A082051

/-- `A326503(1+n)+A082050(n+1)` -/
def P15160496989959230527.Spec : Prop :=
  ∀ n, P15160496989959230527.a n = A082051 (n + 1)

end A082051

/-! ## A082051.P9823592267614738328

`A000203(n+1)-A078182(n+1)`
-/

namespace A082051.P9823592267614738328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A078182 (n + 1)

end

end A082051.P9823592267614738328

namespace A082051

/-- `A000203(n+1)-A078182(n+1)` -/
def P9823592267614738328.Spec : Prop :=
  ∀ n, P9823592267614738328.a n = A082051 (n + 1)

end A082051

/-! ## A082051.P2884195836658341257

`∑{d}[n+1, #]-A082050(A038502(n+1))`
-/

namespace A082051.P2884195836658341257
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - A082050 (A038502 (n + 1)).toNat

end

end A082051.P2884195836658341257

namespace A082051

/-- `∑{d}[n+1, #]-A082050(A038502(n+1))` -/
def P2884195836658341257.Spec : Prop :=
  ∀ n, P2884195836658341257.a n = A082051 (n + 1)

end A082051

/-! ## A082051.P4682633661848061208

`abs(A143348(n+1))-A082050(A038502(n+1))`
-/

namespace A082051.P4682633661848061208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A143348 (n + 1)| - A082050 (A038502 (n + 1)).toNat

end

end A082051.P4682633661848061208

namespace A082051

/-- `abs(A143348(n+1))-A082050(A038502(n+1))` -/
def P4682633661848061208.Spec : Prop :=
  ∀ n, P4682633661848061208.a n = A082051 (n + 1)

end A082051

/-! ## A082051.P12525724048661788426

`A000203(n+1)+A078181(n+1)-A046913(n+1)`
-/

namespace A082051.P12525724048661788426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + (A078181 (n + 1) - A046913 (n + 1))

end

end A082051.P12525724048661788426

namespace A082051

/-- `A000203(n+1)+A078181(n+1)-A046913(n+1)` -/
def P12525724048661788426.Spec : Prop :=
  ∀ n, P12525724048661788426.a n = A082051 (n + 1)

end A082051

/-! ## A082051.P13302568491220903927

`A050449(n+1)+A082052(n+1)-A078182(n+1)`
-/

namespace A082051.P13302568491220903927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050449 (n + 1) + (A082052 (n + 1) - A078182 (n + 1))

end

end A082051.P13302568491220903927

namespace A082051

/-- `A050449(n+1)+A082052(n+1)-A078182(n+1)` -/
def P13302568491220903927.Spec : Prop :=
  ∀ n, P13302568491220903927.a n = A082051 (n + 1)

end A082051

/-! ## A082051.P16520769236986187913

`A050452(n+1)+A082053(n+1)-A078182(n+1)`
-/

namespace A082051.P16520769236986187913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050452 (n + 1) + (A082053 (n + 1) - A078182 (n + 1))

end

end A082051.P16520769236986187913

namespace A082051

/-- `A050452(n+1)+A082053(n+1)-A078182(n+1)` -/
def P16520769236986187913.Spec : Prop :=
  ∀ n, P16520769236986187913.a n = A082051 (n + 1)

end A082051

/-! ## A082051.P13655267212339235858

`A078181(n+1)+A082050(n+1)-A078182(n+1)`
-/

namespace A082051.P13655267212339235858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078181 (n + 1) + (A082050 (n + 1) - A078182 (n + 1))

end

end A082051.P13655267212339235858

namespace A082051

/-- `A078181(n+1)+A082050(n+1)-A078182(n+1)` -/
def P13655267212339235858.Spec : Prop :=
  ∀ n, P13655267212339235858.a n = A082051 (n + 1)

end A082051

/-! ## A082051.P44335564918236859

`∑{d}[n+1, #-#*A022003(#)]`
-/

namespace A082051.P44335564918236859
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ((d : ℤ) - (d : ℤ) * A022003 d)

end

end A082051.P44335564918236859

namespace A082051

/-- `∑{d}[n+1, #-#*A022003(#)]` -/
def P44335564918236859.Spec : Prop :=
  ∀ n, P44335564918236859.a n = A082051 (n + 1)

end A082051

/-! ## A082051.P11004442044992497909

`A000203(n+1)-A293898(3*(n+1))`
-/

namespace A082051.P11004442044992497909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A293898 (3 * (n + 1))

end

end A082051.P11004442044992497909

namespace A082051

/-- `A000203(n+1)-A293898(3*(n+1))` -/
def P11004442044992497909.Spec : Prop :=
  ∀ n, P11004442044992497909.a n = A082051 (n + 1)

end A082051

/-!
# A082052: Sum of divisors of n that are not of the form 4k+1.

The programs for A082052, the canonical program `A082052.P17956952017327585217` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082052 has offset 1).

The definition of A082052 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A082052.P2670626227594560804

`A326050(n+1)+1+n`
-/

namespace A082052.P2670626227594560804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326050 (n + 1) + (1 + n : ℤ)

end

end A082052.P2670626227594560804

namespace A082052

/-- `A326050(n+1)+1+n` -/
def P2670626227594560804.Spec : Prop :=
  ∀ n, P2670626227594560804.a n = A082052 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2670626227594560804.correct : P2670626227594560804.Spec := by
  intro n
  simp only [A082052, Nat.add_sub_cancel, A082052.P2670626227594560804.a, A082052.P17956952017327585217.f1, A082052.P17956952017327585217.a, A166486, A166486.P13501783531280266850.a, A326050, A326050.P4515014402688933711.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082052

/-! ## A082052.P17559196993487043226

`∑{d}[1+n, #]-A050449(n+1)`
-/

namespace A082052.P17559196993487043226
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - A050449 (n + 1)

end

end A082052.P17559196993487043226

namespace A082052

/-- `∑{d}[1+n, #]-A050449(n+1)` -/
def P17559196993487043226.Spec : Prop :=
  ∀ n, P17559196993487043226.a n = A082052 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17559196993487043226.correct : P17559196993487043226.Spec := by
  intro n
  simp only [A082052, Nat.add_sub_cancel, A082052.P17559196993487043226.f1, A082052.P17559196993487043226.a, A082052.P17956952017327585217.f1, A082052.P17956952017327585217.a, A050449, A050449.P3812122387069373176.f1, A050449.P3812122387069373176.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082052

/-! ## A082052.P17956952017327585217

`∑{d}[n+1, #*A166486(#-1)]`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A082052

/-- `∑{d}[n+1, #*A166486(#-1)]` -/
def P17956952017327585217.Spec : Prop :=
  ∀ n, P17956952017327585217.a n = A082052 (n + 1)

theorem P17956952017327585217.correct : P17956952017327585217.Spec := by
  intro n
  simp only [A082052, Nat.add_sub_cancel]

end A082052

/-! ## A082052.P12175487015007985610

`A326049(n+1)+∑[Δ[∑{d}[n, #]]-1]`
-/

namespace A082052.P12175487015007985610
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), d

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326049 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082052.P12175487015007985610

namespace A082052

/-- `A326049(n+1)+∑[Δ[∑{d}[n, #]]-1]` -/
def P12175487015007985610.Spec : Prop :=
  ∀ n, P12175487015007985610.a n = A082052 (n + 1)

end A082052

/-! ## A082052.P13827270839294587064

`A146076(n+1)+∑{d}[n+1, #]-∑{d}[n+1, #%or(3, #)]`
-/

namespace A082052.P13827270839294587064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146076 (n + 1) + (((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - ((∑ d ∈ Nat.divisors (f2 n), d % Nat.lor 3 d : ℕ) : ℤ))

end

end A082052.P13827270839294587064

namespace A082052

/-- `A146076(n+1)+∑{d}[n+1, #]-∑{d}[n+1, #%or(3, #)]` -/
def P13827270839294587064.Spec : Prop :=
  ∀ n, P13827270839294587064.a n = A082052 (n + 1)

end A082052

/-! ## A082052.P7558770281820311217

`A146076(n+1)+A050452(n+1)`
-/

namespace A082052.P7558770281820311217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146076 (n + 1) + A050452 (n + 1)

end

end A082052.P7558770281820311217

namespace A082052

/-- `A146076(n+1)+A050452(n+1)` -/
def P7558770281820311217.Spec : Prop :=
  ∀ n, P7558770281820311217.a n = A082052 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7558770281820311217.correct : P7558770281820311217.Spec := by
  intro n
  simp only [A082052, Nat.add_sub_cancel, A082052.P7558770281820311217.a, A082052.P17956952017327585217.f1, A082052.P17956952017327585217.a, A050452, A050452.P8848155708238405563.a, A146076, A146076.P5513778411624192836.a, A166486, A166486.P13501783531280266850.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000593, A000593.P10331878810394225172.f1, A000593.P10331878810394225172.a, A050449, A050449.P3812122387069373176.f1, A050449.P3812122387069373176.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082052

/-! ## A082052.P6615656708322632761

`A326049(n+1)+A001065(n+1)`
-/

namespace A082052.P6615656708322632761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326049 (n + 1) + A001065 (n + 1)

end

end A082052.P6615656708322632761

namespace A082052

/-- `A326049(n+1)+A001065(n+1)` -/
def P6615656708322632761.Spec : Prop :=
  ∀ n, P6615656708322632761.a n = A082052 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6615656708322632761.correct : P6615656708322632761.Spec := by
  intro n
  simp only [A082052, Nat.add_sub_cancel, A082052.P6615656708322632761.a, A082052.P17956952017327585217.f1, A082052.P17956952017327585217.a, A001065, A001065.P4097147489331274860.a, A166486, A166486.P13501783531280266850.a, A326049, A326049.P12761554379503345949.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A033879, A033879.P5965131822542929609.a, A326050, A326050.P4515014402688933711.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082052

/-! ## A082052.P381550809955488179

`A000203(n+1)-A050449(n+1)`
-/

namespace A082052.P381550809955488179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A050449 (n + 1)

end

end A082052.P381550809955488179

namespace A082052

/-- `A000203(n+1)-A050449(n+1)` -/
def P381550809955488179.Spec : Prop :=
  ∀ n, P381550809955488179.a n = A082052 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P381550809955488179.correct : P381550809955488179.Spec := by
  intro n
  simp only [A082052, Nat.add_sub_cancel, A082052.P381550809955488179.a, A082052.P17956952017327585217.f1, A082052.P17956952017327585217.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A050449, A050449.P3812122387069373176.f1, A050449.P3812122387069373176.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082052

/-! ## A082052.P8580097958982162507

`A082053(n+1)-A050457(n+1)`
-/

namespace A082052.P8580097958982162507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082053 (n + 1) - A050457 (n + 1)

end

end A082052.P8580097958982162507

namespace A082052

/-- `A082053(n+1)-A050457(n+1)` -/
def P8580097958982162507.Spec : Prop :=
  ∀ n, P8580097958982162507.a n = A082052 (n + 1)

end A082052

/-! ## A082052.P4948201199172490378

`A215947(n+1)-A082053(n+1)`
-/

namespace A082052.P4948201199172490378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215947 (n + 1) - A082053 (n + 1)

end

end A082052.P4948201199172490378

namespace A082052

/-- `A215947(n+1)-A082053(n+1)` -/
def P4948201199172490378.Spec : Prop :=
  ∀ n, P4948201199172490378.a n = A082052 (n + 1)

end A082052

/-! ## A082052.P16752152753905675341

`A088580(n+1)-(A050449(n+1)+1)`
-/

namespace A082052.P16752152753905675341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088580 (n + 1) - (A050449 (n + 1) + 1)

end

end A082052.P16752152753905675341

namespace A082052

/-- `A088580(n+1)-(A050449(n+1)+1)` -/
def P16752152753905675341.Spec : Prop :=
  ∀ n, P16752152753905675341.a n = A082052 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16752152753905675341.correct : P16752152753905675341.Spec := by
  intro n
  simp only [A082052, Nat.add_sub_cancel, A082052.P16752152753905675341.a, A082052.P17956952017327585217.f1, A082052.P17956952017327585217.a, A050449, A050449.P3812122387069373176.f1, A050449.P3812122387069373176.a, A088580, A088580.P3089093194242277422.a, A166486, A166486.P13501783531280266850.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082052

/-! ## A082052.P3970186037018507191

`A326049(2*(n+1))-A033879(n+1)`
-/

namespace A082052.P3970186037018507191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326049 (2 * (n + 1)) - A033879 (n + 1)

end

end A082052.P3970186037018507191

namespace A082052

/-- `A326049(2*(n+1))-A033879(n+1)` -/
def P3970186037018507191.Spec : Prop :=
  ∀ n, P3970186037018507191.a n = A082052 (n + 1)

end A082052

/-! ## A082052.P18218099304099585077

`A001065(n+1)+1+n-A050449(n+1)`
-/

namespace A082052.P18218099304099585077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (n + 1) + 1 + (n : ℤ) - A050449 (n + 1)

end

end A082052.P18218099304099585077

namespace A082052

/-- `A001065(n+1)+1+n-A050449(n+1)` -/
def P18218099304099585077.Spec : Prop :=
  ∀ n, P18218099304099585077.a n = A082052 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18218099304099585077.correct : P18218099304099585077.Spec := by
  intro n
  simp only [A082052, Nat.add_sub_cancel, A082052.P18218099304099585077.a, A082052.P17956952017327585217.f1, A082052.P17956952017327585217.a, A001065, A001065.P4097147489331274860.a, A050449, A050449.P3812122387069373176.f1, A050449.P3812122387069373176.a, A166486, A166486.P13501783531280266850.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082052

/-! ## A082052.P7157335142671464739

`A155085(n+1)-(n+1)-A050449(n+1)`
-/

namespace A082052.P7157335142671464739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155085 (n + 1) - (n + 1 : ℤ) - A050449 (n + 1)

end

end A082052.P7157335142671464739

namespace A082052

/-- `A155085(n+1)-(n+1)-A050449(n+1)` -/
def P7157335142671464739.Spec : Prop :=
  ∀ n, P7157335142671464739.a n = A082052 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7157335142671464739.correct : P7157335142671464739.Spec := by
  intro n
  simp only [A082052, Nat.add_sub_cancel, A082052.P7157335142671464739.a, A082052.P17956952017327585217.f1, A082052.P17956952017327585217.a, A050449, A050449.P3812122387069373176.f1, A050449.P3812122387069373176.a, A155085, A155085.P2440965829929837208.a, A166486, A166486.P13501783531280266850.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082052

/-! ## A082052.P15179523111132861825

`A064987(n+1)/(n+1)-A050449(n+1)`
-/

namespace A082052.P15179523111132861825
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064987 (n + 1) : ℚ) / (n + 1 : ℚ) - (A050449 (n + 1) : ℚ)

end

end A082052.P15179523111132861825

namespace A082052

/-- `A064987(n+1)/(n+1)-A050449(n+1)` -/
def P15179523111132861825.Spec : Prop :=
  ∀ n, P15179523111132861825.a n = (A082052 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15179523111132861825.correct : P15179523111132861825.Spec := by
  intro n
  simp only [A082052, Nat.add_sub_cancel, A082052.P15179523111132861825.a, A082052.P17956952017327585217.f1, A082052.P17956952017327585217.a, A050449, A050449.P3812122387069373176.f1, A050449.P3812122387069373176.a, A064987, A064987.P14181610018234257040.a, A166486, A166486.P13501783531280266850.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082052

/-! ## A082052.P5590414878770184344

`2*(n+1)-A033879(n+1)-A050449(n+1)`
-/

namespace A082052.P5590414878770184344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - A033879 (n + 1) - A050449 (n + 1)

end

end A082052.P5590414878770184344

namespace A082052

/-- `2*(n+1)-A033879(n+1)-A050449(n+1)` -/
def P5590414878770184344.Spec : Prop :=
  ∀ n, P5590414878770184344.a n = A082052 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5590414878770184344.correct : P5590414878770184344.Spec := by
  intro n
  simp only [A082052, Nat.add_sub_cancel, A082052.P5590414878770184344.a, A082052.P17956952017327585217.f1, A082052.P17956952017327585217.a, A033879, A033879.P5965131822542929609.a, A050449, A050449.P3812122387069373176.f1, A050449.P3812122387069373176.a, A166486, A166486.P13501783531280266850.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082052

/-! ## A082052.P7932938608000851141

`A000203(n+1)+A050452(n+1)-A000593(n+1)`
-/

namespace A082052.P7932938608000851141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + (A050452 (n + 1) - A000593 (n + 1))

end

end A082052.P7932938608000851141

namespace A082052

/-- `A000203(n+1)+A050452(n+1)-A000593(n+1)` -/
def P7932938608000851141.Spec : Prop :=
  ∀ n, P7932938608000851141.a n = A082052 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7932938608000851141.correct : P7932938608000851141.Spec := by
  intro n
  simp only [A082052, Nat.add_sub_cancel, A082052.P7932938608000851141.a, A082052.P17956952017327585217.f1, A082052.P17956952017327585217.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000593, A000593.P10331878810394225172.f1, A000593.P10331878810394225172.a, A050452, A050452.P8848155708238405563.a, A166486, A166486.P13501783531280266850.a, A050449, A050449.P3812122387069373176.f1, A050449.P3812122387069373176.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082052

/-! ## A082052.P3199327965090753631

`A034448(n+1)+A048146(n+1)-A050449(n+1)`
-/

namespace A082052.P3199327965090753631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034448 (n + 1) + (A048146 (n + 1) - A050449 (n + 1))

end

end A082052.P3199327965090753631

namespace A082052

/-- `A034448(n+1)+A048146(n+1)-A050449(n+1)` -/
def P3199327965090753631.Spec : Prop :=
  ∀ n, P3199327965090753631.a n = A082052 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3199327965090753631.correct : P3199327965090753631.Spec := by
  intro n
  simp only [A082052, Nat.add_sub_cancel, A082052.P3199327965090753631.a, A082052.P17956952017327585217.f1, A082052.P17956952017327585217.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A048146, A048146.P9985884013456677192.a, A050449, A050449.P3812122387069373176.f1, A050449.P3812122387069373176.a, A166486, A166486.P13501783531280266850.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A384050, A384050.P7808103291810137926.a, A000010, A000010.P4673923239450215316.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082052

/-! ## A082052.P14502695679020233162

`A050452(n+1)+A082053(n+1)-A050449(n+1)`
-/

namespace A082052.P14502695679020233162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050452 (n + 1) + (A082053 (n + 1) - A050449 (n + 1))

end

end A082052.P14502695679020233162

namespace A082052

/-- `A050452(n+1)+A082053(n+1)-A050449(n+1)` -/
def P14502695679020233162.Spec : Prop :=
  ∀ n, P14502695679020233162.a n = A082052 (n + 1)

end A082052

/-! ## A082052.P14316809516890407247

`A000593(n+1)+A146076(n+1)-A050449(n+1)`
-/

namespace A082052.P14316809516890407247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000593 (n + 1) + (A146076 (n + 1) - A050449 (n + 1))

end

end A082052.P14316809516890407247

namespace A082052

/-- `A000593(n+1)+A146076(n+1)-A050449(n+1)` -/
def P14316809516890407247.Spec : Prop :=
  ∀ n, P14316809516890407247.a n = A082052 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14316809516890407247.correct : P14316809516890407247.Spec := by
  intro n
  simp only [A082052, Nat.add_sub_cancel, A082052.P14316809516890407247.a, A082052.P17956952017327585217.f1, A082052.P17956952017327585217.a, A000593, A000593.P10331878810394225172.f1, A000593.P10331878810394225172.a, A050449, A050449.P3812122387069373176.f1, A050449.P3812122387069373176.a, A146076, A146076.P5513778411624192836.a, A166486, A166486.P13501783531280266850.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082052

/-!
# A082053: Sum of divisors of n that are not of the form 4k+3.

The programs for A082053, the canonical program `A082053.P222090664895738560` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082053 has offset 1).

The definition of A082053 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A082053.P222090664895738560

`∑{d}[1+n, #%or(3, #)]`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A082053

/-- `∑{d}[1+n, #%or(3, #)]` -/
def P222090664895738560.Spec : Prop :=
  ∀ n, (P222090664895738560.a n : ℤ) = A082053 (n + 1)

theorem P222090664895738560.correct : P222090664895738560.Spec := by
  intro n
  simp only [A082053, Nat.add_sub_cancel]

end A082053

/-! ## A082053.P1735144397960041412

`∑{d}[n+1, #]-A050452(n+1)`
-/

namespace A082053.P1735144397960041412
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - A050452 (n + 1)

end

end A082053.P1735144397960041412

namespace A082053

/-- `∑{d}[n+1, #]-A050452(n+1)` -/
def P1735144397960041412.Spec : Prop :=
  ∀ n, P1735144397960041412.a n = A082053 (n + 1)

end A082053

/-! ## A082053.P9952197596728997406

`∑{d}[n+1, #*A152822(#-1)]`
-/

namespace A082053.P9952197596728997406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A152822 (d - 1)

end

end A082053.P9952197596728997406

namespace A082053

/-- `∑{d}[n+1, #*A152822(#-1)]` -/
def P9952197596728997406.Spec : Prop :=
  ∀ n, P9952197596728997406.a n = A082053 (n + 1)

end A082053

/-! ## A082053.P3307864621520057264

`A050449(n+1)+2*∑{d}[∑[n]%(n+1), #]`
-/

namespace A082053.P3307864621520057264
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) % (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050449 (n + 1) + ((2 * (∑ d ∈ Nat.divisors (f1 n), d) : ℕ) : ℤ)

end

end A082053.P3307864621520057264

namespace A082053

/-- `A050449(n+1)+2*∑{d}[∑[n]%(n+1), #]` -/
def P3307864621520057264.Spec : Prop :=
  ∀ n, P3307864621520057264.a n = A082053 (n + 1)

end A082053

/-! ## A082053.P4188686741822099313

`A082052(1+n)+A050457(n+1)`
-/

namespace A082053.P4188686741822099313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082052 (1 + n) + A050457 (n + 1)

end

end A082053.P4188686741822099313

namespace A082053

/-- `A082052(1+n)+A050457(n+1)` -/
def P4188686741822099313.Spec : Prop :=
  ∀ n, P4188686741822099313.a n = A082053 (n + 1)

end A082053

/-! ## A082053.P13966738374632787826

`A146076(n+1)+A050449(n+1)`
-/

namespace A082053.P13966738374632787826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146076 (n + 1) + A050449 (n + 1)

end

end A082053.P13966738374632787826

namespace A082053

/-- `A146076(n+1)+A050449(n+1)` -/
def P13966738374632787826.Spec : Prop :=
  ∀ n, P13966738374632787826.a n = A082053 (n + 1)

end A082053

/-! ## A082053.P13633315203645706759

`A326052(n+1)+A001065(n+1)`
-/

namespace A082053.P13633315203645706759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326052 (n + 1) + A001065 (n + 1)

end

end A082053.P13633315203645706759

namespace A082053

/-- `A326052(n+1)+A001065(n+1)` -/
def P13633315203645706759.Spec : Prop :=
  ∀ n, P13633315203645706759.a n = A082053 (n + 1)

end A082053

/-! ## A082053.P14199650602204721171

`A000203(n+1)-A050452(n+1)`
-/

namespace A082053.P14199650602204721171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A050452 (n + 1)

end

end A082053.P14199650602204721171

namespace A082053

/-- `A000203(n+1)-A050452(n+1)` -/
def P14199650602204721171.Spec : Prop :=
  ∀ n, P14199650602204721171.a n = A082053 (n + 1)

end A082053

/-! ## A082053.P4025859555642354858

`A215947(n+1)-A082052(n+1)`
-/

namespace A082053.P4025859555642354858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215947 (n + 1) - A082052 (n + 1)

end

end A082053.P4025859555642354858

namespace A082053

/-- `A215947(n+1)-A082052(n+1)` -/
def P4025859555642354858.Spec : Prop :=
  ∀ n, P4025859555642354858.a n = A082053 (n + 1)

end A082053

/-! ## A082053.P8488233974501176344

`A326052(2*(n+1))-A033879(n+1)`
-/

namespace A082053.P8488233974501176344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326052 (2 * (n + 1)) - A033879 (n + 1)

end

end A082053.P8488233974501176344

namespace A082053

/-- `A326052(2*(n+1))-A033879(n+1)` -/
def P8488233974501176344.Spec : Prop :=
  ∀ n, P8488233974501176344.a n = A082053 (n + 1)

end A082053

/-! ## A082053.P10916033095920867717

`A245092(2*n+1)-A082052(A000265(n+1))`
-/

namespace A082053.P10916033095920867717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245092 (2 * n + 1) - A082052 (A000265 (n + 1)).toNat

end

end A082053.P10916033095920867717

namespace A082053

/-- `A245092(2*n+1)-A082052(A000265(n+1))` -/
def P10916033095920867717.Spec : Prop :=
  ∀ n, P10916033095920867717.a n = A082053 (n + 1)

end A082053

/-! ## A082053.P11755664078055992774

`A050449(n+1)+A326052(n+1)+A326050(n+1)`
-/

namespace A082053.P11755664078055992774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050449 (n + 1) + (A326052 (n + 1) + A326050 (n + 1))

end

end A082053.P11755664078055992774

namespace A082053

/-- `A050449(n+1)+A326052(n+1)+A326050(n+1)` -/
def P11755664078055992774.Spec : Prop :=
  ∀ n, P11755664078055992774.a n = A082053 (n + 1)

end A082053

/-! ## A082053.P15034452328907950951

`A000203(n+1)+A050449(n+1)-A000593(n+1)`
-/

namespace A082053.P15034452328907950951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + (A050449 (n + 1) - A000593 (n + 1))

end

end A082053.P15034452328907950951

namespace A082053

/-- `A000203(n+1)+A050449(n+1)-A000593(n+1)` -/
def P15034452328907950951.Spec : Prop :=
  ∀ n, P15034452328907950951.a n = A082053 (n + 1)

end A082053

/-! ## A082053.P17364162854269291463

`A034448(n+1)+A048146(n+1)-A050452(n+1)`
-/

namespace A082053.P17364162854269291463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034448 (n + 1) + (A048146 (n + 1) - A050452 (n + 1))

end

end A082053.P17364162854269291463

namespace A082053

/-- `A034448(n+1)+A048146(n+1)-A050452(n+1)` -/
def P17364162854269291463.Spec : Prop :=
  ∀ n, P17364162854269291463.a n = A082053 (n + 1)

end A082053

/-! ## A082053.P6840315117050135920

`A050449(n+1)+A082052(n+1)-A050452(n+1)`
-/

namespace A082053.P6840315117050135920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050449 (n + 1) + (A082052 (n + 1) - A050452 (n + 1))

end

end A082053.P6840315117050135920

namespace A082053

/-- `A050449(n+1)+A082052(n+1)-A050452(n+1)` -/
def P6840315117050135920.Spec : Prop :=
  ∀ n, P6840315117050135920.a n = A082053 (n + 1)

end A082053

/-! ## A082053.P12340685251680657225

`A078181(n+1)+A082050(n+1)-A050452(n+1)`
-/

namespace A082053.P12340685251680657225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078181 (n + 1) + (A082050 (n + 1) - A050452 (n + 1))

end

end A082053.P12340685251680657225

namespace A082053

/-- `A078181(n+1)+A082050(n+1)-A050452(n+1)` -/
def P12340685251680657225.Spec : Prop :=
  ∀ n, P12340685251680657225.a n = A082053 (n + 1)

end A082053

/-! ## A082053.P11779253562797805384

`A078182(n+1)+A082051(n+1)-A050452(n+1)`
-/

namespace A082053.P11779253562797805384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078182 (n + 1) + (A082051 (n + 1) - A050452 (n + 1))

end

end A082053.P11779253562797805384

namespace A082053

/-- `A078182(n+1)+A082051(n+1)-A050452(n+1)` -/
def P11779253562797805384.Spec : Prop :=
  ∀ n, P11779253562797805384.a n = A082053 (n + 1)

end A082053

/-! ## A082053.P3824754061486504620

`A000203(n+1)+A146076(n+1)-A082052(n+1)`
-/

namespace A082053.P3824754061486504620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + (A146076 (n + 1) - A082052 (n + 1))

end

end A082053.P3824754061486504620

namespace A082053

/-- `A000203(n+1)+A146076(n+1)-A082052(n+1)` -/
def P3824754061486504620.Spec : Prop :=
  ∀ n, P3824754061486504620.a n = A082053 (n + 1)

end A082053

/-! ## A082053.P15053527734950540389

`A082052(n+1)+A326052(n+1)-A326049(n+1)`
-/

namespace A082053.P15053527734950540389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082052 (n + 1) + (A326052 (n + 1) - A326049 (n + 1))

end

end A082053.P15053527734950540389

namespace A082053

/-- `A082052(n+1)+A326052(n+1)-A326049(n+1)` -/
def P15053527734950540389.Spec : Prop :=
  ∀ n, P15053527734950540389.a n = A082053 (n + 1)

end A082053

/-! ## A082053.P1114749509709291498

`A146076(n+1)+A245092(2*n+1)-A082052(n+1)`
-/

namespace A082053.P1114749509709291498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146076 (n + 1) + (A245092 (2 * n + 1) - A082052 (n + 1))

end

end A082053.P1114749509709291498

namespace A082053

/-- `A146076(n+1)+A245092(2*n+1)-A082052(n+1)` -/
def P1114749509709291498.Spec : Prop :=
  ∀ n, P1114749509709291498.a n = A082053 (n + 1)

end A082053

/-!
# A082054: Sum of common prime divisors (without multiplicity) of sigma(n) and phi(n).

The programs for A082054, the canonical program `A082054.P15616235198643098512` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082054 has offset 1).

The definition of A082054 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A082054.P15616235198643098512

`A008472(A009223(n+1))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A082054

/-- `A008472(A009223(n+1))` -/
def P15616235198643098512.Spec : Prop :=
  ∀ n, P15616235198643098512.a n = A082054 (n + 1)

theorem P15616235198643098512.correct : P15616235198643098512.Spec := by
  intro n
  simp only [A082054, Nat.add_sub_cancel]

end A082054

/-! ## A082054.P5992801574764942473

`∑{p}[A009223(1+n), #]`
-/

namespace A082054.P5992801574764942473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009223 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A082054.P5992801574764942473

namespace A082054

/-- `∑{p}[A009223(1+n), #]` -/
def P5992801574764942473.Spec : Prop :=
  ∀ n, (P5992801574764942473.a n : ℤ) = A082054 (n + 1)

end A082054

/-! ## A082054.P3591400788578954937

`∑{p}[A082055(1+n), #]`
-/

namespace A082054.P3591400788578954937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082055 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A082054.P3591400788578954937

namespace A082054

/-- `∑{p}[A082055(1+n), #]` -/
def P3591400788578954937.Spec : Prop :=
  ∀ n, (P3591400788578954937.a n : ℤ) = A082054 (n + 1)

end A082054

/-! ## A082054.P8723897361430239752

`A001414(A082055(n+1))`
-/

namespace A082054.P8723897361430239752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (A082055 (n + 1)).toNat

end

end A082054.P8723897361430239752

namespace A082054

/-- `A001414(A082055(n+1))` -/
def P8723897361430239752.Spec : Prop :=
  ∀ n, P8723897361430239752.a n = A082054 (n + 1)

end A082054

/-! ## A082054.P9751455634843297070

`∑{p}[A062354(n+1)/A009286(n+1), #]`
-/

namespace A082054.P9751455634843297070
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062354 (n + 1) : ℚ) / (A009286 (n + 1) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, p

end

end A082054.P9751455634843297070

namespace A082054

/-- `∑{p}[A062354(n+1)/A009286(n+1), #]` -/
def P9751455634843297070.Spec : Prop :=
  ∀ n, (P9751455634843297070.a n : ℤ) = A082054 (n + 1)

end A082054

/-! ## A082054.P1636457897158827438

`∑{p}[A000203(n+1)/A289336(n+1), #]`
-/

namespace A082054.P1636457897158827438
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (A289336 (n + 1) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, p

end

end A082054.P1636457897158827438

namespace A082054

/-- `∑{p}[A000203(n+1)/A289336(n+1), #]` -/
def P1636457897158827438.Spec : Prop :=
  ∀ n, (P1636457897158827438.a n : ℤ) = A082054 (n + 1)

end A082054

/-! ## A082054.P11891854840292238104

`∑{p}[gcd(A000010(n+1), A000203(n+1)), #]`
-/

namespace A082054.P11891854840292238104
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000010 (n + 1)) (A000203 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), p

end

end A082054.P11891854840292238104

namespace A082054

/-- `∑{p}[gcd(A000010(n+1), A000203(n+1)), #]` -/
def P11891854840292238104.Spec : Prop :=
  ∀ n, (P11891854840292238104.a n : ℤ) = A082054 (n + 1)

end A082054

/-! ## A082054.P189974933551779465

`A322590(A082055(n+1))-A082057(A082055(n+1)²)`
-/

namespace A082054.P189974933551779465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322590 (A082055 (n + 1)).toNat - A082057 (A082055 (n + 1) ^ 2).toNat

end

end A082054.P189974933551779465

namespace A082054

/-- `A322590(A082055(n+1))-A082057(A082055(n+1)²)` -/
def P189974933551779465.Spec : Prop :=
  ∀ n, P189974933551779465.a n = A082054 (n + 1)

end A082054

/-!
# A082055: Product of common prime-divisors (without multiplicity) of sigma(n) and phi(n).

The programs for A082055, the canonical program `A082055.P17660834440611057659` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082055 has offset 1).

The definition of A082055 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A082055.P17660834440611057659

`A007947(A009223(n+1))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A082055

/-- `A007947(A009223(n+1))` -/
def P17660834440611057659.Spec : Prop :=
  ∀ n, P17660834440611057659.a n = A082055 (n + 1)

theorem P17660834440611057659.correct : P17660834440611057659.Spec := by
  intro n
  simp only [A082055, Nat.add_sub_cancel]

end A082055

/-! ## A082055.P122746535646178581

`∏{p}[A009223(1+n), #]`
-/

namespace A082055.P122746535646178581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009223 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A082055.P122746535646178581

namespace A082055

/-- `∏{p}[A009223(1+n), #]` -/
def P122746535646178581.Spec : Prop :=
  ∀ n, (P122746535646178581.a n : ℤ) = A082055 (n + 1)

end A082055

/-! ## A082055.P11502500495226908657

`gcd(∑{d}[n+1, #], A080400(n+1))`
-/

namespace A082055.P11502500495226908657
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) (A080400 (n + 1))

end

end A082055.P11502500495226908657

namespace A082055

/-- `gcd(∑{d}[n+1, #], A080400(n+1))` -/
def P11502500495226908657.Spec : Prop :=
  ∀ n, (P11502500495226908657.a n : ℤ) = A082055 (n + 1)

end A082055

/-! ## A082055.P16944057684175912533

`gcd(A000203(n+1), A080400(n+1))`
-/

namespace A082055.P16944057684175912533
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000203 (n + 1)) (A080400 (n + 1))

end

end A082055.P16944057684175912533

namespace A082055

/-- `gcd(A000203(n+1), A080400(n+1))` -/
def P16944057684175912533.Spec : Prop :=
  ∀ n, (P16944057684175912533.a n : ℤ) = A082055 (n + 1)

end A082055

/-! ## A082055.P1145079714488862685

`gcd(A002246(n+1), A080398(n+1))`
-/

namespace A082055.P1145079714488862685
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002246 (n + 1)) (A080398 (n + 1))

end

end A082055.P1145079714488862685

namespace A082055

/-- `gcd(A002246(n+1), A080398(n+1))` -/
def P1145079714488862685.Spec : Prop :=
  ∀ n, (P1145079714488862685.a n : ℤ) = A082055 (n + 1)

end A082055

/-! ## A082055.P10920197980840182099

`gcd(A009223(n+1), A034386(2*A009223(n+1)))`
-/

namespace A082055.P10920197980840182099
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A009223 (n + 1)) (A034386 (2 * A009223 (n + 1)).toNat)

end

end A082055.P10920197980840182099

namespace A082055

/-- `gcd(A009223(n+1), A034386(2*A009223(n+1)))` -/
def P10920197980840182099.Spec : Prop :=
  ∀ n, (P10920197980840182099.a n : ℤ) = A082055 (n + 1)

end A082055

/-! ## A082055.P2557329758673776007

`gcd(A009223(n+1), A034386(n))`
-/

namespace A082055.P2557329758673776007
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A009223 (n + 1)) (A034386 n)

end

end A082055.P2557329758673776007

namespace A082055

/-- `gcd(A009223(n+1), A034386(n))` -/
def P2557329758673776007.Spec : Prop :=
  ∀ n, (P2557329758673776007.a n : ℤ) = A082055 (n + 1)

end A082055

/-! ## A082055.P6416561161051224656

`gcd(A077099(n+1), A330030(n))`
-/

namespace A082055.P6416561161051224656
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A077099 (n + 1)) (A330030 n)

end

end A082055.P6416561161051224656

namespace A082055

/-- `gcd(A077099(n+1), A330030(n))` -/
def P6416561161051224656.Spec : Prop :=
  ∀ n, (P6416561161051224656.a n : ℤ) = A082055 (n + 1)

end A082055

/-! ## A082055.P4801920328962908601

`A009223(n+1)²/A003557(A009223(n+1)²)`
-/

namespace A082055.P4801920328962908601
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009223 (n + 1) ^ 2 : ℚ) / (A003557 (A009223 (n + 1) ^ 2).toNat : ℚ)

end

end A082055.P4801920328962908601

namespace A082055

/-- `A009223(n+1)²/A003557(A009223(n+1)²)` -/
def P4801920328962908601.Spec : Prop :=
  ∀ n, P4801920328962908601.a n = (A082055 (n + 1) : ℚ)

end A082055

/-! ## A082055.P127219473478434523

`gcd(A058250(n), A077099(n+1))`
-/

namespace A082055.P127219473478434523
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A058250 n) (A077099 (n + 1))

end

end A082055.P127219473478434523

namespace A082055

/-- `gcd(A058250(n), A077099(n+1))` -/
def P127219473478434523.Spec : Prop :=
  ∀ n, (P127219473478434523.a n : ℤ) = A082055 (n + 1)

end A082055

/-!
# A082057: Least x=a(n) such that product of common prime-divisors [without multiplicity] of sigma(x) and phi(x) equals n; or 0 if n is not a squarefree number or if no such x exists. Among indices n only squarefree numbers arise because multiplicity of prime factors is ignored.

The programs for A082057, there is no canonical definition to state claims against.
-/

/-! ## A082057.P877184799058103993

`A073815(n+1)*A319367(A104429(n))`
-/

namespace A082057.P877184799058103993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073815 (n + 1) * A319367 (A104429 n).toNat

end

end A082057.P877184799058103993

/-! ## A082057.P18401789151607101285

`A073815(n+1)*A354034(A129123(n))`
-/

namespace A082057.P18401789151607101285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073815 (n + 1) * A354034 (A129123 n).toNat

end

end A082057.P18401789151607101285

/-! ## A082057.P2902955263477777816

`A073815(n+1)*A342005(A184949(n))`
-/

namespace A082057.P2902955263477777816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073815 (n + 1) * A342005 (A184949 n).toNat

end

end A082057.P2902955263477777816

/-!
# A082058: a(n) is the smallest k such that prime(k) contains the digits of n as a substring.

The programs for A082058, there is no canonical definition to state claims against.
-/

/-! ## A082058.P5386501519611207536

`A000720(A062584(n))`
-/

namespace A082058.P5386501519611207536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A062584 n).toNat

end

end A082058.P5386501519611207536

/-! ## A082058.P7333874980572810762

`∑{d}[A062584(n), A061395(#)]`
-/

namespace A082058.P7333874980572810762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062584 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A061395 d

end

end A082058.P7333874980572810762

/-! ## A082058.P6262802589594630522

`A066328(2*A062584(n)-A062584(n))`
-/

namespace A082058.P6262802589594630522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066328 (2 * A062584 n - A062584 n).toNat

end

end A082058.P6262802589594630522

/-! ## A082058.P8735473273754334276

`A061395(2*A062584(n))`
-/

namespace A082058.P8735473273754334276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (2 * A062584 n).toNat

end

end A082058.P8735473273754334276

/-! ## A082058.P5448869769072350591

`A290103(2*A062584(n))`
-/

namespace A082058.P5448869769072350591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290103 (2 * A062584 n).toNat

end

end A082058.P5448869769072350591

/-! ## A082058.P5394075702773513192

`A075167(2*A062584(n))-1`
-/

namespace A082058.P5394075702773513192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075167 (2 * A062584 n).toNat - 1

end

end A082058.P5394075702773513192

/-! ## A082058.P16442881469041984667

`A085608(A062584(2*n-n))`
-/

namespace A082058.P16442881469041984667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085608 (A062584 (2 * n - n)).toNat

end

end A082058.P16442881469041984667

/-!
# A082059: Numbers k such that k, sigma(k) and phi(k) have the same decimal digits (ignoring multiplicity).

The programs for A082059, there is no canonical definition to state claims against.
-/

/-! ## A082059.P4775446072140017867

`∩[A082060(n+1), A249899(n+1)]`
-/

namespace A082059.P4775446072140017867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082060 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249899 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A082059.P4775446072140017867

/-!
# A082060: Numbers k such that k and phi(k) have the same distinct decimal digits.

The programs for A082060, there is no canonical definition to state claims against.
-/

/-! ## A082060.P13388240147298714053

`or(A048785(10^n), A054486(n))`
-/

namespace A082060.P13388240147298714053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A048785 (10 ^ n)) (A054486 n)

end

end A082060.P13388240147298714053

/-!
# A082061: Greatest common prime divisor of n and phi(n)=A000010(n); a(n)=1 if no common prime divisor exists.

The programs for A082061, the canonical program `A082061.P10175946465592589706` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082061 has offset 1).

The definition of A082061 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A082061.P10175946465592589706

`A006530(A009195(n+1))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A082061

/-- `A006530(A009195(n+1))` -/
def P10175946465592589706.Spec : Prop :=
  ∀ n, P10175946465592589706.a n = A082061 (n + 1)

theorem P10175946465592589706.correct : P10175946465592589706.Spec := by
  intro n
  simp only [A082061, Nat.add_sub_cancel]

end A082061

/-! ## A082061.P4154647670255660473

`A006530(gcd(A000010(n+1), n+1))`
-/

namespace A082061.P4154647670255660473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (Int.gcd (A000010 (n + 1)) (n + 1 : ℤ))

end

end A082061.P4154647670255660473

namespace A082061

/-- `A006530(gcd(A000010(n+1), n+1))` -/
def P4154647670255660473.Spec : Prop :=
  ∀ n, P4154647670255660473.a n = A082061 (n + 1)

end A082061

/-! ## A082061.P418637169967605232

`A006530(gcd(n+1, (n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]))`
-/

namespace A082061.P418637169967605232
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (Int.gcd (n + 1 : ℤ) (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ))))

end

end A082061.P418637169967605232

namespace A082061

/-- `A006530(gcd(n+1, (n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]))` -/
def P418637169967605232.Spec : Prop :=
  ∀ n, P418637169967605232.a n = A082061 (n + 1)

end A082061

/-! ## A082061.P4917480957834455337

`A002034(∏{p}[A009195(n+1), #])`
-/

namespace A082061.P4917480957834455337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009195 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A082061.P4917480957834455337

namespace A082061

/-- `A002034(∏{p}[A009195(n+1), #])` -/
def P4917480957834455337.Spec : Prop :=
  ∀ n, P4917480957834455337.a n = A082061 (n + 1)

end A082061

/-! ## A082061.P11240429834131257557

`A362414(2*A009195(n+1)²)`
-/

namespace A082061.P11240429834131257557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362414 (2 * A009195 (n + 1) ^ 2).toNat

end

end A082061.P11240429834131257557

namespace A082061

/-- `A362414(2*A009195(n+1)²)` -/
def P11240429834131257557.Spec : Prop :=
  ∀ n, P11240429834131257557.a n = A082061 (n + 1)

end A082061

/-! ## A082061.P7093325279641298760

`A109395(A050399(A009195(A009195(A050399(n+1)))))`
-/

namespace A082061.P7093325279641298760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109395 (A050399 (A009195 (A009195 (A050399 (n + 1)).toNat).toNat).toNat).toNat

end

end A082061.P7093325279641298760

namespace A082061

/-- `A109395(A050399(A009195(A009195(A050399(n+1)))))` -/
def P7093325279641298760.Spec : Prop :=
  ∀ n, P7093325279641298760.a n = A082061 (n + 1)

end A082061

/-!
# A082062: Greatest common prime-divisor of n and sigma(n)=A000203(n); a(n)=1 if no common prime-divisor exists.

The programs for A082062, the canonical program `A082062.P16609852978023058169` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082062 has offset 1).

The definition of A082062 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A082062.P16609852978023058169

`A006530(gcd(A000203(n+1), n+1))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A082062

/-- `A006530(gcd(A000203(n+1), n+1))` -/
def P16609852978023058169.Spec : Prop :=
  ∀ n, P16609852978023058169.a n = A082062 (n + 1)

theorem P16609852978023058169.correct : P16609852978023058169.Spec := by
  intro n
  simp only [A082062, Nat.add_sub_cancel]

end A082062

/-! ## A082062.P9793338050541628794

`A006530(gcd(1+n, ∑{d}[1+n, #]))`
-/

namespace A082062.P9793338050541628794
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (Nat.gcd (1 + n) (∑ d ∈ Nat.divisors (f1 n), d))

end

end A082062.P9793338050541628794

namespace A082062

/-- `A006530(gcd(1+n, ∑{d}[1+n, #]))` -/
def P9793338050541628794.Spec : Prop :=
  ∀ n, P9793338050541628794.a n = A082062 (n + 1)

end A082062

/-! ## A082062.P13010167077630677471

`A082061(A009194(n+1)²)`
-/

namespace A082062.P13010167077630677471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082061 (A009194 (n + 1) ^ 2).toNat

end

end A082062.P13010167077630677471

namespace A082062

/-- `A082061(A009194(n+1)²)` -/
def P13010167077630677471.Spec : Prop :=
  ∀ n, P13010167077630677471.a n = A082062 (n + 1)

end A082062

/-! ## A082062.P14917275192167134115

`A094701(A009194(n+1)²)`
-/

namespace A082062.P14917275192167134115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094701 (A009194 (n + 1) ^ 2).toNat

end

end A082062.P14917275192167134115

namespace A082062

/-- `A094701(A009194(n+1)²)` -/
def P14917275192167134115.Spec : Prop :=
  ∀ n, P14917275192167134115.a n = A082062 (n + 1)

end A082062

/-! ## A082062.P17671249724829866847

`A009194(n+1)²/A009195(A009194(n+1)²)`
-/

namespace A082062.P17671249724829866847
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009194 (n + 1) ^ 2 : ℚ) / (A009195 (A009194 (n + 1) ^ 2).toNat : ℚ)

end

end A082062.P17671249724829866847

namespace A082062

/-- `A009194(n+1)²/A009195(A009194(n+1)²)` -/
def P17671249724829866847.Spec : Prop :=
  ∀ n, P17671249724829866847.a n = (A082062 (n + 1) : ℚ)

end A082062

/-!
# A082063: Greatest common prime divisor of n and sigma_2(n) = A001157(n), or 1 if the two are relatively prime.

The programs for A082063, the canonical program `A082063.P10120746227278277568` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082063 has offset 1).

The definition of A082063 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A082063.P10120746227278277568

`A006530(A179930(n+1))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A082063

/-- `A006530(A179930(n+1))` -/
def P10120746227278277568.Spec : Prop :=
  ∀ n, P10120746227278277568.a n = A082063 (n + 1)

theorem P10120746227278277568.correct : P10120746227278277568.Spec := by
  intro n
  simp only [A082063, Nat.add_sub_cancel]

end A082063

/-! ## A082063.P5940156682614703344

`A006530(gcd(n+1, ∑{d}[n+1, #²]))`
-/

namespace A082063.P5940156682614703344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (Nat.gcd (n + 1) (∑ d ∈ Nat.divisors (f1 n), d ^ 2))

end

end A082063.P5940156682614703344

namespace A082063

/-- `A006530(gcd(n+1, ∑{d}[n+1, #²]))` -/
def P5940156682614703344.Spec : Prop :=
  ∀ n, P5940156682614703344.a n = A082063 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P5940156682614703344.correct : P5940156682614703344.Spec := by
  sequence_tactic Tactics.offset_window_closers [A082063] [A082063.P5940156682614703344.f1, A082063.P5940156682614703344.a, A082063.P10120746227278277568.a] []

end A082063

/-! ## A082063.P5170737803725672798

`A082061(A179930(n+1)²)`
-/

namespace A082063.P5170737803725672798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082061 (A179930 (n + 1) ^ 2).toNat

end

end A082063.P5170737803725672798

namespace A082063

/-- `A082061(A179930(n+1)²)` -/
def P5170737803725672798.Spec : Prop :=
  ∀ n, P5170737803725672798.a n = A082063 (n + 1)

end A082063

/-! ## A082063.P5826610153552881481

`A374433(A065879(n+1))`
-/

namespace A082063.P5826610153552881481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374433 (A065879 (n + 1)).toNat

end

end A082063.P5826610153552881481

namespace A082063

/-- `A374433(A065879(n+1))` -/
def P5826610153552881481.Spec : Prop :=
  ∀ n, P5826610153552881481.a n = A082063 (n + 1)

end A082063

/-!
# A082064: Greatest common prime-divisor of phi(n) and sigma(n) = A000203(n); a(n)=1 if no common prime-divisor exists.

The programs for A082064, the canonical program `A082064.P2877609420070187158` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082064 has offset 1).

The definition of A082064 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A082064.P2877609420070187158

`A006530(A009223(n+1))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A082064

/-- `A006530(A009223(n+1))` -/
def P2877609420070187158.Spec : Prop :=
  ∀ n, P2877609420070187158.a n = A082064 (n + 1)

theorem P2877609420070187158.correct : P2877609420070187158.Spec := by
  intro n
  simp only [A082064, Nat.add_sub_cancel]

end A082064

/-! ## A082064.P15540414831519012311

`A006530(gcd(A000010(n+1), A000203(n+1)))`
-/

namespace A082064.P15540414831519012311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (Int.gcd (A000010 (n + 1)) (A000203 (n + 1)))

end

end A082064.P15540414831519012311

namespace A082064

/-- `A006530(gcd(A000010(n+1), A000203(n+1)))` -/
def P15540414831519012311.Spec : Prop :=
  ∀ n, P15540414831519012311.a n = A082064 (n + 1)

end A082064

/-! ## A082064.P16744971243817309262

`A002034(A082055(1+n))`
-/

namespace A082064.P16744971243817309262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (A082055 (1 + n)).toNat

end

end A082064.P16744971243817309262

namespace A082064

/-- `A002034(A082055(1+n))` -/
def P16744971243817309262.Spec : Prop :=
  ∀ n, P16744971243817309262.a n = A082064 (n + 1)

end A082064

/-! ## A082064.P2793543649663987676

`A082061(A082055(n+1)²)`
-/

namespace A082064.P2793543649663987676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082061 (A082055 (n + 1) ^ 2).toNat

end

end A082064.P2793543649663987676

namespace A082064

/-- `A082061(A082055(n+1)²)` -/
def P2793543649663987676.Spec : Prop :=
  ∀ n, P2793543649663987676.a n = A082064 (n + 1)

end A082064

/-! ## A082064.P10639647321386493772

`A082061(A009223(n+1)²)`
-/

namespace A082064.P10639647321386493772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082061 (A009223 (n + 1) ^ 2).toNat

end

end A082064.P10639647321386493772

namespace A082064

/-- `A082061(A009223(n+1)²)` -/
def P10639647321386493772.Spec : Prop :=
  ∀ n, P10639647321386493772.a n = A082064 (n + 1)

end A082064

/-!
# A082065: Greatest common prime-divisor of phi(n)=A000010(n) and sigma(2,n) = A001157(n); a(n) = 1 if no common prime-divisor exists.

The programs for A082065, the canonical program `A082065.P11240319164682169117` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082065 has offset 1).

The definition of A082065 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A082065.P11240319164682169117

`A006530(gcd(A000010(n+1), ∑{d}[n+1, #²]))`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A082065

/-- `A006530(gcd(A000010(n+1), ∑{d}[n+1, #²]))` -/
def P11240319164682169117.Spec : Prop :=
  ∀ n, P11240319164682169117.a n = A082065 (n + 1)

theorem P11240319164682169117.correct : P11240319164682169117.Spec := by
  intro n
  simp only [A082065, Nat.add_sub_cancel]

end A082065

/-! ## A082065.P2476902894934016235

`2-A093709((n+1)^3)`
-/

namespace A082065.P2476902894934016235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A093709 ((n + 1) ^ 3)

end

end A082065.P2476902894934016235

namespace A082065

/-- `2-A093709((n+1)^3)` -/
def P2476902894934016235.Spec : Prop :=
  ∀ n, P2476902894934016235.a n = A082065 (n + 1)

end A082065

/-! ## A082065.P3814567110485628392

`A051881(A208851(n))`
-/

namespace A082065.P3814567110485628392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051881 (A208851 n).toNat

end

end A082065.P3814567110485628392

namespace A082065

/-- `A051881(A208851(n))` -/
def P3814567110485628392.Spec : Prop :=
  ∀ n, P3814567110485628392.a n = A082065 (n + 1)

end A082065

/-! ## A082065.P8509770699079320596

`A040001(A152074(n+1))`
-/

namespace A082065.P8509770699079320596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A152074 (n + 1)).toNat

end

end A082065.P8509770699079320596

namespace A082065

/-- `A040001(A152074(n+1))` -/
def P8509770699079320596.Spec : Prop :=
  ∀ n, P8509770699079320596.a n = A082065 (n + 1)

end A082065

/-! ## A082065.P8373161058869553751

`A189996(A015128(n+1))`
-/

namespace A082065.P8373161058869553751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189996 (A015128 (n + 1)).toNat

end

end A082065.P8373161058869553751

namespace A082065

/-- `A189996(A015128(n+1))` -/
def P8373161058869553751.Spec : Prop :=
  ∀ n, P8373161058869553751.a n = A082065 (n + 1)

end A082065

/-!
# A082066: Greatest common prime-divisor of sigma_1(n)=A000203(n) and sigma_2(n)=A001157(n); a(n)=1 if no common prime-divisor exists.

The programs for A082066, the canonical program `A082066.P17745168815098447101` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082066 has offset 1).

The definition of A082066 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A082066.P17745168815098447101

`A006530(A179931(n+1))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A082066

/-- `A006530(A179931(n+1))` -/
def P17745168815098447101.Spec : Prop :=
  ∀ n, P17745168815098447101.a n = A082066 (n + 1)

theorem P17745168815098447101.correct : P17745168815098447101.Spec := by
  intro n
  simp only [A082066, Nat.add_sub_cancel]

end A082066

/-! ## A082066.P10765150818179028236

`A006530(gcd(∑{d}[n+1, #], ∑{d}[n+1, #*(#-1)]))`
-/

namespace A082066.P10765150818179028236
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (Int.gcd ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) (∑ d ∈ Nat.divisors (f2 n), (d : ℤ) * ((d : ℤ) - 1)))

end

end A082066.P10765150818179028236

namespace A082066

/-- `A006530(gcd(∑{d}[n+1, #], ∑{d}[n+1, #*(#-1)]))` -/
def P10765150818179028236.Spec : Prop :=
  ∀ n, P10765150818179028236.a n = A082066 (n + 1)

end A082066

/-! ## A082066.P629449610429245855

`A007947(A345941(A179931(n+1))²)`
-/

namespace A082066.P629449610429245855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A345941 (A179931 (n + 1)).toNat ^ 2).toNat

end

end A082066.P629449610429245855

namespace A082066

/-- `A007947(A345941(A179931(n+1))²)` -/
def P629449610429245855.Spec : Prop :=
  ∀ n, P629449610429245855.a n = A082066 (n + 1)

end A082066

/-! ## A082066.P17589319071274584723

`A082061(A179931(n+1)²)`
-/

namespace A082066.P17589319071274584723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082061 (A179931 (n + 1) ^ 2).toNat

end

end A082066.P17589319071274584723

namespace A082066

/-- `A082061(A179931(n+1)²)` -/
def P17589319071274584723.Spec : Prop :=
  ∀ n, P17589319071274584723.a n = A082066 (n + 1)

end A082066

/-!
# A082067: Smallest prime that divides n and phi(n)=A000010(n), or 1 if n and phi(n) are relatively prime.

The programs for A082067, the canonical program `A082067.P12432554184594013342` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082067 has offset 1).

The definition of A082067 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A082067.P12432554184594013342

`A020639(A009195(n+1))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A082067

/-- `A020639(A009195(n+1))` -/
def P12432554184594013342.Spec : Prop :=
  ∀ n, P12432554184594013342.a n = A082067 (n + 1)

theorem P12432554184594013342.correct : P12432554184594013342.Spec := by
  intro n
  simp only [A082067, Nat.add_sub_cancel]

end A082067

/-! ## A082067.P17230401811800132606

`A020639(gcd(A000010(n+1), n+1))`
-/

namespace A082067.P17230401811800132606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (Int.gcd (A000010 (n + 1)) (n + 1 : ℤ))

end

end A082067.P17230401811800132606

namespace A082067

/-- `A020639(gcd(A000010(n+1), n+1))` -/
def P17230401811800132606.Spec : Prop :=
  ∀ n, P17230401811800132606.a n = A082067 (n + 1)

end A082067

/-! ## A082067.P3855796650145195070

`A020639(gcd(n+1, (n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]))`
-/

namespace A082067.P3855796650145195070
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (Int.gcd (n + 1 : ℤ) (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ))))

end

end A082067.P3855796650145195070

namespace A082067

/-- `A020639(gcd(n+1, (n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]))` -/
def P3855796650145195070.Spec : Prop :=
  ∀ n, P3855796650145195070.a n = A082067 (n + 1)

end A082067

/-! ## A082067.P1984835123298181292

`A074828(A072994(n+1)²)`
-/

namespace A082067.P1984835123298181292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074828 (A072994 (n + 1) ^ 2).toNat

end

end A082067.P1984835123298181292

namespace A082067

/-- `A074828(A072994(n+1)²)` -/
def P1984835123298181292.Spec : Prop :=
  ∀ n, P1984835123298181292.a n = A082067 (n + 1)

end A082067

/-! ## A082067.P6964303860993877467

`gcd(A072994(n+1), A141056(n²))`
-/

namespace A082067.P6964303860993877467
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A072994 (n + 1)) (A141056 (n ^ 2))

end

end A082067.P6964303860993877467

namespace A082067

/-- `gcd(A072994(n+1), A141056(n²))` -/
def P6964303860993877467.Spec : Prop :=
  ∀ n, (P6964303860993877467.a n : ℤ) = A082067 (n + 1)

end A082067

/-!
# A082068: Smallest common prime-divisor of n and sigma(n) = A000203(n); a(n)=1 if no common prime-divisor exists.

The programs for A082068, the canonical program `A082068.P2092205859796172219` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082068 has offset 1).

The definition of A082068 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A082068.P2092205859796172219

`A020639(A009194(n+1))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A082068

/-- `A020639(A009194(n+1))` -/
def P2092205859796172219.Spec : Prop :=
  ∀ n, P2092205859796172219.a n = A082068 (n + 1)

theorem P2092205859796172219.correct : P2092205859796172219.Spec := by
  intro n
  simp only [A082068, Nat.add_sub_cancel]

end A082068

/-! ## A082068.P18361957227046719179

`A020639(gcd(A000203(n+1), n+1))`
-/

namespace A082068.P18361957227046719179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (Int.gcd (A000203 (n + 1)) (n + 1 : ℤ))

end

end A082068.P18361957227046719179

namespace A082068

/-- `A020639(gcd(A000203(n+1), n+1))` -/
def P18361957227046719179.Spec : Prop :=
  ∀ n, P18361957227046719179.a n = A082068 (n + 1)

end A082068

/-! ## A082068.P10867629454523557824

`A020639(gcd(n+1, ∑{d}[n+1, #]))`
-/

namespace A082068.P10867629454523557824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (Nat.gcd (n + 1) (∑ d ∈ Nat.divisors (f1 n), d))

end

end A082068.P10867629454523557824

namespace A082068

/-- `A020639(gcd(n+1, ∑{d}[n+1, #]))` -/
def P10867629454523557824.Spec : Prop :=
  ∀ n, P10867629454523557824.a n = A082068 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P10867629454523557824.correct : P10867629454523557824.Spec := by
  sequence_tactic Tactics.offset_window_closers [A082068] [A082068.P10867629454523557824.f1, A082068.P10867629454523557824.a, A082068.P2092205859796172219.a] []

end A082068

/-! ## A082068.P13037159035627604410

`A034684(gcd(1+∑{d}[1+n, #]+n, ∏{p}[n+1, #]))`
-/

namespace A082068.P13037159035627604410
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034684 (Nat.gcd (1 + ∑ d ∈ Nat.divisors (f1 n), d + n) (∏ p ∈ Nat.primeFactors (f2 n), p))

end

end A082068.P13037159035627604410

namespace A082068

/-- `A034684(gcd(1+∑{d}[1+n, #]+n, ∏{p}[n+1, #]))` -/
def P13037159035627604410.Spec : Prop :=
  ∀ n, P13037159035627604410.a n = A082068 (n + 1)

end A082068

/-! ## A082068.P5654021436136009537

`A014673(2*A306682(n+1))`
-/

namespace A082068.P5654021436136009537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014673 (2 * A306682 (n + 1)).toNat

end

end A082068.P5654021436136009537

namespace A082068

/-- `A014673(2*A306682(n+1))` -/
def P5654021436136009537.Spec : Prop :=
  ∀ n, P5654021436136009537.a n = A082068 (n + 1)

end A082068

/-! ## A082068.P4443659193214953908

`A082067(A009194(n+1)²)`
-/

namespace A082068.P4443659193214953908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082067 (A009194 (n + 1) ^ 2).toNat

end

end A082068.P4443659193214953908

namespace A082068

/-- `A082067(A009194(n+1)²)` -/
def P4443659193214953908.Spec : Prop :=
  ∀ n, P4443659193214953908.a n = A082068 (n + 1)

end A082068

/-! ## A082068.P13224154546244835642

`A325965(A009194(n+1)²)`
-/

namespace A082068.P13224154546244835642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325965 (A009194 (n + 1) ^ 2).toNat

end

end A082068.P13224154546244835642

namespace A082068

/-- `A325965(A009194(n+1)²)` -/
def P13224154546244835642.Spec : Prop :=
  ∀ n, P13224154546244835642.a n = A082068 (n + 1)

end A082068

/-! ## A082068.P771448109456902744

`A007913(A032742(A009194(n+1)²))`
-/

namespace A082068.P771448109456902744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A032742 (A009194 (n + 1) ^ 2).toNat).toNat

end

end A082068.P771448109456902744

namespace A082068

/-- `A007913(A032742(A009194(n+1)²))` -/
def P771448109456902744.Spec : Prop :=
  ∀ n, P771448109456902744.a n = A082068 (n + 1)

end A082068

/-!
# A082069: Smallest common prime-divisor of n and Sigma_2(n) = A001157(n); a(n) = 1 if no common prime-divisor exists.

The programs for A082069, the canonical program `A082069.P6042209589393972508` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082069 has offset 1).

The definition of A082069 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A082069.P6042209589393972508

`A020639(A179930(n+1))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A082069

/-- `A020639(A179930(n+1))` -/
def P6042209589393972508.Spec : Prop :=
  ∀ n, P6042209589393972508.a n = A082069 (n + 1)

theorem P6042209589393972508.correct : P6042209589393972508.Spec := by
  intro n
  simp only [A082069, Nat.add_sub_cancel]

end A082069

/-! ## A082069.P14576240139817189041

`A020639(gcd(1+n, ∑{d}[1+n, #²]))`
-/

namespace A082069.P14576240139817189041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (Nat.gcd (1 + n) (∑ d ∈ Nat.divisors (f1 n), d ^ 2))

end

end A082069.P14576240139817189041

namespace A082069

/-- `A020639(gcd(1+n, ∑{d}[1+n, #²]))` -/
def P14576240139817189041.Spec : Prop :=
  ∀ n, P14576240139817189041.a n = A082069 (n + 1)

end A082069

/-! ## A082069.P13172918028069758437

`A082067(A179930(n+1)²)`
-/

namespace A082069.P13172918028069758437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082067 (A179930 (n + 1) ^ 2).toNat

end

end A082069.P13172918028069758437

namespace A082069

/-- `A082067(A179930(n+1)²)` -/
def P13172918028069758437.Spec : Prop :=
  ∀ n, P13172918028069758437.a n = A082069 (n + 1)

end A082069

/-! ## A082069.P11984303892963901573

`A179930(n+1)%A158086(n+2)`
-/

namespace A082069.P11984303892963901573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A179930 (n + 1)) (A158086 (n + 2))

end

end A082069.P11984303892963901573

namespace A082069

/-- `A179930(n+1)%A158086(n+2)` -/
def P11984303892963901573.Spec : Prop :=
  ∀ n, P11984303892963901573.a n = A082069 (n + 1)

end A082069

/-! ## A082069.P7012927031517558039

`gcd(A179930(n+1), A220514(n))`
-/

namespace A082069.P7012927031517558039
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A179930 (n + 1)) (A220514 n)

end

end A082069.P7012927031517558039

namespace A082069

/-- `gcd(A179930(n+1), A220514(n))` -/
def P7012927031517558039.Spec : Prop :=
  ∀ n, (P7012927031517558039.a n : ℤ) = A082069 (n + 1)

end A082069

/-!
# A082070: Smallest prime that divides phi(n) and sigma(n) = A000203(n), or 1 if phi(n) and sigma(n) are relatively prime.

The programs for A082070, the canonical program `A082070.P9447209678855774745` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082070 has offset 1).

The definition of A082070 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A082070.P9447209678855774745

`A020639(A009223(n+1))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A082070

/-- `A020639(A009223(n+1))` -/
def P9447209678855774745.Spec : Prop :=
  ∀ n, P9447209678855774745.a n = A082070 (n + 1)

theorem P9447209678855774745.correct : P9447209678855774745.Spec := by
  intro n
  simp only [A082070, Nat.add_sub_cancel]

end A082070

/-! ## A082070.P1146436152036746496

`A020639(gcd(A000010(n+1), A000203(n+1)))`
-/

namespace A082070.P1146436152036746496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (Int.gcd (A000010 (n + 1)) (A000203 (n + 1)))

end

end A082070.P1146436152036746496

namespace A082070

/-- `A020639(gcd(A000010(n+1), A000203(n+1)))` -/
def P1146436152036746496.Spec : Prop :=
  ∀ n, P1146436152036746496.a n = A082070 (n + 1)

end A082070

/-! ## A082070.P178193757693153144

`A082067(A082055(n+1)²)`
-/

namespace A082070.P178193757693153144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082067 (A082055 (n + 1) ^ 2).toNat

end

end A082070.P178193757693153144

namespace A082070

/-- `A082067(A082055(n+1)²)` -/
def P178193757693153144.Spec : Prop :=
  ∀ n, P178193757693153144.a n = A082070 (n + 1)

end A082070

/-! ## A082070.P3023724272925770051

`A082067(A009223(n+1)²)`
-/

namespace A082070.P3023724272925770051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082067 (A009223 (n + 1) ^ 2).toNat

end

end A082070.P3023724272925770051

namespace A082070

/-- `A082067(A009223(n+1)²)` -/
def P3023724272925770051.Spec : Prop :=
  ∀ n, P3023724272925770051.a n = A082070 (n + 1)

end A082070

/-! ## A082070.P8046217493003184526

`and(A082055(n+1), A305880(n+1))`
-/

namespace A082070.P8046217493003184526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A082055 (n + 1)) (A305880 (n + 1))

end

end A082070.P8046217493003184526

namespace A082070

/-- `and(A082055(n+1), A305880(n+1))` -/
def P8046217493003184526.Spec : Prop :=
  ∀ n, P8046217493003184526.a n = A082070 (n + 1)

end A082070

/-! ## A082070.P17489633083742756109

`and(A082055(n+1), A239679(n))`
-/

namespace A082070.P17489633083742756109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A082055 (n + 1)) (A239679 n)

end

end A082070.P17489633083742756109

namespace A082070

/-- `and(A082055(n+1), A239679(n))` -/
def P17489633083742756109.Spec : Prop :=
  ∀ n, P17489633083742756109.a n = A082070 (n + 1)

end A082070

/-! ## A082070.P14880129521778596766

`and(A082055(n+1), A265717(n))`
-/

namespace A082070.P14880129521778596766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A082055 (n + 1)) (A265717 n)

end

end A082070.P14880129521778596766

namespace A082070

/-- `and(A082055(n+1), A265717(n))` -/
def P14880129521778596766.Spec : Prop :=
  ∀ n, P14880129521778596766.a n = A082070 (n + 1)

end A082070

/-! ## A082070.P15301569173687130774

`and(A082055(n+1), A113854(n+1))`
-/

namespace A082070.P15301569173687130774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A082055 (n + 1)) (A113854 (n + 1))

end

end A082070.P15301569173687130774

namespace A082070

/-- `and(A082055(n+1), A113854(n+1))` -/
def P15301569173687130774.Spec : Prop :=
  ∀ n, P15301569173687130774.a n = A082070 (n + 1)

end A082070

/-! ## A082070.P16578674377066175545

`and(A082055(n+1), A188161(n))`
-/

namespace A082070.P16578674377066175545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A082055 (n + 1)) (A188161 n)

end

end A082070.P16578674377066175545

namespace A082070

/-- `and(A082055(n+1), A188161(n))` -/
def P16578674377066175545.Spec : Prop :=
  ∀ n, P16578674377066175545.a n = A082070 (n + 1)

end A082070

/-! ## A082070.P3731666153116177932

`and(A082055(n+1), A267802(n))`
-/

namespace A082070.P3731666153116177932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A082055 (n + 1)) (A267802 n)

end

end A082070.P3731666153116177932

namespace A082070

/-- `and(A082055(n+1), A267802(n))` -/
def P3731666153116177932.Spec : Prop :=
  ∀ n, P3731666153116177932.a n = A082070 (n + 1)

end A082070

/-! ## A082070.P1791402523867434530

`and(A082055(n+1), A282137(n))`
-/

namespace A082070.P1791402523867434530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A082055 (n + 1)) (A282137 n)

end

end A082070.P1791402523867434530

namespace A082070

/-- `and(A082055(n+1), A282137(n))` -/
def P1791402523867434530.Spec : Prop :=
  ∀ n, P1791402523867434530.a n = A082070 (n + 1)

end A082070

/-! ## A082070.P11279884763891602042

`and(A082055(n+1), A321421(n))`
-/

namespace A082070.P11279884763891602042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A082055 (n + 1)) (A321421 n)

end

end A082070.P11279884763891602042

namespace A082070

/-- `and(A082055(n+1), A321421(n))` -/
def P11279884763891602042.Spec : Prop :=
  ∀ n, P11279884763891602042.a n = A082070 (n + 1)

end A082070

/-! ## A082070.P1387766416528508799

`and(A082055(n+1), A112627(n+1))`
-/

namespace A082070.P1387766416528508799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A082055 (n + 1)) (A112627 (n + 1))

end

end A082070.P1387766416528508799

namespace A082070

/-- `and(A082055(n+1), A112627(n+1))` -/
def P1387766416528508799.Spec : Prop :=
  ∀ n, P1387766416528508799.a n = A082070 (n + 1)

end A082070

/-! ## A082070.P1545198723222354248

`and(A082055(n+1), A191341(n+1))`
-/

namespace A082070.P1545198723222354248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A082055 (n + 1)) (A191341 (n + 1))

end

end A082070.P1545198723222354248

namespace A082070

/-- `and(A082055(n+1), A191341(n+1))` -/
def P1545198723222354248.Spec : Prop :=
  ∀ n, P1545198723222354248.a n = A082070 (n + 1)

end A082070

/-! ## A082070.P16750141791343632397

`and(A082055(n+1), A092841(n))`
-/

namespace A082070.P16750141791343632397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A082055 (n + 1)) (A092841 n)

end

end A082070.P16750141791343632397

namespace A082070

/-- `and(A082055(n+1), A092841(n))` -/
def P16750141791343632397.Spec : Prop :=
  ∀ n, P16750141791343632397.a n = A082070 (n + 1)

end A082070

/-! ## A082070.P8797580324011702574

`and(A082055(n+1), A127509(n+1))`
-/

namespace A082070.P8797580324011702574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A082055 (n + 1)) (A127509 (n + 1))

end

end A082070.P8797580324011702574

namespace A082070

/-- `and(A082055(n+1), A127509(n+1))` -/
def P8797580324011702574.Spec : Prop :=
  ∀ n, P8797580324011702574.a n = A082070 (n + 1)

end A082070

/-! ## A082070.P11536319391024513738

`and(A082055(n+1), A126718(n+1))`
-/

namespace A082070.P11536319391024513738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A082055 (n + 1)) (A126718 (n + 1))

end

end A082070.P11536319391024513738

namespace A082070

/-- `and(A082055(n+1), A126718(n+1))` -/
def P11536319391024513738.Spec : Prop :=
  ∀ n, P11536319391024513738.a n = A082070 (n + 1)

end A082070

/-! ## A082070.P11231611754706596613

`and(A082055(n+1), A152594(n))`
-/

namespace A082070.P11231611754706596613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A082055 (n + 1)) (A152594 n)

end

end A082070.P11231611754706596613

namespace A082070

/-- `and(A082055(n+1), A152594(n))` -/
def P11231611754706596613.Spec : Prop :=
  ∀ n, P11231611754706596613.a n = A082070 (n + 1)

end A082070

/-! ## A082070.P15949254726485464461

`and(A082055(n+1), A103821(n))`
-/

namespace A082070.P15949254726485464461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A082055 (n + 1)) (A103821 n)

end

end A082070.P15949254726485464461

namespace A082070

/-- `and(A082055(n+1), A103821(n))` -/
def P15949254726485464461.Spec : Prop :=
  ∀ n, P15949254726485464461.a n = A082070 (n + 1)

end A082070

/-! ## A082070.P11680361249108036543

`A082068(A079579(n+1))`
-/

namespace A082070.P11680361249108036543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082068 (A079579 (n + 1)).toNat

end

end A082070.P11680361249108036543

namespace A082070

/-- `A082068(A079579(n+1))` -/
def P11680361249108036543.Spec : Prop :=
  ∀ n, P11680361249108036543.a n = A082070 (n + 1)

end A082070

/-!
# A082071: Smallest common prime-divisor of phi(n) = A000010(n) and sigma_2(n) = A001157(n); a(n)=1 if no common prime-divisor exists.

The programs for A082071, the canonical program `A082071.P4996778915300491735` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082071 has offset 1).

The definition of A082071 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A082071.P4996778915300491735

`A020639(gcd(A000010(n+1), A001157(n+1)))`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A082071

/-- `A020639(gcd(A000010(n+1), A001157(n+1)))` -/
def P4996778915300491735.Spec : Prop :=
  ∀ n, P4996778915300491735.a n = A082071 (n + 1)

theorem P4996778915300491735.correct : P4996778915300491735.Spec := by
  intro n
  simp only [A082071, Nat.add_sub_cancel]

end A082071

/-! ## A082071.P8857479584980422993

`A082067(A082065(n+1)²²*A082070(n+1))`
-/

namespace A082071.P8857479584980422993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082067 ((A082065 (n + 1) ^ 2) ^ 2 * A082070 (n + 1)).toNat

end

end A082071.P8857479584980422993

namespace A082071

/-- `A082067(A082065(n+1)²²*A082070(n+1))` -/
def P8857479584980422993.Spec : Prop :=
  ∀ n, P8857479584980422993.a n = A082071 (n + 1)

end A082071

/-! ## A082071.P1286131766349267968

`gcd(A001227(n+1), A099969(A004526(n)))`
-/

namespace A082071.P1286131766349267968
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001227 (n + 1)) (A099969 (A004526 n).toNat)

end

end A082071.P1286131766349267968

namespace A082071

/-- `gcd(A001227(n+1), A099969(A004526(n)))` -/
def P1286131766349267968.Spec : Prop :=
  ∀ n, (P1286131766349267968.a n : ℤ) = A082071 (n + 1)

end A082071

/-! ## A082071.P3299899578946635263

`A082069(A127699(n+1))`
-/

namespace A082071.P3299899578946635263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082069 (A127699 (n + 1)).toNat

end

end A082071.P3299899578946635263

namespace A082071

/-- `A082069(A127699(n+1))` -/
def P3299899578946635263.Spec : Prop :=
  ∀ n, P3299899578946635263.a n = A082071 (n + 1)

end A082071

/-! ## A082071.P13157685870031288300

`gcd(A248405(n+1), A355748(n))`
-/

namespace A082071.P13157685870031288300
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A248405 (n + 1)) (A355748 n)

end

end A082071.P13157685870031288300

namespace A082071

/-- `gcd(A248405(n+1), A355748(n))` -/
def P13157685870031288300.Spec : Prop :=
  ∀ n, (P13157685870031288300.a n : ℤ) = A082071 (n + 1)

end A082071

/-!
# A082072: Smallest prime that divides sigma(n) = A000203(n) and sigma_2(n) = A001157(n), or 1 if sigma(n) and sigma_2(n) are relatively prime.

The programs for A082072, the canonical program `A082072.P15161086241456968703` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082072 has offset 1).

The definition of A082072 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A082072.P15161086241456968703

`A020639(A179931(n+1))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A082072

/-- `A020639(A179931(n+1))` -/
def P15161086241456968703.Spec : Prop :=
  ∀ n, P15161086241456968703.a n = A082072 (n + 1)

theorem P15161086241456968703.correct : P15161086241456968703.Spec := by
  intro n
  simp only [A082072, Nat.add_sub_cancel]

end A082072

/-! ## A082072.P79091634458782617

`A014673(2*A179931(n+1))`
-/

namespace A082072.P79091634458782617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014673 (2 * A179931 (n + 1)).toNat

end

end A082072.P79091634458782617

namespace A082072

/-- `A014673(2*A179931(n+1))` -/
def P79091634458782617.Spec : Prop :=
  ∀ n, P79091634458782617.a n = A082072 (n + 1)

end A082072

/-! ## A082072.P2099089469655126428

`A082067(A179931(n+1)²)`
-/

namespace A082072.P2099089469655126428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082067 (A179931 (n + 1) ^ 2).toNat

end

end A082072.P2099089469655126428

namespace A082072

/-- `A082067(A179931(n+1)²)` -/
def P2099089469655126428.Spec : Prop :=
  ∀ n, P2099089469655126428.a n = A082072 (n + 1)

end A082072

/-! ## A082072.P14642287455455796556

`A014673(A179931(n+1)²)`
-/

namespace A082072.P14642287455455796556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014673 (A179931 (n + 1) ^ 2).toNat

end

end A082072.P14642287455455796556

namespace A082072

/-- `A014673(A179931(n+1)²)` -/
def P14642287455455796556.Spec : Prop :=
  ∀ n, P14642287455455796556.a n = A082072 (n + 1)

end A082072

/-! ## A082072.P12969098531516478657

`A014673(A162419(n+1))`
-/

namespace A082072.P12969098531516478657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014673 (A162419 (n + 1)).toNat

end

end A082072.P12969098531516478657

namespace A082072

/-- `A014673(A162419(n+1))` -/
def P12969098531516478657.Spec : Prop :=
  ∀ n, P12969098531516478657.a n = A082072 (n + 1)

end A082072

/-!
# A082073: First difference set of primes with 4k+1 form: A002144.

The programs for A082073, the canonical program `A082073.P5879360609513135698` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082073 has offset 1).

The definition of A082073 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A082073.P5879360609513135698

`A002144(n+2)-A002144(n+1)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A082073

/-- `A002144(n+2)-A002144(n+1)` -/
def P5879360609513135698.Spec : Prop :=
  ∀ n, P5879360609513135698.a n = A082073 (n + 1)

theorem P5879360609513135698.correct : P5879360609513135698.Spec := by
  intro n
  simp only [A082073, Nat.add_sub_cancel]

end A082073

/-! ## A082073.P7285669828213069638

`Δ[p?[4*n+1]]`
-/

namespace A082073.P7285669828213069638
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A082073.P7285669828213069638

namespace A082073

/-- `Δ[p?[4*n+1]]` -/
def P7285669828213069638.Spec : Prop :=
  ∀ n, P7285669828213069638.a n = A082073 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7285669828213069638.correct : P7285669828213069638.Spec := by
  intro n
  simp only [A082073, Nat.add_sub_cancel, A082073.P7285669828213069638.f2, A082073.P7285669828213069638.f1, A082073.P7285669828213069638.a, A082073.P5879360609513135698.a, A002144, A002144.P15538936588089724505.f1, A002144.P15538936588089724505.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082073

/-! ## A082073.P3392792314101302699

`Δ[abs(p?[4*n-7]-1)]`
-/

namespace A082073.P3392792314101302699
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n : ℤ) - 7

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) - 1|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082073.P3392792314101302699

namespace A082073

/-- `Δ[abs(p?[4*n-7]-1)]` -/
def P3392792314101302699.Spec : Prop :=
  ∀ n, P3392792314101302699.a n = A082073 (n + 1)

end A082073

/-! ## A082073.P2242508133301647450

`abs(Δ[p?[a(n-1)+4]])` with `a(0)=1`
-/

namespace A082073.P2242508133301647450
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) + 4

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f1 (n + 1) : ℤ) - (f1 n : ℤ)|

end

end A082073.P2242508133301647450

namespace A082073

/-- `abs(Δ[p?[a(n-1)+4]])` -/
def P2242508133301647450.Spec : Prop :=
  ∀ n, P2242508133301647450.a n = A082073 (n + 1)

end A082073

/-! ## A082073.P211655137675144371

`Δ[3*p?[or(1, 4*n)]]/3`
-/

namespace A082073.P211655137675144371
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (4 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ) / 3

end

end A082073.P211655137675144371

namespace A082073

/-- `Δ[3*p?[or(1, 4*n)]]/3` -/
def P211655137675144371.Spec : Prop :=
  ∀ n, P211655137675144371.a n = (A082073 (n + 1) : ℚ)

end A082073

/-! ## A082073.P13423722651094982914

`4*A082074(n+1)`
-/

namespace A082073.P13423722651094982914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A082074 (n + 1)

end

end A082073.P13423722651094982914

namespace A082073

/-- `4*A082074(n+1)` -/
def P13423722651094982914.Spec : Prop :=
  ∀ n, P13423722651094982914.a n = A082073 (n + 1)

end A082073

/-! ## A082073.P3243844968929261949

`A008574(A082074(n+1))`
-/

namespace A082073.P3243844968929261949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 (A082074 (n + 1)).toNat

end

end A082073.P3243844968929261949

namespace A082073

/-- `A008574(A082074(n+1))` -/
def P3243844968929261949.Spec : Prop :=
  ∀ n, P3243844968929261949.a n = A082073 (n + 1)

end A082073

/-! ## A082073.P10480340867475615140

`Δ[A002144(n+1)]`
-/

namespace A082073.P10480340867475615140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002144 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082073.P10480340867475615140

namespace A082073

/-- `Δ[A002144(n+1)]` -/
def P10480340867475615140.Spec : Prop :=
  ∀ n, P10480340867475615140.a n = A082073 (n + 1)

/-- Found by the tactic `unfold`. -/
theorem P10480340867475615140.correct : P10480340867475615140.Spec := by
  intro n
  simp only [A082073, Nat.add_sub_cancel, A082073.P10480340867475615140.f1, A082073.P10480340867475615140.a, A082073.P5879360609513135698.a, SequenceMachineLib.memo_apply]

end A082073

/-! ## A082073.P7010249357694902705

`Δ[A152680(n+1)]`
-/

namespace A082073.P7010249357694902705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152680 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082073.P7010249357694902705

namespace A082073

/-- `Δ[A152680(n+1)]` -/
def P7010249357694902705.Spec : Prop :=
  ∀ n, P7010249357694902705.a n = A082073 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7010249357694902705.correct : P7010249357694902705.Spec := by
  intro n
  simp only [A082073, Nat.add_sub_cancel, A082073.P7010249357694902705.f1, A082073.P7010249357694902705.a, A082073.P5879360609513135698.a, A002144, A002144.P15538936588089724505.f1, A002144.P15538936588089724505.a, A152680, A152680.P7400182187401258968.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082073

/-! ## A082073.P292130574852643268

`Δ[A055131(n)/3]`
-/

namespace A082073.P292130574852643268
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055131 n : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082073.P292130574852643268

namespace A082073

/-- `Δ[A055131(n)/3]` -/
def P292130574852643268.Spec : Prop :=
  ∀ n, P292130574852643268.a n = (A082073 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P292130574852643268.correct : P292130574852643268.Spec := by
  intro n
  simp only [A082073, Nat.add_sub_cancel, A082073.P292130574852643268.f1, A082073.P292130574852643268.a, A082073.P5879360609513135698.a, A002144, A002144.P15538936588089724505.f1, A002144.P15538936588089724505.a, A055131, A055131.P8908878053079909028.f1, A055131.P8908878053079909028.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082073

/-! ## A082073.P5050246018308410854

`Δ[sqrt(A080109(n+1))]`
-/

namespace A082073.P5050246018308410854
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A080109 (n + 1) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082073.P5050246018308410854

namespace A082073

/-- `Δ[sqrt(A080109(n+1))]` -/
def P5050246018308410854.Spec : Prop :=
  ∀ n, P5050246018308410854.a n = (A082073 (n + 1) : ℝ)

end A082073

/-! ## A082073.P9822554006539728787

`Δ[2*A089255(n+1)]`
-/

namespace A082073.P9822554006539728787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A089255 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082073.P9822554006539728787

namespace A082073

/-- `Δ[2*A089255(n+1)]` -/
def P9822554006539728787.Spec : Prop :=
  ∀ n, P9822554006539728787.a n = A082073 (n + 1)

end A082073

/-! ## A082073.P11686607381055197591

`Δ[2*A119681(n+1)]`
-/

namespace A082073.P11686607381055197591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A119681 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082073.P11686607381055197591

namespace A082073

/-- `Δ[2*A119681(n+1)]` -/
def P11686607381055197591.Spec : Prop :=
  ∀ n, P11686607381055197591.a n = A082073 (n + 1)

end A082073

/-! ## A082073.P6786728507060294781

`Δ[4*A005098(n+1)]`
-/

namespace A082073.P6786728507060294781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A005098 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082073.P6786728507060294781

namespace A082073

/-- `Δ[4*A005098(n+1)]` -/
def P6786728507060294781.Spec : Prop :=
  ∀ n, P6786728507060294781.a n = A082073 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6786728507060294781.correct : P6786728507060294781.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082073] [A082073.P6786728507060294781.f1, A082073.P6786728507060294781.a, A082073.P5879360609513135698.a] [A002144, A002144.P15538936588089724505.f1, A002144.P15538936588089724505.a, A005098, A005098.P11082951874071842411.f1, A005098.P11082951874071842411.a]

end A082073

/-! ## A082073.P14130452921630535505

`Δ[4*A111215(n+1)]`
-/

namespace A082073.P14130452921630535505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A111215 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082073.P14130452921630535505

namespace A082073

/-- `Δ[4*A111215(n+1)]` -/
def P14130452921630535505.Spec : Prop :=
  ∀ n, P14130452921630535505.a n = A082073 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14130452921630535505.correct : P14130452921630535505.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082073] [A082073.P14130452921630535505.f1, A082073.P14130452921630535505.a, A082073.P5879360609513135698.a] [A002144, A002144.P15538936588089724505.f1, A002144.P15538936588089724505.a, A111215, A111215.P14583532471026945765.a, A005098, A005098.P11082951874071842411.f1, A005098.P11082951874071842411.a]

end A082073

/-! ## A082073.P17406302031054673351

`A059558(Δ[A005098(n+1)])`
-/

namespace A082073.P17406302031054673351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005098 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059558 (f1 (n + 1) - f1 n).toNat

end

end A082073.P17406302031054673351

namespace A082073

/-- `A059558(Δ[A005098(n+1)])` -/
def P17406302031054673351.Spec : Prop :=
  ∀ n, P17406302031054673351.a n = A082073 (n + 1)

end A082073

/-! ## A082073.P569782302331861635

`A152680(n+2)-A152680(n+1)`
-/

namespace A082073.P569782302331861635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152680 (n + 2) - A152680 (n + 1)

end

end A082073.P569782302331861635

namespace A082073

/-- `A152680(n+2)-A152680(n+1)` -/
def P569782302331861635.Spec : Prop :=
  ∀ n, P569782302331861635.a n = A082073 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P569782302331861635.correct : P569782302331861635.Spec := by
  intro n
  simp only [A082073, Nat.add_sub_cancel, A082073.P569782302331861635.a, A082073.P5879360609513135698.a, A002144, A002144.P15538936588089724505.f1, A002144.P15538936588089724505.a, A152680, A152680.P7400182187401258968.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082073

/-! ## A082073.P1578944549527428267

`p?[A008846(n+2)]-A002313(n+2)`
-/

namespace A082073.P1578944549527428267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008846 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - A002313 (n + 2)

end

end A082073.P1578944549527428267

namespace A082073

/-- `p?[A008846(n+2)]-A002313(n+2)` -/
def P1578944549527428267.Spec : Prop :=
  ∀ n, P1578944549527428267.a n = A082073 (n + 1)

end A082073

/-! ## A082073.P17074776238826800996

`(A048630(n+2)-A048628(n+1))/A002145(n+2)`
-/

namespace A082073.P17074776238826800996
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048630 (n + 2) - A048628 (n + 1) : ℚ) / (A002145 (n + 2) : ℚ)

end

end A082073.P17074776238826800996

namespace A082073

/-- `(A048630(n+2)-A048628(n+1))/A002145(n+2)` -/
def P17074776238826800996.Spec : Prop :=
  ∀ n, P17074776238826800996.a n = (A082073 (n + 1) : ℚ)

end A082073

/-! ## A082073.P5992524670310523291

`Δ[A002313(n+2)]`
-/

namespace A082073.P5992524670310523291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082073.P5992524670310523291

namespace A082073

/-- `Δ[A002313(n+2)]` -/
def P5992524670310523291.Spec : Prop :=
  ∀ n, P5992524670310523291.a n = A082073 (n + 1)

end A082073

/-!
# A082074: One quarter of first differences of primes of the form 4*k+1 (A002144).

The programs for A082074, the canonical program `A082074.P10708715479283625883` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082074 has offset 1).

The definition of A082074 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A082074.P1610218011491718914

`(A002144(n+2)-A002144(n+1))/4`
-/

namespace A082074.P1610218011491718914
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002144 (n + 2) - A002144 (n + 1) : ℚ) / 4

end

end A082074.P1610218011491718914

namespace A082074

/-- `(A002144(n+2)-A002144(n+1))/4` -/
def P1610218011491718914.Spec : Prop :=
  ∀ n, P1610218011491718914.a n = (A082074 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1610218011491718914.correct : P1610218011491718914.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082074] [A082074.P1610218011491718914.a, A082074.P10708715479283625883.a] [A002144, A002144.P15538936588089724505.f1, A002144.P15538936588089724505.a, A005098, A005098.P11082951874071842411.f1, A005098.P11082951874071842411.a]

end A082074

/-! ## A082074.P8796901974820525727

`Δ[p?[4*n+1]]/4`
-/

namespace A082074.P8796901974820525727
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ) / 4

end

end A082074.P8796901974820525727

namespace A082074

/-- `Δ[p?[4*n+1]]/4` -/
def P8796901974820525727.Spec : Prop :=
  ∀ n, P8796901974820525727.a n = (A082074 (n + 1) : ℚ)

end A082074

/-! ## A082074.P4123391024338054994

`A082073(n+1)/4`
-/

namespace A082074.P4123391024338054994
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A082073 (n + 1) : ℚ) / 4

end

end A082074.P4123391024338054994

namespace A082074

/-- `A082073(n+1)/4` -/
def P4123391024338054994.Spec : Prop :=
  ∀ n, P4123391024338054994.a n = (A082074 (n + 1) : ℚ)

end A082074

/-! ## A082074.P17397736678896590143

`A002265(A082073(n+1))`
-/

namespace A082074.P17397736678896590143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A082073 (n + 1)).toNat

end

end A082074.P17397736678896590143

namespace A082074

/-- `A002265(A082073(n+1))` -/
def P17397736678896590143.Spec : Prop :=
  ∀ n, P17397736678896590143.a n = A082074 (n + 1)

end A082074

/-! ## A082074.P16770388177689490097

`A296030(C(A082073(n+1), 2))`
-/

namespace A082074.P16770388177689490097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296030 (Nat.choose (A082073 (n + 1)).toNat 2)

end

end A082074.P16770388177689490097

namespace A082074

/-- `A296030(C(A082073(n+1), 2))` -/
def P16770388177689490097.Spec : Prop :=
  ∀ n, P16770388177689490097.a n = A082074 (n + 1)

end A082074

/-! ## A082074.P15664820438288869508

`A111199(n+1)+2-A005098(n+1)`
-/

namespace A082074.P15664820438288869508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111199 (n + 1) + (2 - A005098 (n + 1))

end

end A082074.P15664820438288869508

namespace A082074

/-- `A111199(n+1)+2-A005098(n+1)` -/
def P15664820438288869508.Spec : Prop :=
  ∀ n, P15664820438288869508.a n = A082074 (n + 1)

end A082074

/-! ## A082074.P2161630990652826671

`Δ[A005098(1+n)]`
-/

namespace A082074.P2161630990652826671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005098 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082074.P2161630990652826671

namespace A082074

/-- `Δ[A005098(1+n)]` -/
def P2161630990652826671.Spec : Prop :=
  ∀ n, P2161630990652826671.a n = A082074 (n + 1)

end A082074

/-! ## A082074.P2001241881873230416

`Δ[A111215(1+n)]`
-/

namespace A082074.P2001241881873230416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111215 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082074.P2001241881873230416

namespace A082074

/-- `Δ[A111215(1+n)]` -/
def P2001241881873230416.Spec : Prop :=
  ∀ n, P2001241881873230416.a n = A082074 (n + 1)

end A082074

/-! ## A082074.P4891907363535592880

`Δ[A055131(n)/12]`
-/

namespace A082074.P4891907363535592880
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055131 n : ℚ) / 12

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082074.P4891907363535592880

namespace A082074

/-- `Δ[A055131(n)/12]` -/
def P4891907363535592880.Spec : Prop :=
  ∀ n, P4891907363535592880.a n = (A082074 (n + 1) : ℚ)

end A082074

/-! ## A082074.P961270433009986215

`Δ[A089255(n+1)/2]`
-/

namespace A082074.P961270433009986215
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A089255 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082074.P961270433009986215

namespace A082074

/-- `Δ[A089255(n+1)/2]` -/
def P961270433009986215.Spec : Prop :=
  ∀ n, P961270433009986215.a n = (A082074 (n + 1) : ℚ)

end A082074

/-! ## A082074.P1455628308275240289

`Δ[A119681(n+1)/2]`
-/

namespace A082074.P1455628308275240289
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A119681 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082074.P1455628308275240289

namespace A082074

/-- `Δ[A119681(n+1)/2]` -/
def P1455628308275240289.Spec : Prop :=
  ∀ n, P1455628308275240289.a n = (A082074 (n + 1) : ℚ)

end A082074

/-! ## A082074.P15056016698052795033

`Δ[A002144(n+1)/4]`
-/

namespace A082074.P15056016698052795033
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002144 (n + 1) : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082074.P15056016698052795033

namespace A082074

/-- `Δ[A002144(n+1)/4]` -/
def P15056016698052795033.Spec : Prop :=
  ∀ n, P15056016698052795033.a n = (A082074 (n + 1) : ℚ)

end A082074

/-! ## A082074.P705933000909353198

`Δ[A152680(n+1)/4]`
-/

namespace A082074.P705933000909353198
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A152680 (n + 1) : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082074.P705933000909353198

namespace A082074

/-- `Δ[A152680(n+1)/4]` -/
def P705933000909353198.Spec : Prop :=
  ∀ n, P705933000909353198.a n = (A082074 (n + 1) : ℚ)

end A082074

/-! ## A082074.P10708715479283625883

`A005098(n+2)-A005098(n+1)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A082074

/-- `A005098(n+2)-A005098(n+1)` -/
def P10708715479283625883.Spec : Prop :=
  ∀ n, P10708715479283625883.a n = A082074 (n + 1)

theorem P10708715479283625883.correct : P10708715479283625883.Spec := by
  intro n
  simp only [A082074, Nat.add_sub_cancel]

end A082074

/-! ## A082074.P16922108028134822875

`A111215(n+2)-A111215(n+1)`
-/

namespace A082074.P16922108028134822875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111215 (n + 2) - A111215 (n + 1)

end

end A082074.P16922108028134822875

namespace A082074

/-- `A111215(n+2)-A111215(n+1)` -/
def P16922108028134822875.Spec : Prop :=
  ∀ n, P16922108028134822875.a n = A082074 (n + 1)

end A082074

/-! ## A082074.P10729845622060965488

`Δ[A002313(n+2)/4]`
-/

namespace A082074.P10729845622060965488
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002313 (n + 2) : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082074.P10729845622060965488

namespace A082074

/-- `Δ[A002313(n+2)/4]` -/
def P10729845622060965488.Spec : Prop :=
  ∀ n, P10729845622060965488.a n = (A082074 (n + 1) : ℚ)

end A082074

/-! ## A082074.P13611707295868565084

`Δ[A280084(n+2)/4]`
-/

namespace A082074.P13611707295868565084
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A280084 (n + 2) : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082074.P13611707295868565084

namespace A082074

/-- `Δ[A280084(n+2)/4]` -/
def P13611707295868565084.Spec : Prop :=
  ∀ n, P13611707295868565084.a n = (A082074 (n + 1) : ℚ)

end A082074

/-! ## A082074.P11529104905107905730

`Δ[A075518(A080147(n+1))]`
-/

namespace A082074.P11529104905107905730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075518 (A080147 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082074.P11529104905107905730

namespace A082074

/-- `Δ[A075518(A080147(n+1))]` -/
def P11529104905107905730.Spec : Prop :=
  ∀ n, P11529104905107905730.a n = A082074 (n + 1)

end A082074

/-! ## A082074.P14439960260410384759

`Δ[fp[A296021(n)]]`
-/

namespace A082074.P14439960260410384759
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296021 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A082074.P14439960260410384759

namespace A082074

/-- `Δ[fp[A296021(n)]]` -/
def P14439960260410384759.Spec : Prop :=
  ∀ n, P14439960260410384759.a n = A082074 (n + 1)

end A082074

/-! ## A082074.P13178375892467141265

`runs[A296021(n+1)]`
-/

namespace A082074.P13178375892467141265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296021 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A082074.P13178375892467141265

namespace A082074

/-- `runs[A296021(n+1)]` -/
def P13178375892467141265.Spec : Prop :=
  ∀ n, (P13178375892467141265.a n : ℤ) = A082074 (n + 1)

end A082074

/-!
# A082075: First differences of primes of the form 4*k+3 (A002145).

The programs for A082075, the canonical program `A082075.P3357822425675514285` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082075 has offset 1).

The definition of A082075 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A082075.P3357822425675514285

`A002145(n+2)-A002145(n+1)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A082075

/-- `A002145(n+2)-A002145(n+1)` -/
def P3357822425675514285.Spec : Prop :=
  ∀ n, P3357822425675514285.a n = A082075 (n + 1)

theorem P3357822425675514285.correct : P3357822425675514285.Spec := by
  intro n
  simp only [A082075, Nat.add_sub_cancel]

end A082075

/-! ## A082075.P8381484821374171074

`Δ[p?[4*n-1]]`
-/

namespace A082075.P8381484821374171074
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082075.P8381484821374171074

namespace A082075

/-- `Δ[p?[4*n-1]]` -/
def P8381484821374171074.Spec : Prop :=
  ∀ n, P8381484821374171074.a n = A082075 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8381484821374171074.correct : P8381484821374171074.Spec := by
  intro n
  simp only [A082075, Nat.add_sub_cancel, A082075.P8381484821374171074.f2, A082075.P8381484821374171074.f1, A082075.P8381484821374171074.a, A082075.P3357822425675514285.a, A002145, A002145.P4185971227795926526.f1, A002145.P4185971227795926526.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A082075

/-! ## A082075.P10503555614906036608

`4*A082076(n+1)`
-/

namespace A082075.P10503555614906036608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A082076 (n + 1)

end

end A082075.P10503555614906036608

namespace A082075

/-- `4*A082076(n+1)` -/
def P10503555614906036608.Spec : Prop :=
  ∀ n, P10503555614906036608.a n = A082075 (n + 1)

end A082075

/-! ## A082075.P6823226522959692131

`A008574(A082076(n+1))`
-/

namespace A082075.P6823226522959692131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 (A082076 (n + 1)).toNat

end

end A082075.P6823226522959692131

namespace A082075

/-- `A008574(A082076(n+1))` -/
def P6823226522959692131.Spec : Prop :=
  ∀ n, P6823226522959692131.a n = A082075 (n + 1)

end A082075

/-! ## A082075.P14032230095625004954

`(A048628(n+1)-A048630(n+1))/A002144(n+1)`
-/

namespace A082075.P14032230095625004954
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048628 (n + 1) - A048630 (n + 1) : ℚ) / (A002144 (n + 1) : ℚ)

end

end A082075.P14032230095625004954

namespace A082075

/-- `(A048628(n+1)-A048630(n+1))/A002144(n+1)` -/
def P14032230095625004954.Spec : Prop :=
  ∀ n, P14032230095625004954.a n = (A082075 (n + 1) : ℚ)

end A082075

/-! ## A082075.P434153302860402259

`Δ[A002145(1+n)]`
-/

namespace A082075.P434153302860402259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002145 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082075.P434153302860402259

namespace A082075

/-- `Δ[A002145(1+n)]` -/
def P434153302860402259.Spec : Prop :=
  ∀ n, P434153302860402259.a n = A082075 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P434153302860402259.correct : P434153302860402259.Spec := by
  intro n
  simp only [A082075, Nat.add_sub_cancel, A082075.P434153302860402259.f1, A082075.P434153302860402259.a, A082075.P3357822425675514285.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A082075

/-! ## A082075.P13599032481273274502

`Δ[A089217(1+n)]`
-/

namespace A082075.P13599032481273274502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089217 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082075.P13599032481273274502

namespace A082075

/-- `Δ[A089217(1+n)]` -/
def P13599032481273274502.Spec : Prop :=
  ∀ n, P13599032481273274502.a n = A082075 (n + 1)

end A082075

/-! ## A082075.P7782724761606655182

`Δ[A090658(n+1)]`
-/

namespace A082075.P7782724761606655182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090658 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082075.P7782724761606655182

namespace A082075

/-- `Δ[A090658(n+1)]` -/
def P7782724761606655182.Spec : Prop :=
  ∀ n, P7782724761606655182.a n = A082075 (n + 1)

end A082075

/-! ## A082075.P17514551123023835370

`Δ[A339900(Δ[n²])]`
-/

namespace A082075.P17514551123023835370
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339900 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082075.P17514551123023835370

namespace A082075

/-- `Δ[A339900(Δ[n²])]` -/
def P17514551123023835370.Spec : Prop :=
  ∀ n, P17514551123023835370.a n = A082075 (n + 1)

end A082075

/-! ## A082075.P16875610358960362585

`Δ[sqrt(A087691(n+1))]`
-/

namespace A082075.P16875610358960362585
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A087691 (n + 1) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082075.P16875610358960362585

namespace A082075

/-- `Δ[sqrt(A087691(n+1))]` -/
def P16875610358960362585.Spec : Prop :=
  ∀ n, P16875610358960362585.a n = (A082075 (n + 1) : ℝ)

end A082075

/-! ## A082075.P13687272724110848445

`Δ[2*A087915(n+1)]`
-/

namespace A082075.P13687272724110848445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A087915 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082075.P13687272724110848445

namespace A082075

/-- `Δ[2*A087915(n+1)]` -/
def P13687272724110848445.Spec : Prop :=
  ∀ n, P13687272724110848445.a n = A082075 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13687272724110848445.correct : P13687272724110848445.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082075] [A082075.P13687272724110848445.f1, A082075.P13687272724110848445.a, A082075.P3357822425675514285.a] [A002145, A002145.P4185971227795926526.f1, A002145.P4185971227795926526.a, A087915, A087915.P15618837605475670392.a, A005099, A005099.P10931608205613365939.a]

end A082075

/-! ## A082075.P5619362637782129225

`Δ[2*A089193(n+1)]`
-/

namespace A082075.P5619362637782129225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A089193 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082075.P5619362637782129225

namespace A082075

/-- `Δ[2*A089193(n+1)]` -/
def P5619362637782129225.Spec : Prop :=
  ∀ n, P5619362637782129225.a n = A082075 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5619362637782129225.correct : P5619362637782129225.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082075] [A082075.P5619362637782129225.f1, A082075.P5619362637782129225.a, A082075.P3357822425675514285.a] [A002145, A002145.P4185971227795926526.f1, A002145.P4185971227795926526.a, A089193, A089193.P2689755802632067634.a, A087915, A087915.P15618837605475670392.a, A005099, A005099.P10931608205613365939.a]

end A082075

/-! ## A082075.P15492820119818427243

`Δ[2*A089257(n+1)]`
-/

namespace A082075.P15492820119818427243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A089257 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082075.P15492820119818427243

namespace A082075

/-- `Δ[2*A089257(n+1)]` -/
def P15492820119818427243.Spec : Prop :=
  ∀ n, P15492820119818427243.a n = A082075 (n + 1)

end A082075

/-! ## A082075.P12960317504345094178

`Δ[2*A090670(n+1)]`
-/

namespace A082075.P12960317504345094178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A090670 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082075.P12960317504345094178

namespace A082075

/-- `Δ[2*A090670(n+1)]` -/
def P12960317504345094178.Spec : Prop :=
  ∀ n, P12960317504345094178.a n = A082075 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12960317504345094178.correct : P12960317504345094178.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082075] [A082075.P12960317504345094178.f1, A082075.P12960317504345094178.a, A082075.P3357822425675514285.a] [A002145, A002145.P4185971227795926526.f1, A002145.P4185971227795926526.a, A090670, A090670.P8610966387605569098.a, A087915, A087915.P15618837605475670392.a, A005099, A005099.P10931608205613365939.a]

end A082075

/-! ## A082075.P12457939893912742856

`Δ[2*A104635(n+1)]`
-/

namespace A082075.P12457939893912742856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A104635 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082075.P12457939893912742856

namespace A082075

/-- `Δ[2*A104635(n+1)]` -/
def P12457939893912742856.Spec : Prop :=
  ∀ n, P12457939893912742856.a n = A082075 (n + 1)

end A082075

/-! ## A082075.P13242297236667008110

`Δ[4*A005099(n+1)]`
-/

namespace A082075.P13242297236667008110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A005099 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082075.P13242297236667008110

namespace A082075

/-- `Δ[4*A005099(n+1)]` -/
def P13242297236667008110.Spec : Prop :=
  ∀ n, P13242297236667008110.a n = A082075 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13242297236667008110.correct : P13242297236667008110.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082075] [A082075.P13242297236667008110.f1, A082075.P13242297236667008110.a, A082075.P3357822425675514285.a] [A002145, A002145.P4185971227795926526.f1, A002145.P4185971227795926526.a, A005099, A005099.P10931608205613365939.a]

end A082075

/-! ## A082075.P12189679290804934844

`Δ[4*A089986(n+1)]`
-/

namespace A082075.P12189679290804934844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A089986 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082075.P12189679290804934844

namespace A082075

/-- `Δ[4*A089986(n+1)]` -/
def P12189679290804934844.Spec : Prop :=
  ∀ n, P12189679290804934844.a n = A082075 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12189679290804934844.correct : P12189679290804934844.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A082075] [A082075.P12189679290804934844.f1, A082075.P12189679290804934844.a, A082075.P3357822425675514285.a] [A002145, A002145.P4185971227795926526.f1, A002145.P4185971227795926526.a, A089986, A089986.P3429274986940726883.a, A005099, A005099.P10931608205613365939.a]

end A082075

/-! ## A082075.P16404905439010314297

`Δ[4*A095278(n+1)]`
-/

namespace A082075.P16404905439010314297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A095278 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082075.P16404905439010314297

namespace A082075

/-- `Δ[4*A095278(n+1)]` -/
def P16404905439010314297.Spec : Prop :=
  ∀ n, P16404905439010314297.a n = A082075 (n + 1)

end A082075

/-! ## A082075.P1509597820181990734

`Δ[4*A156287(n+1)]`
-/

namespace A082075.P1509597820181990734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A156287 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082075.P1509597820181990734

namespace A082075

/-- `Δ[4*A156287(n+1)]` -/
def P1509597820181990734.Spec : Prop :=
  ∀ n, P1509597820181990734.a n = A082075 (n + 1)

end A082075

/-! ## A082075.P8073752875569750508

`A042948(Δ[A090670(n+1)])`
-/

namespace A082075.P8073752875569750508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090670 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042948 (f1 (n + 1) - f1 n).toNat

end

end A082075.P8073752875569750508

namespace A082075

/-- `A042948(Δ[A090670(n+1)])` -/
def P8073752875569750508.Spec : Prop :=
  ∀ n, P8073752875569750508.a n = A082075 (n + 1)

end A082075

/-!
# A082076: First differences of primes of the form 4*k+3 (A002145), divided by 4.

The programs for A082076, the canonical program `A082076.P10587595082157337230` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082076 has offset 1).

The definition of A082076 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A082076.P46094791616447460

`(A002145(n+2)-A002145(n+1))/4`
-/

namespace A082076.P46094791616447460
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002145 (n + 2) - A002145 (n + 1) : ℚ) / 4

end

end A082076.P46094791616447460

namespace A082076

/-- `(A002145(n+2)-A002145(n+1))/4` -/
def P46094791616447460.Spec : Prop :=
  ∀ n, P46094791616447460.a n = (A082076 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P46094791616447460.correct : P46094791616447460.Spec := by
  sequence_tactic Tactics.window7_closers_references [A082076] [A082076.P46094791616447460.a, A082076.P10587595082157337230.f1, A082076.P10587595082157337230.a] [A002145, A002145.P4185971227795926526.f1, A002145.P4185971227795926526.a, A005099, A005099.P10931608205613365939.a]

end A082076

/-! ## A082076.P7841875774241282095

`Δ[p?[4*n-1]/4]`
-/

namespace A082076.P7841875774241282095
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n : ℤ) - 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082076.P7841875774241282095

namespace A082076

/-- `Δ[p?[4*n-1]/4]` -/
def P7841875774241282095.Spec : Prop :=
  ∀ n, P7841875774241282095.a n = (A082076 (n + 1) : ℚ)

end A082076

/-! ## A082076.P7885284445765850973

`A082075(n+1)/4`
-/

namespace A082076.P7885284445765850973
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A082075 (n + 1) : ℚ) / 4

end

end A082076.P7885284445765850973

namespace A082076

/-- `A082075(n+1)/4` -/
def P7885284445765850973.Spec : Prop :=
  ∀ n, P7885284445765850973.a n = (A082076 (n + 1) : ℚ)

end A082076

/-! ## A082076.P14725218971902961279

`A002265(A082075(n+1))`
-/

namespace A082076.P14725218971902961279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A082075 (n + 1)).toNat

end

end A082076.P14725218971902961279

namespace A082076

/-- `A002265(A082075(n+1))` -/
def P14725218971902961279.Spec : Prop :=
  ∀ n, P14725218971902961279.a n = A082076 (n + 1)

end A082076

/-! ## A082076.P7217580879660715149

`A008621(A082075(n+1)-1)`
-/

namespace A082076.P7217580879660715149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (A082075 (n + 1) - 1).toNat

end

end A082076.P7217580879660715149

namespace A082076

/-- `A008621(A082075(n+1)-1)` -/
def P7217580879660715149.Spec : Prop :=
  ∀ n, P7217580879660715149.a n = A082076 (n + 1)

end A082076

/-! ## A082076.P6972071761005452811

`A296030(C(A082075(n+1), 2))`
-/

namespace A082076.P6972071761005452811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296030 (Nat.choose (A082075 (n + 1)).toNat 2)

end

end A082076.P6972071761005452811

namespace A082076

/-- `A296030(C(A082075(n+1), 2))` -/
def P6972071761005452811.Spec : Prop :=
  ∀ n, P6972071761005452811.a n = A082076 (n + 1)

end A082076

/-! ## A082076.P10587595082157337230

`Δ[A005099(1+n)]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A082076

/-- `Δ[A005099(1+n)]` -/
def P10587595082157337230.Spec : Prop :=
  ∀ n, P10587595082157337230.a n = A082076 (n + 1)

theorem P10587595082157337230.correct : P10587595082157337230.Spec := by
  intro n
  simp only [A082076, Nat.add_sub_cancel]

end A082076

/-! ## A082076.P10895193384699084376

`Δ[A089986(1+n)]`
-/

namespace A082076.P10895193384699084376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089986 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082076.P10895193384699084376

namespace A082076

/-- `Δ[A089986(1+n)]` -/
def P10895193384699084376.Spec : Prop :=
  ∀ n, P10895193384699084376.a n = A082076 (n + 1)

end A082076

/-! ## A082076.P10584988029775886565

`Δ[A095278(1+n)]`
-/

namespace A082076.P10584988029775886565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095278 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082076.P10584988029775886565

namespace A082076

/-- `Δ[A095278(1+n)]` -/
def P10584988029775886565.Spec : Prop :=
  ∀ n, P10584988029775886565.a n = A082076 (n + 1)

end A082076

/-! ## A082076.P8936459785314532358

`Δ[A156287(n+1)]`
-/

namespace A082076.P8936459785314532358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156287 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082076.P8936459785314532358

namespace A082076

/-- `Δ[A156287(n+1)]` -/
def P8936459785314532358.Spec : Prop :=
  ∀ n, P8936459785314532358.a n = A082076 (n + 1)

end A082076

/-! ## A082076.P6145057656434582434

`Δ[A087915(n+1)/2]`
-/

namespace A082076.P6145057656434582434
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087915 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082076.P6145057656434582434

namespace A082076

/-- `Δ[A087915(n+1)/2]` -/
def P6145057656434582434.Spec : Prop :=
  ∀ n, P6145057656434582434.a n = (A082076 (n + 1) : ℚ)

end A082076

/-! ## A082076.P12478217743182884159

`Δ[A089193(n+1)/2]`
-/

namespace A082076.P12478217743182884159
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A089193 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082076.P12478217743182884159

namespace A082076

/-- `Δ[A089193(n+1)/2]` -/
def P12478217743182884159.Spec : Prop :=
  ∀ n, P12478217743182884159.a n = (A082076 (n + 1) : ℚ)

end A082076

/-! ## A082076.P9964635613812099155

`Δ[A089257(n+1)/2]`
-/

namespace A082076.P9964635613812099155
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A089257 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082076.P9964635613812099155

namespace A082076

/-- `Δ[A089257(n+1)/2]` -/
def P9964635613812099155.Spec : Prop :=
  ∀ n, P9964635613812099155.a n = (A082076 (n + 1) : ℚ)

end A082076

/-! ## A082076.P6912216444090391225

`Δ[A090670(n+1)/2]`
-/

namespace A082076.P6912216444090391225
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090670 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082076.P6912216444090391225

namespace A082076

/-- `Δ[A090670(n+1)/2]` -/
def P6912216444090391225.Spec : Prop :=
  ∀ n, P6912216444090391225.a n = (A082076 (n + 1) : ℚ)

end A082076

/-! ## A082076.P6697091862657012956

`Δ[A104635(n+1)/2]`
-/

namespace A082076.P6697091862657012956
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A104635 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082076.P6697091862657012956

namespace A082076

/-- `Δ[A104635(n+1)/2]` -/
def P6697091862657012956.Spec : Prop :=
  ∀ n, P6697091862657012956.a n = (A082076 (n + 1) : ℚ)

end A082076

/-! ## A082076.P367073535676322922

`Δ[A190105(n+1)/3]`
-/

namespace A082076.P367073535676322922
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A190105 (n + 1) : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082076.P367073535676322922

namespace A082076

/-- `Δ[A190105(n+1)/3]` -/
def P367073535676322922.Spec : Prop :=
  ∀ n, P367073535676322922.a n = (A082076 (n + 1) : ℚ)

end A082076

/-! ## A082076.P4755304763975707257

`Δ[A002145(n+1)/4]`
-/

namespace A082076.P4755304763975707257
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002145 (n + 1) : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082076.P4755304763975707257

namespace A082076

/-- `Δ[A002145(n+1)/4]` -/
def P4755304763975707257.Spec : Prop :=
  ∀ n, P4755304763975707257.a n = (A082076 (n + 1) : ℚ)

end A082076

/-! ## A082076.P1325975607452694512

`Δ[A089217(n+1)/4]`
-/

namespace A082076.P1325975607452694512
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A089217 (n + 1) : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082076.P1325975607452694512

namespace A082076

/-- `Δ[A089217(n+1)/4]` -/
def P1325975607452694512.Spec : Prop :=
  ∀ n, P1325975607452694512.a n = (A082076 (n + 1) : ℚ)

end A082076

/-! ## A082076.P12150738330204838160

`Δ[A090658(n+1)/4]`
-/

namespace A082076.P12150738330204838160
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090658 (n + 1) : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A082076.P12150738330204838160

namespace A082076

/-- `Δ[A090658(n+1)/4]` -/
def P12150738330204838160.Spec : Prop :=
  ∀ n, P12150738330204838160.a n = (A082076 (n + 1) : ℚ)

end A082076

/-! ## A082076.P13934932151177213137

`A005099(n+2)-A005099(n+1)`
-/

namespace A082076.P13934932151177213137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005099 (n + 2) - A005099 (n + 1)

end

end A082076.P13934932151177213137

namespace A082076

/-- `A005099(n+2)-A005099(n+1)` -/
def P13934932151177213137.Spec : Prop :=
  ∀ n, P13934932151177213137.a n = A082076 (n + 1)

end A082076

/-!
# A082077: Balanced primes of order two.

The programs for A082077, there is no canonical definition to state claims against.
-/

/-! ## A082077.P16223081625407576784

`∩[A180455(n+1), A219478(n+1)]`
-/

namespace A082077.P16223081625407576784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180455 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219478 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A082077.P16223081625407576784

/-! ## A082077.P3278375468678106965

`A151800(A151800(A293395(n+1)))`
-/

namespace A082077.P3278375468678106965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A151800 (A293395 (n + 1)).toNat).toNat

end

end A082077.P3278375468678106965

/-! ## A082077.P12144362805943176671

`A000040(A000720(A293395(n+1))+2)`
-/

namespace A082077.P12144362805943176671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A000720 (A293395 (n + 1)).toNat + 2).toNat

end

end A082077.P12144362805943176671

/-! ## A082077.P8211581954641246115

`A004139(∑{d}[A293395(n+1), A000720(#)])`
-/

namespace A082077.P8211581954641246115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293395 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (∑ d ∈ Nat.divisors (f1 n).natAbs, A000720 d).toNat

end

end A082077.P8211581954641246115

/-! ## A082077.P15912941889955817447

`A008578(∑{d}[A293395(n+1), A000720(#)]+3)`
-/

namespace A082077.P15912941889955817447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293395 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (∑ d ∈ Nat.divisors (f1 n).natAbs, A000720 d + 3).toNat

end

end A082077.P15912941889955817447

/-! ## A082077.P17934202154777552622

`∩[A090403(n+1), A219505(n+1)]`
-/

namespace A082077.P17934202154777552622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090403 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219505 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A082077.P17934202154777552622

/-! ## A082077.P17275400985784439032

`∩[A180455(n+1), A219505(n+1)]`
-/

namespace A082077.P17275400985784439032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180455 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219505 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A082077.P17275400985784439032

/-!
# A082078: Balanced primes of order three.

The programs for A082078, the canonical program `A082078.P11842051904754166604` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082078 has offset 1).

The definition of A082078 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 243 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A082078.P11842051904754166604

`p?[gcd(A127334(n+3), A157996(n+1))]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A082078

/-- `p?[gcd(A127334(n+3), A157996(n+1))]` -/
def P11842051904754166604.Spec : Prop :=
  ∀ n, (P11842051904754166604.a n : ℤ) = A082078 (n + 1)

theorem P11842051904754166604.correct : P11842051904754166604.Spec := by
  intro n
  simp only [A082078, Nat.add_sub_cancel]

end A082078

/-! ## A082078.P1781348013419097267

`p?[gcd(A008578(n+5), A127334(n+1))]`
-/

namespace A082078.P1781348013419097267
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A008578 (n + 5)) (A127334 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A082078.P1781348013419097267

namespace A082078

/-- `p?[gcd(A008578(n+5), A127334(n+1))]` -/
def P1781348013419097267.Spec : Prop :=
  ∀ n, (P1781348013419097267.a n : ℤ) = A082078 (n + 1)

end A082078

/-! ## A082078.P12241079949945363017

`record[gcd(A008578(n+8), A127334(n+4))]`
-/

namespace A082078.P12241079949945363017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A008578 (n + 8)) (A127334 (n + 4))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A082078.P12241079949945363017

namespace A082078

/-- `record[gcd(A008578(n+8), A127334(n+4))]` -/
def P12241079949945363017.Spec : Prop :=
  ∀ n, (P12241079949945363017.a n : ℤ) = A082078 (n + 1)

end A082078

/-!
# A082080: Smallest balanced prime of order n.

The programs for A082080, there is no canonical definition to state claims against.
-/

/-! ## A082080.P3687737466526300484

`A000040(A364163(n))`
-/

namespace A082080.P3687737466526300484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A364163 n).toNat

end

end A082080.P3687737466526300484

/-!
# A082081: a(n) = fixed point reached when the pseudo-log function A008475 is iterated starting from n.

The programs for A082081, there is no canonical definition to state claims against.
-/

/-! ## A082081.P12771819156429697004

`and(A211997(n+1), A222416(A222416(n+1)))`
-/

namespace A082081.P12771819156429697004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A211997 (n + 1)) (A222416 (A222416 (n + 1)).toNat)

end

end A082081.P12771819156429697004

/-!
# A082082: Number of steps to reach 1 in the process of expanding the interval (i1,i2) successively to right and left, such that i1 and i2 always stay coprime, starting with (n,n).

The programs for A082082, there is no canonical definition to state claims against.
-/

/-! ## A082082.P6688223085260864688

`A084426(2+n)/2`
-/

namespace A082082.P6688223085260864688
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A084426 (2 + n) : ℚ) / 2

end

end A082082.P6688223085260864688

/-! ## A082082.P3504999985078373521

`A001281(A084426(n+2))`
-/

namespace A082082.P3504999985078373521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A084426 (n + 2)).toNat

end

end A082082.P3504999985078373521

/-! ## A082082.P6224062859958267787

`A004524(A084426(n+2)+1)`
-/

namespace A082082.P6224062859958267787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A084426 (n + 2) + 1).toNat

end

end A082082.P6224062859958267787

/-! ## A082082.P1770638562824244707

`A004526(A084426(n+2)+1)`
-/

namespace A082082.P1770638562824244707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A084426 (n + 2) + 1).toNat

end

end A082082.P1770638562824244707

/-! ## A082082.P5246305696542474571

`A028242(A084426(n+2)+1)`
-/

namespace A082082.P5246305696542474571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (A084426 (n + 2) + 1).toNat

end

end A082082.P5246305696542474571

/-! ## A082082.P13499299361589714022

`A000463(A084426(n+2)-1)`
-/

namespace A082082.P13499299361589714022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (A084426 (n + 2) - 1).toNat

end

end A082082.P13499299361589714022

/-! ## A082082.P16657605239466522394

`A001057(A084426(n+2)-1)`
-/

namespace A082082.P16657605239466522394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (A084426 (n + 2) - 1).toNat

end

end A082082.P16657605239466522394

/-! ## A082082.P12801786670243196681

`A003602(A084426(n+2)-1)`
-/

namespace A082082.P12801786670243196681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (A084426 (n + 2) - 1).toNat

end

end A082082.P12801786670243196681

/-! ## A082082.P1117523416762504654

`A008619(A084426(n+2)-1)`
-/

namespace A082082.P1117523416762504654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A084426 (n + 2) - 1).toNat

end

end A082082.P1117523416762504654

/-! ## A082082.P4879651905288121491

`A274923(A084426(n+2)²)`
-/

namespace A082082.P4879651905288121491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274923 (A084426 (n + 2) ^ 2).toNat

end

end A082082.P4879651905288121491

/-!
# A082083: a(n) = A082081(n!) = A082081(A000142(n)); fixed points of iterated A008475 function initiated at factorials as initial values.

The programs for A082083, there is no canonical definition to state claims against.
-/

/-! ## A082083.P12358156090007188573

`A081402(n+1)%A000053(A304090(n+1))`
-/

namespace A082083.P12358156090007188573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A081402 (n + 1)) (A000053 (A304090 (n + 1)).toNat)

end

end A082083.P12358156090007188573

/-! ## A082083.P14169293701457549934

`A008475(A074591(n+1)+A034699(n+1)!)`
-/

namespace A082083.P14169293701457549934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008475 (A074591 (n + 1) + (Nat.factorial (A034699 (n + 1)).toNat : ℤ)).toNat

end

end A082083.P14169293701457549934

/-!
# A082084: a(n) = A029908(n!) = A029908(A000142(n)); fixed points of iterated A001414 function if started at factorials as initial values.

The programs for A082084, there is no canonical definition to state claims against.
-/

/-! ## A082084.P9499348896604075872

`A029908(A025281(n+1)+floor(acot(n)))`
-/

namespace A082084.P9499348896604075872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029908 (A025281 (n + 1) + ⌊SequenceMachineLib.acot (n : ℝ)⌋).toNat

end

end A082084.P9499348896604075872

/-!
# A082085: Fixed points when A008475 is iterated started at factorials of prime numbers.

The programs for A082085, there is no canonical definition to state claims against.
-/

/-! ## A082085.P15107951623507125707

`A082083(p?[comp[n²]])`
-/

namespace A082085.P15107951623507125707
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082083 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A082085.P15107951623507125707

/-! ## A082085.P18226489469999625135

`∑{d}[p?[xor(1, n)+1], A082083(#)]`
-/

namespace A082085.P18226489469999625135
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A082083 d

end

end A082085.P18226489469999625135

/-!
# A082086: Fixed points when A001414 is iterated and started at factorials of prime numbers.

The programs for A082086, there is no canonical definition to state claims against.
-/

/-! ## A082086.P10340987225084268667

`A082084(A000040(1+n))`
-/

namespace A082086.P10340987225084268667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082084 (A000040 (1 + n)).toNat

end

end A082086.P10340987225084268667

/-!
# A082087: a(n) is the fixed point if function A008472 is iterated when started at initial value n!.

The programs for A082087, there is no canonical definition to state claims against.
-/

/-! ## A082087.P8725068571924906936

`A082088(A000720(2+n))`
-/

namespace A082087.P8725068571924906936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082088 (A000720 (2 + n)).toNat

end

end A082087.P8725068571924906936

/-! ## A082087.P12090575609861196390

`A075860(A034387(n+2))`
-/

namespace A082087.P12090575609861196390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075860 (A034387 (n + 2)).toNat

end

end A082087.P12090575609861196390

/-!
# A082088: a(n) is the fixed point if function A008472 is iterated when started at initial value prime[n]!.

The programs for A082088, there is no canonical definition to state claims against.
-/

/-! ## A082088.P15361325645765959338

`A082087(A000040(1+n))`
-/

namespace A082088.P15361325645765959338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082087 (A000040 (1 + n)).toNat

end

end A082088.P15361325645765959338

/-! ## A082088.P11283311224015492864

`A000040(A082089(2+n))`
-/

namespace A082088.P11283311224015492864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A082089 (2 + n)).toNat

end

end A082088.P11283311224015492864

/-! ## A082088.P8932069942705539094

`A008578(A082089(n+2)+1)`
-/

namespace A082088.P8932069942705539094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A082089 (n + 2) + 1).toNat

end

end A082088.P8932069942705539094

/-! ## A082088.P12504227501477736870

`A158611(A082089(n+2)+2)`
-/

namespace A082088.P12504227501477736870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A082089 (n + 2) + 2).toNat

end

end A082088.P12504227501477736870

/-! ## A082088.P18113750518925401780

`∑{d}[A082089(n+2), A007444(#)]`
-/

namespace A082088.P18113750518925401780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082089 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A007444 d

end

end A082088.P18113750518925401780

/-! ## A082088.P14616540369455692339

`A073846(2*A082089(n+2))`
-/

namespace A082088.P14616540369455692339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (2 * A082089 (n + 2)).toNat

end

end A082088.P14616540369455692339

/-! ## A082088.P18102826486575683369

`A075860(A007504(n+1))`
-/

namespace A082088.P18102826486575683369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075860 (A007504 (n + 1)).toNat

end

end A082088.P18102826486575683369

/-!
# A082089: a(n)-th prime is the fixed point if function A008472 is iterated when started at factorial of n-th prime.

The programs for A082089, there is no canonical definition to state claims against.
-/

/-! ## A082089.P11231053930054712144

`A000720(A082088(n+1))`
-/

namespace A082089.P11231053930054712144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A082088 (n + 1)).toNat

end

end A082089.P11231053930054712144

/-! ## A082089.P16557034711191913194

`A061395(A040001(n)*A082088(n+1))`
-/

namespace A082089.P16557034711191913194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A040001 n * A082088 (n + 1)).toNat

end

end A082089.P16557034711191913194

/-! ## A082089.P3251610125400499452

`A061395(2*A082088(n+1))`
-/

namespace A082089.P3251610125400499452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (2 * A082088 (n + 1)).toNat

end

end A082089.P3251610125400499452

/-!
# A082090: Length of iteration sequence if function A056239, a pseudo-logarithm is iterated and started at n. Fixed point equals zero for all initial values.

The programs for A082090, the canonical program `A082090.P12813124670423497259` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082090 has offset 1).

The definition of A082090 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A082090.P833122256208821060

`1+a(A056239(n+1)-1)` with `a(0)=2`
-/

namespace A082090.P833122256208821060
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  1 + a (A056239 (n + 1) - 1).toNat

end

end A082090.P833122256208821060

namespace A082090

/-- `1+a(A056239(n+1)-1)` -/
def P833122256208821060.Spec : Prop :=
  ∀ n, (P833122256208821060.a n : ℤ) = A082090 (n + 1)

end A082090

/-! ## A082090.P871504834533044669

`1+a(n-A178503(n+1))` with `a(0)=2`
-/

namespace A082090.P871504834533044669
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  1 + a ((n : ℤ) - A178503 (n + 1)).toNat

end

end A082090.P871504834533044669

namespace A082090

/-- `1+a(n-A178503(n+1))` -/
def P871504834533044669.Spec : Prop :=
  ∀ n, (P871504834533044669.a n : ℤ) = A082090 (n + 1)

end A082090

/-! ## A082090.P9865583646298739980

`a(A316436(2*(n+1))-2)+1` with `a(0)=2`
-/

namespace A082090.P9865583646298739980
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (A316436 (2 * (n + 1)) - 2).toNat + 1

end

end A082090.P9865583646298739980

namespace A082090

/-- `a(A316436(2*(n+1))-2)+1` -/
def P9865583646298739980.Spec : Prop :=
  ∀ n, (P9865583646298739980.a n : ℤ) = A082090 (n + 1)

end A082090

/-! ## A082090.P12813124670423497259

`a(∑{d}[n+1, A297109(#)]-1)+1` with `a(0)=2`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A082090

/-- `a(∑{d}[n+1, A297109(#)]-1)+1` -/
def P12813124670423497259.Spec : Prop :=
  ∀ n, (P12813124670423497259.a n : ℤ) = A082090 (n + 1)

theorem P12813124670423497259.correct : P12813124670423497259.Spec := by
  intro n
  simp only [A082090, Nat.add_sub_cancel]

end A082090

/-! ## A082090.P11177437133042145590

`a(A023443(A056239(n+1)))+1` with `a(0)=2`
-/

namespace A082090.P11177437133042145590
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (A023443 (A056239 (n + 1)).toNat).toNat + 1

end

end A082090.P11177437133042145590

namespace A082090

/-- `a(A023443(A056239(n+1)))+1` -/
def P11177437133042145590.Spec : Prop :=
  ∀ n, (P11177437133042145590.a n : ℤ) = A082090 (n + 1)

end A082090

/-! ## A082090.P7162523177197601832

`a(A304739(A064664(n+1))-1)+1` with `a(0)=2`
-/

namespace A082090.P7162523177197601832
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (A304739 (A064664 (n + 1)).toNat - 1).toNat + 1

end

end A082090.P7162523177197601832

namespace A082090

/-- `a(A304739(A064664(n+1))-1)+1` -/
def P7162523177197601832.Spec : Prop :=
  ∀ n, (P7162523177197601832.a n : ℤ) = A082090 (n + 1)

end A082090

/-! ## A082090.P16623158128160476231

`a(A243503(n+1)-A278520(n+1)-1)+1` with `a(0)=2`
-/

namespace A082090.P16623158128160476231
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (A243503 (n + 1) - A278520 (n + 1) - 1).toNat + 1

end

end A082090.P16623158128160476231

namespace A082090

/-- `a(A243503(n+1)-A278520(n+1)-1)+1` -/
def P16623158128160476231.Spec : Prop :=
  ∀ n, (P16623158128160476231.a n : ℤ) = A082090 (n + 1)

end A082090

/-! ## A082090.P2789675290991404973

`a(A325135(n+1)+A347381(n+1)+A347380(n+1)-1)+1` with `a(0)=2`
-/

namespace A082090.P2789675290991404973
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (A325135 (n + 1) + (A347381 (n + 1) + A347380 (n + 1)) - 1).toNat + 1

end

end A082090.P2789675290991404973

namespace A082090

/-- `a(A325135(n+1)+A347381(n+1)+A347380(n+1)-1)+1` -/
def P2789675290991404973.Spec : Prop :=
  ∀ n, (P2789675290991404973.a n : ℤ) = A082090 (n + 1)

end A082090

/-! ## A082090.P8256973039171363891

`a(log2(A248692(n+1))-1)+1` with `a(0)=2`
-/

namespace A082090.P8256973039171363891
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (SequenceMachineLib.roundAway (Real.logb 2 (A248692 (n + 1) : ℝ) - 1)).toNat + 1

end

end A082090.P8256973039171363891

namespace A082090

/-- `a(log2(A248692(n+1))-1)+1` -/
def P8256973039171363891.Spec : Prop :=
  ∀ n, (P8256973039171363891.a n : ℤ) = A082090 (n + 1)

end A082090

/-! ## A082090.P1578220447104114429

`a(floor(log2(A233249(2*(n+1))))-1)+1` with `a(0)=2`
-/

namespace A082090.P1578220447104114429
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (Nat.log 2 (A233249 (2 * (n + 1))).toNat - 1) + 1

end

end A082090.P1578220447104114429

namespace A082090

/-- `a(floor(log2(A233249(2*(n+1))))-1)+1` -/
def P1578220447104114429.Spec : Prop :=
  ∀ n, (P1578220447104114429.a n : ℤ) = A082090 (n + 1)

end A082090

/-! ## A082090.P6725137633737621939

`a(A346698((n+1)²)-1)+1` with `a(0)=2`
-/

namespace A082090.P6725137633737621939
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (A346698 ((n + 1) ^ 2) - 1).toNat + 1

end

end A082090.P6725137633737621939

namespace A082090

/-- `a(A346698((n+1)²)-1)+1` -/
def P6725137633737621939.Spec : Prop :=
  ∀ n, (P6725137633737621939.a n : ℤ) = A082090 (n + 1)

end A082090

/-! ## A082090.P4276180644352794380

`a(A346700((n+1)²)-1)+1` with `a(0)=2`
-/

namespace A082090.P4276180644352794380
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (A346700 ((n + 1) ^ 2) - 1).toNat + 1

end

end A082090.P4276180644352794380

namespace A082090

/-- `a(A346700((n+1)²)-1)+1` -/
def P4276180644352794380.Spec : Prop :=
  ∀ n, (P4276180644352794380.a n : ℤ) = A082090 (n + 1)

end A082090

/-!
# A082091: a(n) = one more than the number of iterations of A005361 needed to reach 1 from the starting value n.

The programs for A082091, the canonical program `A082091.P12026919801001082135` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082091 has offset 1).

The definition of A082091 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A082091.P12026919801001082135

`1+a(A005361(n+1)-1)` with `a(0)=1`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A082091

/-- `1+a(A005361(n+1)-1)` -/
def P12026919801001082135.Spec : Prop :=
  ∀ n, (P12026919801001082135.a n : ℤ) = A082091 (n + 1)

theorem P12026919801001082135.correct : P12026919801001082135.Spec := by
  intro n
  simp only [A082091, Nat.add_sub_cancel]

end A082091

/-! ## A082091.P10924762033973148503

`1+a(∏{e}[1+n, #]-1)` with `a(0)=1`
-/

namespace A082091.P10924762033973148503
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  1 + a (∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p - 1)

end

end A082091.P10924762033973148503

namespace A082091

/-- `1+a(∏{e}[1+n, #]-1)` -/
def P10924762033973148503.Spec : Prop :=
  ∀ n, (P10924762033973148503.a n : ℤ) = A082091 (n + 1)

end A082091

/-! ## A082091.P12143584205177213562

`a(∏{p}[n+1, val(n+1, #)]-1)+1` with `a(0)=1`
-/

namespace A082091.P12143584205177213562
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (∏ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation (n + 1) p - 1) + 1

end

end A082091.P12143584205177213562

namespace A082091

/-- `a(∏{p}[n+1, val(n+1, #)]-1)+1` -/
def P12143584205177213562.Spec : Prop :=
  ∀ n, (P12143584205177213562.a n : ℤ) = A082091 (n + 1)

end A082091

/-! ## A082091.P11723301502856768449

`1+a(A183094(n+1))` with `a(0)=1`
-/

namespace A082091.P11723301502856768449
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  1 + a (A183094 (n + 1)).toNat

end

end A082091.P11723301502856768449

namespace A082091

/-- `1+a(A183094(n+1))` -/
def P11723301502856768449.Spec : Prop :=
  ∀ n, (P11723301502856768449.a n : ℤ) = A082091 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P11723301502856768449.correct : P11723301502856768449.Spec := by
  sequence_tactic Tactics.offset_window_closers [A082091] [A082091.P11723301502856768449.a, A082091.P12026919801001082135.a] []

end A082091

/-! ## A082091.P10785453544048835167

`1+a(A023443(∏{e}[n+1, #]))` with `a(0)=1`
-/

namespace A082091.P10785453544048835167
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  1 + a (A023443 (∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)).toNat

end

end A082091.P10785453544048835167

namespace A082091

/-- `1+a(A023443(∏{e}[n+1, #]))` -/
def P10785453544048835167.Spec : Prop :=
  ∀ n, (P10785453544048835167.a n : ℤ) = A082091 (n + 1)

end A082091

/-! ## A082091.P9408259762746531279

`A228683(a(∏{e}[n+1, #]-1))` with `a(0)=1`
-/

namespace A082091.P9408259762746531279
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A228683 (a (∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p - 1)).toNat

end

end A082091.P9408259762746531279

namespace A082091

/-- `A228683(a(∏{e}[n+1, #]-1))` -/
def P9408259762746531279.Spec : Prop :=
  ∀ n, P9408259762746531279.a n = A082091 (n + 1)

end A082091

/-! ## A082091.P5219981520351771121

`A291769(a(∏{e}[n+1, #]-1))` with `a(0)=1`
-/

namespace A082091.P5219981520351771121
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A291769 (a (∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p - 1)).toNat

end

end A082091.P5219981520351771121

namespace A082091

/-- `A291769(a(∏{e}[n+1, #]-1))` -/
def P5219981520351771121.Spec : Prop :=
  ∀ n, P5219981520351771121.a n = A082091 (n + 1)

end A082091

/-! ## A082091.P13208811980577659545

`a(∑{d}[A003557(n+1), gcd(n, #)]-1)+1` with `a(0)=1`
-/

namespace A082091.P13208811980577659545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (∑ d ∈ Nat.divisors (f1 n).natAbs, Nat.gcd n d - 1) + 1

end

end A082091.P13208811980577659545

namespace A082091

/-- `a(∑{d}[A003557(n+1), gcd(n, #)]-1)+1` -/
def P13208811980577659545.Spec : Prop :=
  ∀ n, (P13208811980577659545.a n : ℤ) = A082091 (n + 1)

end A082091

/-! ## A082091.P3894397090305850100

`a(A003963(A181819(n+1))-1)+1` with `a(0)=1`
-/

namespace A082091.P3894397090305850100
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (A003963 (A181819 (n + 1)).toNat - 1).toNat + 1

end

end A082091.P3894397090305850100

namespace A082091

/-- `a(A003963(A181819(n+1))-1)+1` -/
def P3894397090305850100.Spec : Prop :=
  ∀ n, (P3894397090305850100.a n : ℤ) = A082091 (n + 1)

end A082091

/-!
# A082092: Composite k such that d(k) < d(sigma(k)), i.e., A000005(k) < A000005(A000203(k)).

The programs for A082092, the canonical program `A082092.P6243506660087546577` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082092 has offset 1).

The definition of A082092 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8729 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A082092.P1716130285402541488

`eq[C(A006530(n+1), n)+1, A295306(n+1)]+1`
-/

namespace A082092.P1716130285402541488
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A006530 (n + 1)).toNat n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295306 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A082092.P1716130285402541488

namespace A082092

/-- `eq[C(A006530(n+1), n)+1, A295306(n+1)]+1` -/
def P1716130285402541488.Spec : Prop :=
  ∀ n, (P1716130285402541488.a n : ℤ) = A082092 (n + 1)

end A082092

/-! ## A082092.P6243506660087546577

`filter[A073803(n+1), A005171(#)]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A082092

/-- `filter[A073803(n+1), A005171(#)]` -/
def P6243506660087546577.Spec : Prop :=
  ∀ n, P6243506660087546577.a n = A082092 (n + 1)

theorem P6243506660087546577.correct : P6243506660087546577.Spec := by
  intro n
  simp only [A082092, Nat.add_sub_cancel]

end A082092

/-! ## A082092.P14138267924145577700

`filter[A073803(1+n), A066247(#)]`
-/

namespace A082092.P14138267924145577700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073803 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A082092.P14138267924145577700

namespace A082092

/-- `filter[A073803(1+n), A066247(#)]` -/
def P14138267924145577700.Spec : Prop :=
  ∀ n, P14138267924145577700.a n = A082092 (n + 1)

end A082092

/-! ## A082092.P1280450671531017903

`∩[A002808(n+1), A073803(n+1)]`
-/

namespace A082092.P1280450671531017903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073803 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A082092.P1280450671531017903

namespace A082092

/-- `∩[A002808(n+1), A073803(n+1)]` -/
def P1280450671531017903.Spec : Prop :=
  ∀ n, (P1280450671531017903.a n : ℤ) = A082092 (n + 1)

end A082092

/-! ## A082092.P9968474358486172563

`∩[A018252(n+1), A073803(n+1)]`
-/

namespace A082092.P9968474358486172563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073803 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A082092.P9968474358486172563

namespace A082092

/-- `∩[A018252(n+1), A073803(n+1)]` -/
def P9968474358486172563.Spec : Prop :=
  ∀ n, (P9968474358486172563.a n : ℤ) = A082092 (n + 1)

end A082092

/-! ## A082092.P5484268495520974290

`∩[A056653(n+1), A073803(n+1)]`
-/

namespace A082092.P5484268495520974290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056653 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073803 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A082092.P5484268495520974290

namespace A082092

/-- `∩[A056653(n+1), A073803(n+1)]` -/
def P5484268495520974290.Spec : Prop :=
  ∀ n, (P5484268495520974290.a n : ℤ) = A082092 (n + 1)

end A082092

/-! ## A082092.P10151230974541217951

`∩[A065090(n+1), A073803(n+1)]`
-/

namespace A082092.P10151230974541217951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073803 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A082092.P10151230974541217951

namespace A082092

/-- `∩[A065090(n+1), A073803(n+1)]` -/
def P10151230974541217951.Spec : Prop :=
  ∀ n, (P10151230974541217951.a n : ℤ) = A082092 (n + 1)

end A082092

/-! ## A082092.P18334962475116502487

`∩[A073803(n+1), A141468(n+1)]`
-/

namespace A082092.P18334962475116502487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073803 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A082092.P18334962475116502487

namespace A082092

/-- `∩[A073803(n+1), A141468(n+1)]` -/
def P18334962475116502487.Spec : Prop :=
  ∀ n, (P18334962475116502487.a n : ℤ) = A082092 (n + 1)

end A082092

/-! ## A082092.P10921312748751624887

`∩[A073803(n+1), A343311(n+1)]`
-/

namespace A082092.P10921312748751624887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073803 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343311 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A082092.P10921312748751624887

namespace A082092

/-- `∩[A073803(n+1), A343311(n+1)]` -/
def P10921312748751624887.Spec : Prop :=
  ∀ n, (P10921312748751624887.a n : ℤ) = A082092 (n + 1)

end A082092

/-! ## A082092.P1719427104036475004

`A026234(p?[A026234(n+1)*A295306(n+1)])`
-/

namespace A082092.P1719427104036475004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026234 (n + 1) * A295306 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026234 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A082092.P1719427104036475004

namespace A082092

/-- `A026234(p?[A026234(n+1)*A295306(n+1)])` -/
def P1719427104036475004.Spec : Prop :=
  ∀ n, P1719427104036475004.a n = A082092 (n + 1)

end A082092

/-! ## A082092.P2055657663867516830

`∩[A073803(n+1), A111774(n+1)]`
-/

namespace A082092.P2055657663867516830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073803 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111774 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A082092.P2055657663867516830

namespace A082092

/-- `∩[A073803(n+1), A111774(n+1)]` -/
def P2055657663867516830.Spec : Prop :=
  ∀ n, (P2055657663867516830.a n : ℤ) = A082092 (n + 1)

end A082092

/-!
# A082094: A 2nd-order recursion: a(1)=a(2)=1; a(n) = prime(a(n-1)) + primepi(a(n-2)) = A000040(a(n-1)) + A000720(a(n-2)).

The programs for A082094, the canonical program `A082094.P9458574918407849658` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082094 has offset 1).

The definition of A082094 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(a(n-1))+A000720(a(n-2))` (program `A082094.P9458574918407849658`, by `A082094.P9458574918407849658.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A082094.P9458574918407849658

`A000040(a(n-1))+A000720(a(n-2))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A082094

/-- `A000040(a(n-1))+A000720(a(n-2))` -/
def P9458574918407849658.Spec : Prop :=
  ∀ n, P9458574918407849658.a n = A082094 (n + 1)

theorem P9458574918407849658.correct : P9458574918407849658.Spec := by
  intro n
  simp only [A082094, Nat.add_sub_cancel]

end A082094

/-! ## A082094.P16946178144589104714

`∑[A332023(A060049(n))]`
-/

namespace A082094.P16946178144589104714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332023 (A060049 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A082094.P16946178144589104714

namespace A082094

/-- `∑[A332023(A060049(n))]` -/
def P16946178144589104714.Spec : Prop :=
  ∀ n, P16946178144589104714.a n = A082094 (n + 1)

end A082094

/-! ## A082094.P11692917839856003690

`A344420(A101901(n))+round(sqrt(n²+1))`
-/

namespace A082094.P11692917839856003690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344420 (A101901 n).toNat + SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))

end

end A082094.P11692917839856003690

namespace A082094

/-- `A344420(A101901(n))+round(sqrt(n²+1))` -/
def P11692917839856003690.Spec : Prop :=
  ∀ n, P11692917839856003690.a n = A082094 (n + 1)

end A082094

/-! ## A082094.P2205556535552792032

`A066339(A123421(n+1)+A020742(n))`
-/

namespace A082094.P2205556535552792032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066339 (A123421 (n + 1) + A020742 n).toNat

end

end A082094.P2205556535552792032

namespace A082094

/-- `A066339(A123421(n+1)+A020742(n))` -/
def P2205556535552792032.Spec : Prop :=
  ∀ n, P2205556535552792032.a n = A082094 (n + 1)

end A082094

/-!
# A082095: A 2nd order recursion: a(1)=a(2)=1, a(n) = prime(a(n-2)) + pi(a(n-1)) = A000040(a(n-2)) + A000720(a(n-1)).

The programs for A082095, the canonical program `A082095.P9373068488610990300` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082095 has offset 1).

The definition of A082095 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(a(n-2))+A000720(a(n-1))` (program `A082095.P9373068488610990300`, by `A082095.P9373068488610990300.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A082095.P9373068488610990300

`A000040(a(n-2))+A000720(a(n-1))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A082095

/-- `A000040(a(n-2))+A000720(a(n-1))` -/
def P9373068488610990300.Spec : Prop :=
  ∀ n, P9373068488610990300.a n = A082095 (n + 1)

theorem P9373068488610990300.correct : P9373068488610990300.Spec := by
  intro n
  simp only [A082095, Nat.add_sub_cancel]

end A082095

/-! ## A082095.P1407619780594235830

`A285054(A191792(n))`
-/

namespace A082095.P1407619780594235830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285054 (A191792 n).toNat

end

end A082095.P1407619780594235830

namespace A082095

/-- `A285054(A191792(n))` -/
def P1407619780594235830.Spec : Prop :=
  ∀ n, P1407619780594235830.a n = A082095 (n + 1)

end A082095

/-! ## A082095.P14232156840920699810

`A051661(A293671(n+1))`
-/

namespace A082095.P14232156840920699810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051661 (A293671 (n + 1)).toNat

end

end A082095.P14232156840920699810

namespace A082095

/-- `A051661(A293671(n+1))` -/
def P14232156840920699810.Spec : Prop :=
  ∀ n, P14232156840920699810.a n = A082095 (n + 1)

end A082095

/-! ## A082095.P17875785649637007476

`A130148(A003040(n+2))`
-/

namespace A082095.P17875785649637007476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130148 (A003040 (n + 2)).toNat

end

end A082095.P17875785649637007476

namespace A082095

/-- `A130148(A003040(n+2))` -/
def P17875785649637007476.Spec : Prop :=
  ∀ n, P17875785649637007476.a n = A082095 (n + 1)

end A082095

/-!
# A082096: A 2nd order recursion: a(1)=a(2)=1; a(n) = prime(a(n-2)+a(n-1)) = A000040(a(n-2)+a(n-1)).

The programs for A082096, the canonical program `A082096.P9035175122493942486` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082096 has offset 1).

The definition of A082096 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(a(n-2)+a(n-1))` (program `A082096.P9035175122493942486`, by `A082096.P9035175122493942486.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A082096.P14950257233715833475

`A000040(a(n-1)+a(n-2))` with `a(0)=1, a(1)=1`
-/

namespace A082096.P14950257233715833475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A000040 (a (n - 1) + a (n - 2)).toNat

end

end A082096.P14950257233715833475

namespace A082096

/-- `A000040(a(n-1)+a(n-2))` -/
def P14950257233715833475.Spec : Prop :=
  ∀ n, P14950257233715833475.a n = A082096 (n + 1)

end A082096

/-! ## A082096.P9035175122493942486

`A000040(a(n-2)+a(n-1))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A082096

/-- `A000040(a(n-2)+a(n-1))` -/
def P9035175122493942486.Spec : Prop :=
  ∀ n, P9035175122493942486.a n = A082096 (n + 1)

theorem P9035175122493942486.correct : P9035175122493942486.Spec := by
  intro n
  simp only [A082096, Nat.add_sub_cancel]

end A082096

/-! ## A082096.P10822983835341129935

`A001748(a(n-1)+a(n-2))/3` with `a(0)=1, a(1)=1`
-/

namespace A082096.P10822983835341129935
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  (A001748 (SequenceMachineLib.roundAway (a (n - 1) + a (n - 2))).toNat : ℚ) / 3

end

end A082096.P10822983835341129935

namespace A082096

/-- `A001748(a(n-1)+a(n-2))/3` -/
def P10822983835341129935.Spec : Prop :=
  ∀ n, P10822983835341129935.a n = (A082096 (n + 1) : ℚ)

end A082096

/-! ## A082096.P527002067978609043

`A001749(a(n-1)+a(n-2))/4` with `a(0)=1, a(1)=1`
-/

namespace A082096.P527002067978609043
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  (A001749 (SequenceMachineLib.roundAway (a (n - 1) + a (n - 2))).toNat : ℚ) / 4

end

end A082096.P527002067978609043

namespace A082096

/-- `A001749(a(n-1)+a(n-2))/4` -/
def P527002067978609043.Spec : Prop :=
  ∀ n, P527002067978609043.a n = (A082096 (n + 1) : ℚ)

end A082096

/-!
# A082097: a(n) = d(a(n-1)) + n = A000005(a(n-1)) + n, with a(1)=1.

The programs for A082097, the canonical program `A082097.P10250578790295888571` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A082097 has offset 1).

The definition of A082097 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000005(a(n-1))+n+1` (program `A082097.P10250578790295888571`, by `A082097.P10250578790295888571.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A082097.P10250578790295888571

`A000005(a(n-1))+n+1` with `a(0)=1, a(1)=1, a(2)=1`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A082097

/-- `A000005(a(n-1))+n+1` -/
def P10250578790295888571.Spec : Prop :=
  ∀ n, P10250578790295888571.a n = A082097 (n + 1)

theorem P10250578790295888571.correct : P10250578790295888571.Spec := by
  intro n
  simp only [A082097, Nat.add_sub_cancel]

end A082097

/-! ## A082097.P3805464410299744197

`1+A000005(a(n-1))+n` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A082097.P3805464410299744197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  1 + A000005 (a (n - 1)).toNat + (n : ℤ)

end

end A082097.P3805464410299744197

namespace A082097

/-- `1+A000005(a(n-1))+n` -/
def P3805464410299744197.Spec : Prop :=
  ∀ n, P3805464410299744197.a n = A082097 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P3805464410299744197.correct : P3805464410299744197.Spec := by
  intro n
  simp only [A082097, Nat.add_sub_cancel, A082097.P3805464410299744197.a, A082097.P10250578790295888571.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A082097

/-! ## A082097.P8858972731409509774

`A334954(a(n-1))+n` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A082097.P8858972731409509774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  A334954 (a (n - 1)).toNat + (n : ℤ)

end

end A082097.P8858972731409509774

namespace A082097

/-- `A334954(a(n-1))+n` -/
def P8858972731409509774.Spec : Prop :=
  ∀ n, P8858972731409509774.a n = A082097 (n + 1)

end A082097

/-! ## A082097.P17073062755164833362

`A032741(a(n-1))+n+2` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A082097.P17073062755164833362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  A032741 (a (n - 1)).toNat + (n + 2 : ℤ)

end

end A082097.P17073062755164833362

namespace A082097

/-- `A032741(a(n-1))+n+2` -/
def P17073062755164833362.Spec : Prop :=
  ∀ n, P17073062755164833362.a n = A082097 (n + 1)

end A082097

/-! ## A082097.P3056903592304108212

`A134226(A184389(a(n-1)))+n+1` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A082097.P3056903592304108212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  A134226 (A184389 (a (n - 1)).toNat).toNat + (n + 1 : ℤ)

end

end A082097.P3056903592304108212

namespace A082097

/-- `A134226(A184389(a(n-1)))+n+1` -/
def P3056903592304108212.Spec : Prop :=
  ∀ n, P3056903592304108212.a n = A082097 (n + 1)

end A082097

/-! ## A082097.P18221027831898284385

`A046951(a(n-1)²)+n+1` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A082097.P18221027831898284385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  A046951 (a (n - 1) ^ 2).toNat + (n + 1 : ℤ)

end

end A082097.P18221027831898284385

namespace A082097

/-- `A046951(a(n-1)²)+n+1` -/
def P18221027831898284385.Spec : Prop :=
  ∀ n, P18221027831898284385.a n = A082097 (n + 1)

end A082097

/-! ## A082097.P9494492984115944116

`A322483(a(n-1)²)+n+1` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A082097.P9494492984115944116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  A322483 (a (n - 1) ^ 2).toNat + (n + 1 : ℤ)

end

end A082097.P9494492984115944116

namespace A082097

/-- `A322483(a(n-1)²)+n+1` -/
def P9494492984115944116.Spec : Prop :=
  ∀ n, P9494492984115944116.a n = A082097 (n + 1)

end A082097

