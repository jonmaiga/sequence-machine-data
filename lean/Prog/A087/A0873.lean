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
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C036
import Seq.B000.C039
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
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
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B005.C000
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A087301: a(n) = n!*Sum_{i=1..n-1} (-1)^(i+1)/i.

The programs for A087301, there is no canonical definition to state claims against.
-/

/-! ## A087301.P17461863036828438140

`(n+2)*∑{#}[n, (-1)^#*(n+1)!/(#+1)]`
-/

namespace A087301.P17461863036828438140
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) * (∑ k ∈ Finset.range (f1 n + 1), ((-1) ^ k : ℚ) * ((Nat.factorial (n + 1) : ℚ) / (k + 1 : ℚ)))

end

end A087301.P17461863036828438140

/-! ## A087301.P2356733016162982617

`A073480(∑[1+n]+2)`
-/

namespace A087301.P2356733016162982617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073480 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A087301.P2356733016162982617

/-! ## A087301.P9394956092958645286

`A024167(1+n)*(n+2)`
-/

namespace A087301.P9394956092958645286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024167 (1 + n) * (n + 2 : ℤ)

end

end A087301.P9394956092958645286

/-! ## A087301.P541351346815986416

`(n+2)*A054651(∑[n+2]-1)`
-/

namespace A087301.P541351346815986416
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A054651 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A087301.P541351346815986416

/-! ## A087301.P1463410656875360648

`A142983(1+n)+A024168(n+2)`
-/

namespace A087301.P1463410656875360648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142983 (1 + n) + A024168 (n + 2)

end

end A087301.P1463410656875360648

/-! ## A087301.P8343571363823939057

`(n+2)*A190782(A000124(n+1))`
-/

namespace A087301.P8343571363823939057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A190782 (A000124 (n + 1)).toNat

end

end A087301.P8343571363823939057

/-! ## A087301.P2687265568456906248

`(n+2)*A025527(n+1)*A025530(n+1)`
-/

namespace A087301.P2687265568456906248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * (A025527 (n + 1) * A025530 (n + 1))

end

end A087301.P2687265568456906248

/-!
# A087302: Smallest nontrivial multiple of n whose digit sum is a multiple of digit sum of n. By nontrivial one means a(n) is not equal to n or (10^k)*n or a concatenation of n with itself.

The programs for A087302, there is no canonical definition to state claims against.
-/

/-! ## A087302.P5908287044065491884

`lcm(2*(n+1), ∏{e}[(2*n+1)!, #])`
-/

namespace A087302.P5908287044065491884
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (2 * (n + 1)) (∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)

end

end A087302.P5908287044065491884

/-!
# A087305: Smallest n-digit non-palindromic number such that it and its digit reversal have the same prime signature.

The programs for A087305, there is no canonical definition to state claims against.
-/

/-! ## A087305.P10577952807127313565

`A078397(n+1)+A078378(A128597(n))`
-/

namespace A087305.P10577952807127313565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078397 (n + 1) + A078378 (A128597 n).toNat

end

end A087305.P10577952807127313565

/-!
# A087306: a(n) is the start of the first arithmetic progression with common difference n of n numbers with the same prime signature.

The programs for A087306, there is no canonical definition to state claims against.
-/

/-! ## A087306.P16099462099558962282

`A087307(∑[n]+1)`
-/

namespace A087306.P16099462099558962282
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087307 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A087306.P16099462099558962282

/-!
# A087307: Triangle read by rows: n-th row is the first arithmetic progression with common difference n of n numbers with the same prime signature.

The programs for A087307, there is no canonical definition to state claims against.
-/

/-! ## A087307.P15141596438292540444

`eq[A000032(A319410(n)), A051173(n+1)]`
-/

namespace A087307.P15141596438292540444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (A319410 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051173 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A087307.P15141596438292540444

/-! ## A087307.P7143377321607605298

`eq[A000032(A319410(n)), A127446(n+1)]`
-/

namespace A087307.P7143377321607605298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (A319410 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127446 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A087307.P7143377321607605298

/-!
# A087308: Initial terms associated with the arithmetic progressions in A086786.

The programs for A087308, there is no canonical definition to state claims against.
-/

/-! ## A087308.P1934325353069404318

`A086786(∑[n]+1)`
-/

namespace A087308.P1934325353069404318
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086786 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A087308.P1934325353069404318

/-!
# A087309: Least number that ends an arithmetic progression of n numbers with the same prime signature.

The programs for A087309, there is no canonical definition to state claims against.
-/

/-! ## A087309.P14740364913198609128

`A086786(∑[1+n])`
-/

namespace A087309.P14740364913198609128
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086786 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A087309.P14740364913198609128

/-! ## A087309.P11008294468771371337

`record[A086786(A133825(n))]`
-/

namespace A087309.P11008294468771371337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086786 (A133825 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087309.P11008294468771371337

/-! ## A087309.P10904118659556904114

`record[A086786(abs(A122432(n)))]`
-/

namespace A087309.P10904118659556904114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086786 |A122432 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087309.P10904118659556904114

/-! ## A087309.P2027064365695345246

`record[A086786(A038722(n+1))]`
-/

namespace A087309.P2027064365695345246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086786 (A038722 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087309.P2027064365695345246

/-! ## A087309.P8560012740404671883

`record[A086786(n+1)/A225118(n)]`
-/

namespace A087309.P8560012740404671883
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A086786 (n + 1) : ℚ) / (A225118 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087309.P8560012740404671883

/-!
# A087310: Common differences of arithmetic progressions in A086786.

The programs for A087310, there is no canonical definition to state claims against.
-/

/-! ## A087310.P15086352419165293055

`(A087309(n+2)-A087308(n+2))/(n+1)`
-/

namespace A087310.P15086352419165293055
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087309 (n + 2) - A087308 (n + 2) : ℚ) / (n + 1 : ℚ)

end

end A087310.P15086352419165293055

/-! ## A087310.P945941172541225435

`A086786(C(n+2, 2)+2)-A086786(C(n+2, 2)+1)`
-/

namespace A087310.P945941172541225435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086786 (Nat.choose (n + 2) 2 + 2) - A086786 (Nat.choose (n + 2) 2 + 1)

end

end A087310.P945941172541225435

/-! ## A087310.P4122137027239313792

`A376115(A087309(n+2))`
-/

namespace A087310.P4122137027239313792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376115 (A087309 (n + 2)).toNat

end

end A087310.P4122137027239313792

/-!
# A087311: a(1) = 2; for n>1, a(n) = smallest number == 1 (mod a(n-1)) with a prime signature of n.

The programs for A087311, there is no canonical definition to state claims against.
-/

/-! ## A087311.P14459357078033261876

`A114811(A114803(n)²)+A114789(n+1)`
-/

namespace A087311.P14459357078033261876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114811 (A114803 n ^ 2).toNat + A114789 (n + 1)

end

end A087311.P14459357078033261876

/-! ## A087311.P15708784874881525945

`A114789(n+1)+A014328(A090992(n+1))`
-/

namespace A087311.P15708784874881525945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114789 (n + 1) + A014328 (A090992 (n + 1)).toNat

end

end A087311.P15708784874881525945

/-! ## A087311.P5270679598043260635

`A114789(n+1)+A136572(A113884(n))*A136572(n)`
-/

namespace A087311.P5270679598043260635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114789 (n + 1) + A136572 (A113884 n).toNat * A136572 n

end

end A087311.P5270679598043260635

/-! ## A087311.P8900364685557084524

`A114789(n+1)+A063524(3^n-n)`
-/

namespace A087311.P8900364685557084524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114789 (n + 1) + A063524 (3 ^ n - n)

end

end A087311.P8900364685557084524

/-! ## A087311.P9896340030309910397

`A136572(A113884(n+1))+A114789(n+1)`
-/

namespace A087311.P9896340030309910397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136572 (A113884 (n + 1)).toNat + A114789 (n + 1)

end

end A087311.P9896340030309910397

/-!
# A087312: a(1) = 1; for n > 1, a(n) is the smallest number == -1 (mod a(n-1)), greater than n, with the same prime signature as n.

The programs for A087312, there is no canonical definition to state claims against.
-/

/-! ## A087312.P17828075446379330069

`a(n-1)*A327536(a(n-1))-1` with `a(0)=1, a(1)=3`
-/

namespace A087312.P17828075446379330069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) * A327536 (a (n - 1)).toNat - 1

end

end A087312.P17828075446379330069

/-! ## A087312.P8606029100808613202

`record[A277227(A360592(n))]`
-/

namespace A087312.P8606029100808613202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277227 (A360592 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087312.P8606029100808613202

/-! ## A087312.P3668297464587105694

`A356935(A065653(n)+1)`
-/

namespace A087312.P3668297464587105694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356935 (A065653 n + 1).toNat

end

end A087312.P3668297464587105694

/-!
# A087314: a(n) = (1/n) * Sum_{k = 0..n} n^binomial(n,k).

The programs for A087314, the canonical program `A087314.P16683893917242252058` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087314 has offset 1).

The definition of A087314 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A087314.P16683893917242252058

`1/(n+1)*∑{#}[n+1, (n+1)^C(n+1, #)]`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087314

/-- `1/(n+1)*∑{#}[n+1, (n+1)^C(n+1, #)]` -/
def P16683893917242252058.Spec : Prop :=
  ∀ n, P16683893917242252058.a n = (A087314 (n + 1) : ℚ)

end A087314

/-!
# A087315: a(n) = Product_{k=1..n} prime(k)^prime(n-k+1).

The programs for A087315, there is no canonical definition to state claims against.
-/

/-! ## A087315.P14736658337899954909

`A002110(n)*A061149(n)`
-/

namespace A087315.P14736658337899954909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 n * A061149 n

end

end A087315.P14736658337899954909

/-! ## A087315.P999473868211355521

`A131690(n+2)/A008578(n+2)`
-/

namespace A087315.P999473868211355521
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A131690 (n + 2) : ℚ) / (A008578 (n + 2) : ℚ)

end

end A087315.P999473868211355521

/-! ## A087315.P15050929878966829912

`A131690(n+2)/p?[A131717(n+1)]`
-/

namespace A087315.P15050929878966829912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131717 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A131690 (n + 2) : ℚ) / (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ)

end

end A087315.P15050929878966829912

/-!
# A087316: a(n) = Sum_{k=1..n} prime(k)^prime(n-k+1).

The programs for A087316, the canonical program `A087316.P17683550684038662956` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087316 has offset 1).

The definition of A087316 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A087316.anchor (n : ℕ) : (A087316 (n + 1) : ℚ) = ∑ k ∈ Finset.range (n + 1), (A000040 (k + 1) : ℚ) ^ (A000040 (n + 1 - k) : ℤ)` in `Proof.A087.A087316`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087316.P17683550684038662956

`∑{#}[n, A000040(#+1)^A000040(n+1-#)]`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A087316

/-- `∑{#}[n, A000040(#+1)^A000040(n+1-#)]` -/
def P17683550684038662956.Spec : Prop :=
  ∀ n, P17683550684038662956.a n = (A087316 (n + 1) : ℚ)

end A087316

/-! ## A087316.P13750069882268631977

`∑{#}[n, A000040(#+1)^A000040(n+1-(#+1)+1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A087316.P13750069882268631977
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (A000040 (k + 1) : ℚ) ^ (A000040 ((n + 1 : ℤ) - (k + 1 : ℤ) + 1).toNat : ℤ)

end

end A087316.P13750069882268631977

namespace A087316

/-- `∑{#}[n, A000040(#+1)^A000040(n+1-(#+1)+1)]` -/
def P13750069882268631977.Spec : Prop :=
  ∀ n, P13750069882268631977.a n = (A087316 (n + 1) : ℚ)

end A087316

/-!
# A087318: Smallest number of the form n^k + 1 with the prime signature of n, or 0 if no such number exists.

The programs for A087318, there is no canonical definition to state claims against.
-/

/-! ## A087318.P15184828936766063390

`A087319(A193551(n+1))`
-/

namespace A087318.P15184828936766063390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087319 (A193551 (n + 1)).toNat

end

end A087318.P15184828936766063390

/-! ## A087318.P18381818598184377341

`A087319(A100793(n))`
-/

namespace A087318.P18381818598184377341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087319 (A100793 n).toNat

end

end A087318.P18381818598184377341

/-!
# A087320: Smallest perfect power (at least a square) that is a multiple of n.

The programs for A087320, there is no canonical definition to state claims against.
-/

/-! ## A087320.P11224315953674776343

`(n+1)*A160400(n+1)`
-/

namespace A087320.P11224315953674776343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A160400 (n + 1)

end

end A087320.P11224315953674776343

/-! ## A087320.P16383071399561114580

`runs[A136291(2*n+3)]*A197863(n+1)`
-/

namespace A087320.P16383071399561114580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136291 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℤ) * A197863 (n + 1)

end

end A087320.P16383071399561114580

/-! ## A087320.P7186382786451582027

`A197863(n+1)*A257024(A309397(n+2))`
-/

namespace A087320.P7186382786451582027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197863 (n + 1) * A257024 (A309397 (n + 2)).toNat

end

end A087320.P7186382786451582027

/-! ## A087320.P17734463945886833630

`(n+1)*∏{p}[n+1, lcm(n+1, #²)/(n+1)]*A345932(A222345(n+4))`
-/

namespace A087320.P17734463945886833630
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.lcm (n + 1) (p ^ 2) : ℚ) / (n + 1 : ℚ)) * (A345932 (A222345 (n + 4)).toNat : ℚ))

end

end A087320.P17734463945886833630

/-! ## A087320.P16699184545383690583

`A197863((n+1)*A304328(A197863(n+1)))`
-/

namespace A087320.P16699184545383690583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197863 ((n + 1 : ℤ) * A304328 (A197863 (n + 1)).toNat).toNat

end

end A087320.P16699184545383690583

/-!
# A087321: Smallest multiple of n which is a perfect power (at least a square) of a squarefree number.

The programs for A087321, the canonical program `A087321.P5623581504161794443` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087321 has offset 1).

The definition of A087321 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051903, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A087321.P5623581504161794443

`A007947(n+1)^max(A051903(n+1), 2)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A087321

/-- `A007947(n+1)^max(A051903(n+1), 2)` -/
def P5623581504161794443.Spec : Prop :=
  ∀ n, P5623581504161794443.a n = (A087321 (n + 1) : ℚ)

end A087321

/-! ## A087321.P1063283957291728131

`lcm(∏{p}[1+n, -#]², A066638(n+1))`
-/

namespace A087321.P1063283957291728131
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((∏ p ∈ Nat.primeFactors (f1 n), (-(p : ℤ))) ^ 2) (A066638 (n + 1))

end

end A087321.P1063283957291728131

namespace A087321

/-- `lcm(∏{p}[1+n, -#]², A066638(n+1))` -/
def P1063283957291728131.Spec : Prop :=
  ∀ n, (P1063283957291728131.a n : ℤ) = A087321 (n + 1)

end A087321

/-! ## A087321.P5700704739728648501

`A066638(n+1)*A385212(n+1)`
-/

namespace A087321.P5700704739728648501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066638 (n + 1) * A385212 (n + 1)

end

end A087321.P5700704739728648501

namespace A087321

/-- `A066638(n+1)*A385212(n+1)` -/
def P5700704739728648501.Spec : Prop :=
  ∀ n, P5700704739728648501.a n = A087321 (n + 1)

end A087321

/-! ## A087321.P1047644682119853361

`lcm(A048798(n+1), A066638(n+1))`
-/

namespace A087321.P1047644682119853361
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A048798 (n + 1)) (A066638 (n + 1))

end

end A087321.P1047644682119853361

namespace A087321

/-- `lcm(A048798(n+1), A066638(n+1))` -/
def P1047644682119853361.Spec : Prop :=
  ∀ n, (P1047644682119853361.a n : ℤ) = A087321 (n + 1)

end A087321

/-! ## A087321.P9502675960256040764

`max(A066638(n+1), A087320(n+1))`
-/

namespace A087321.P9502675960256040764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A066638 (n + 1)) (A087320 (n + 1))

end

end A087321.P9502675960256040764

namespace A087321

/-- `max(A066638(n+1), A087320(n+1))` -/
def P9502675960256040764.Spec : Prop :=
  ∀ n, P9502675960256040764.a n = A087321 (n + 1)

end A087321

/-! ## A087321.P11386068069105173461

`max(A066638(n+1), A197863(n+1))`
-/

namespace A087321.P11386068069105173461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A066638 (n + 1)) (A197863 (n + 1))

end

end A087321.P11386068069105173461

namespace A087321

/-- `max(A066638(n+1), A197863(n+1))` -/
def P11386068069105173461.Spec : Prop :=
  ∀ n, P11386068069105173461.a n = A087321 (n + 1)

end A087321

/-! ## A087321.P2378832688244847226

`A066638(n+1)^A028920(A050377(n+1))`
-/

namespace A087321.P2378832688244847226
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066638 (n + 1) : ℚ) ^ (A028920 (A050377 (n + 1)).toNat : ℤ)

end

end A087321.P2378832688244847226

namespace A087321

/-- `A066638(n+1)^A028920(A050377(n+1))` -/
def P2378832688244847226.Spec : Prop :=
  ∀ n, P2378832688244847226.a n = (A087321 (n + 1) : ℚ)

end A087321

/-! ## A087321.P3696236860814936249

`A007947(n+1)^(A051903(n+1)+A008966(n+1))`
-/

namespace A087321.P3696236860814936249
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007947 (n + 1) : ℚ) ^ (A051903 (n + 1) + A008966 (n + 1) : ℤ)

end

end A087321.P3696236860814936249

namespace A087321

/-- `A007947(n+1)^(A051903(n+1)+A008966(n+1))` -/
def P3696236860814936249.Spec : Prop :=
  ∀ n, P3696236860814936249.a n = (A087321 (n + 1) : ℚ)

end A087321

/-! ## A087321.P7062082602833983579

`A066638(n+1)^A014963(A005843(A324910(n+1)))`
-/

namespace A087321.P7062082602833983579
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066638 (n + 1) : ℚ) ^ (A014963 (A005843 (A324910 (n + 1)).toNat).toNat : ℤ)

end

end A087321.P7062082602833983579

namespace A087321

/-- `A066638(n+1)^A014963(A005843(A324910(n+1)))` -/
def P7062082602833983579.Spec : Prop :=
  ∀ n, P7062082602833983579.a n = (A087321 (n + 1) : ℚ)

end A087321

/-! ## A087321.P10731642838182151239

`A064549(A007947(n+1)^A190867(n+1))`
-/

namespace A087321.P10731642838182151239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064549 (SequenceMachineLib.roundAway ((A007947 (n + 1) : ℚ) ^ (A190867 (n + 1) : ℤ))).toNat

end

end A087321.P10731642838182151239

namespace A087321

/-- `A064549(A007947(n+1)^A190867(n+1))` -/
def P10731642838182151239.Spec : Prop :=
  ∀ n, P10731642838182151239.a n = A087321 (n + 1)

end A087321

/-! ## A087321.P13822861740985884376

`A066638(A197863(n+1))`
-/

namespace A087321.P13822861740985884376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066638 (A197863 (n + 1)).toNat

end

end A087321.P13822861740985884376

namespace A087321

/-- `A066638(A197863(n+1))` -/
def P13822861740985884376.Spec : Prop :=
  ∀ n, P13822861740985884376.a n = A087321 (n + 1)

end A087321

/-!
# A087322: Triangle T read by rows: T(n, 1) = 2*n + 1. For 1 < k <= n, T(n, k) = 2*T(n,k-1) + 1.

The programs for A087322, the canonical program `A087322.P614456365987766590` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087322 has offset 1).

The definition of A087322 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A087322.P614456365987766590

`(row(n)+2)*2^(col(n)+1)-1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087322

/-- `(row(n)+2)*2^(col(n)+1)-1` -/
def P614456365987766590.Spec : Prop :=
  ∀ n, P614456365987766590.a n = A087322 (n + 1)

theorem P614456365987766590.correct : P614456365987766590.Spec := by
  intro n
  simp only [A087322, Nat.add_sub_cancel]

end A087322

/-! ## A087322.P10875284008269726407

`A153893(col(n))+A118413(n+1)`
-/

namespace A087322.P10875284008269726407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153893 (SequenceMachineLib.triCol n) + A118413 (n + 1)

end

end A087322.P10875284008269726407

namespace A087322

/-- `A153893(col(n))+A118413(n+1)` -/
def P10875284008269726407.Spec : Prop :=
  ∀ n, P10875284008269726407.a n = A087322 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10875284008269726407.correct : P10875284008269726407.Spec := by
  intro n
  simp only [A087322, Nat.add_sub_cancel, A087322.P10875284008269726407.a, A087322.P614456365987766590.a, A118413, A118413.P5278517520903194411.a, A153893, A153893.P14487975062432883580.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A087322

/-! ## A087322.P5940467379138009822

`A003057(n+2)*2*A059268(n)-1`
-/

namespace A087322.P5940467379138009822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003057 (n + 2) * (2 * A059268 n) - 1

end

end A087322.P5940467379138009822

namespace A087322

/-- `A003057(n+2)*2*A059268(n)-1` -/
def P5940467379138009822.Spec : Prop :=
  ∀ n, P5940467379138009822.a n = A087322 (n + 1)

end A087322

/-! ## A087322.P11176278923496440398

`A153893(A002262(n))+A118413(n+1)`
-/

namespace A087322.P11176278923496440398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153893 (A002262 n).toNat + A118413 (n + 1)

end

end A087322.P11176278923496440398

namespace A087322

/-- `A153893(A002262(n))+A118413(n+1)` -/
def P11176278923496440398.Spec : Prop :=
  ∀ n, P11176278923496440398.a n = A087322 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11176278923496440398.correct : P11176278923496440398.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087322] [A087322.P11176278923496440398.a, A087322.P614456365987766590.a] [A002262, A002262.P17823619022233514403.a, A118413, A118413.P5278517520903194411.a, A153893, A153893.P14487975062432883580.a]

end A087322

/-! ## A087322.P12263627331449148707

`floor(A087323(A002024(n+1))/A130321(n))`
-/

namespace A087322.P12263627331449148707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A087323 (A002024 (n + 1)).toNat : ℚ) / (A130321 n : ℚ)⌋

end

end A087322.P12263627331449148707

namespace A087322

/-- `floor(A087323(A002024(n+1))/A130321(n))` -/
def P12263627331449148707.Spec : Prop :=
  ∀ n, P12263627331449148707.a n = A087322 (n + 1)

end A087322

/-! ## A087322.P16029441343846369116

`A118413(n+1)+A055010(A002260(n+1))`
-/

namespace A087322.P16029441343846369116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118413 (n + 1) + A055010 (A002260 (n + 1)).toNat

end

end A087322.P16029441343846369116

namespace A087322

/-- `A118413(n+1)+A055010(A002260(n+1))` -/
def P16029441343846369116.Spec : Prop :=
  ∀ n, P16029441343846369116.a n = A087322 (n + 1)

end A087322

/-! ## A087322.P7888740675206488711

`A003057(n+2)*A060546(A158405(n+1))-1`
-/

namespace A087322.P7888740675206488711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003057 (n + 2) * A060546 (A158405 (n + 1)).toNat - 1

end

end A087322.P7888740675206488711

namespace A087322

/-- `A003057(n+2)*A060546(A158405(n+1))-1` -/
def P7888740675206488711.Spec : Prop :=
  ∀ n, P7888740675206488711.a n = A087322 (n + 1)

end A087322

/-! ## A087322.P4904971507958996001

`A003057(n+2)*A005843(A059268(n))-1`
-/

namespace A087322.P4904971507958996001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003057 (n + 2) * A005843 (A059268 n).toNat - 1

end

end A087322.P4904971507958996001

namespace A087322

/-- `A003057(n+2)*A005843(A059268(n))-1` -/
def P4904971507958996001.Spec : Prop :=
  ∀ n, P4904971507958996001.a n = A087322 (n + 1)

end A087322

/-! ## A087322.P2061824334313990879

`A000005(A140513(n))*A005843(A059268(n))-1`
-/

namespace A087322.P2061824334313990879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A140513 n).toNat * A005843 (A059268 n).toNat - 1

end

end A087322.P2061824334313990879

namespace A087322

/-- `A000005(A140513(n))*A005843(A059268(n))-1` -/
def P2061824334313990879.Spec : Prop :=
  ∀ n, P2061824334313990879.a n = A087322 (n + 1)

end A087322

/-! ## A087322.P4178183659456343127

`A004273((comp[∑[n]]-n)*A059268(n))`
-/

namespace A087322.P4178183659456343127
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)) * A059268 n).toNat

end

end A087322.P4178183659456343127

namespace A087322

/-- `A004273((comp[∑[n]]-n)*A059268(n))` -/
def P4178183659456343127.Spec : Prop :=
  ∀ n, P4178183659456343127.a n = A087322 (n + 1)

end A087322

/-!
# A087323: a(n) = (n+1) * 2^n - 1.

The programs for A087323, the canonical program `A087323.P14968093904984587548` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087323 has offset 0).

The definition of A087323 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*2^n-1` (program `A087323.P14968093904984587548`, by `A087323.P14968093904984587548.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087323.P14968093904984587548

`(n+1)*2^n-1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087323

/-- `(n+1)*2^n-1` -/
def P14968093904984587548.Spec : Prop :=
  ∀ n, P14968093904984587548.a n = A087323 n

theorem P14968093904984587548.correct : P14968093904984587548.Spec := by
  intro n
  simp only [A087323]

end A087323

/-! ## A087323.P9823860260876056376

`ogf((3x-4x^2)/(1-5x+8x^2-4x^3))`
-/

namespace A087323.P9823860260876056376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, -4] [1, -5, 8, -4] n

end

end A087323.P9823860260876056376

namespace A087323

/-- `ogf((3x-4x^2)/(1-5x+8x^2-4x^3))` -/
def P9823860260876056376.Spec : Prop :=
  ∀ n, P9823860260876056376.a n = A087323 n

/-- Found by the tactic `generating_function`. -/
theorem P9823860260876056376.correct : P9823860260876056376.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A087323, Nat.add_sub_cancel, A087323.P9823860260876056376.a, A087323.P14968093904984587548.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A087323

/-! ## A087323.P576415652148327823

`5*a(n-1)-8*a(n-2)+4*a(n-3)` with `a(0)=0, a(1)=3, a(2)=11`
-/

namespace A087323.P576415652148327823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3, 11] fun n a =>
  5 * a (n - 1) - 8 * a (n - 2) + 4 * a (n - 3)

end

end A087323.P576415652148327823

namespace A087323

/-- `5*a(n-1)-8*a(n-2)+4*a(n-3)` -/
def P576415652148327823.Spec : Prop :=
  ∀ n, P576415652148327823.a n = A087323 n

/-- Found by the tactic `recursion_induction`. -/
theorem P576415652148327823.correct : P576415652148327823.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A087323, Nat.add_sub_cancel, A087323.P576415652148327823.a, A087323.P14968093904984587548.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A087323, Nat.add_sub_cancel, A087323.P576415652148327823.a, A087323.P14968093904984587548.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A087323

/-! ## A087323.P4165326538665848145

`∑{#}[n, 2^n-C(#, n)]`
-/

namespace A087323.P4165326538665848145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((2 ^ n : ℤ) - (Nat.choose k n : ℤ))

end

end A087323.P4165326538665848145

namespace A087323

/-- `∑{#}[n, 2^n-C(#, n)]` -/
def P4165326538665848145.Spec : Prop :=
  ∀ n, P4165326538665848145.a n = A087323 n

end A087323

/-! ## A087323.P11765455087499808711

`xor(2^n*xor(n, -1), -1)`
-/

namespace A087323.P11765455087499808711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((2 ^ n : ℤ) * Int.xor (n : ℤ) (-1)) (-1)

end

end A087323.P11765455087499808711

namespace A087323

/-- `xor(2^n*xor(n, -1), -1)` -/
def P11765455087499808711.Spec : Prop :=
  ∀ n, P11765455087499808711.a n = A087323 n

end A087323

/-! ## A087323.P6765009596992588148

`∑[ogf((3x-4x^2)/(1-4x+4x^2))]`
-/

namespace A087323.P6765009596992588148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, -4] [1, -4, 4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087323.P6765009596992588148

namespace A087323

/-- `∑[ogf((3x-4x^2)/(1-4x+4x^2))]` -/
def P6765009596992588148.Spec : Prop :=
  ∀ n, P6765009596992588148.a n = A087323 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6765009596992588148.correct : P6765009596992588148.Spec := by
  sequence_tactic Tactics.keepers_merged [A087323] [A087323.P6765009596992588148.f1, A087323.P6765009596992588148.a, A087323.P14968093904984587548.a] []

end A087323

/-! ## A087323.P12392889180736472087

`∑{#}[n-1, 2^#+2^n]`
-/

namespace A087323.P12392889180736472087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (2 ^ k + 2 ^ n)

end

end A087323.P12392889180736472087

namespace A087323

/-- `∑{#}[n-1, 2^#+2^n]` -/
def P12392889180736472087.Spec : Prop :=
  ∀ n, (P12392889180736472087.a n : ℤ) = A087323 n

end A087323

/-! ## A087323.P16886499923963303363

`∑[(n+2)*Δ[2*a(n-1)]]` with `a(0)=1, a(1)=1`
-/

namespace A087323.P16886499923963303363
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f2 =>
  2 * f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087323.P16886499923963303363

namespace A087323

/-- `∑[(n+2)*Δ[2*a(n-1)]]` -/
def P16886499923963303363.Spec : Prop :=
  ∀ n, P16886499923963303363.a n = A087323 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16886499923963303363.correct : P16886499923963303363.Spec := by
  sequence_tactic Tactics.keepers_merged [A087323] [A087323.P16886499923963303363.f2, A087323.P16886499923963303363.f1, A087323.P16886499923963303363.a, A087323.P14968093904984587548.a] []

end A087323

/-! ## A087323.P14324961988245847840

`4*(a(n-1)-a(n-2))-1` with `a(0)=0, a(1)=3`
-/

namespace A087323.P14324961988245847840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n a =>
  4 * (a (n - 1) - a (n - 2)) - 1

end

end A087323.P14324961988245847840

namespace A087323

/-- `4*(a(n-1)-a(n-2))-1` -/
def P14324961988245847840.Spec : Prop :=
  ∀ n, P14324961988245847840.a n = A087323 n

/-- Found by the tactic `recursion_induction`. -/
theorem P14324961988245847840.correct : P14324961988245847840.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A087323, Nat.add_sub_cancel, A087323.P14324961988245847840.a, A087323.P14968093904984587548.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A087323, Nat.add_sub_cancel, A087323.P14324961988245847840.a, A087323.P14968093904984587548.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A087323

/-! ## A087323.P7399700418776236403

`∑[A132750(n)-1]`
-/

namespace A087323.P7399700418776236403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132750 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087323.P7399700418776236403

namespace A087323

/-- `∑[A132750(n)-1]` -/
def P7399700418776236403.Spec : Prop :=
  ∀ n, P7399700418776236403.a n = A087323 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7399700418776236403.correct : P7399700418776236403.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087323] [A087323.P7399700418776236403.f1, A087323.P7399700418776236403.a, A087323.P14968093904984587548.a] [A132750, A132750.P10656850674830085946.a]

end A087323

/-! ## A087323.P9094556942508891777

`record[A097067(n)-1]`
-/

namespace A087323.P9094556942508891777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097067 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087323.P9094556942508891777

namespace A087323

/-- `record[A097067(n)-1]` -/
def P9094556942508891777.Spec : Prop :=
  ∀ n, P9094556942508891777.a n = A087323 n

end A087323

/-! ## A087323.P8940505495951139861

`xor(1, A058966(n+3))`
-/

namespace A087323.P8940505495951139861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A058966 (n + 3))

end

end A087323.P8940505495951139861

namespace A087323

/-- `xor(1, A058966(n+3))` -/
def P8940505495951139861.Spec : Prop :=
  ∀ n, P8940505495951139861.a n = A087323 n

end A087323

/-! ## A087323.P5569856385123842663

`record[A329033(n+2)-1]`
-/

namespace A087323.P5569856385123842663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329033 (n + 2) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087323.P5569856385123842663

namespace A087323

/-- `record[A329033(n+2)-1]` -/
def P5569856385123842663.Spec : Prop :=
  ∀ n, P5569856385123842663.a n = A087323 n

end A087323

/-! ## A087323.P14303964430667423273

`∑[(n+2)*A131577(n)]`
-/

namespace A087323.P14303964430667423273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A131577 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087323.P14303964430667423273

namespace A087323

/-- `∑[(n+2)*A131577(n)]` -/
def P14303964430667423273.Spec : Prop :=
  ∀ n, P14303964430667423273.a n = A087323 n

end A087323

/-! ## A087323.P14029429547071899808

`a(n-1)+A001792(n)` with `a(0)=0`
-/

namespace A087323.P14029429547071899808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + A001792 n

end

end A087323.P14029429547071899808

namespace A087323

/-- `a(n-1)+A001792(n)` -/
def P14029429547071899808.Spec : Prop :=
  ∀ n, P14029429547071899808.a n = A087323 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14029429547071899808.correct : P14029429547071899808.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087323] [A087323.P14029429547071899808.a, A087323.P14968093904984587548.a] [A001792, A001792.P8277491211121309808.a]

end A087323

/-! ## A087323.P1196080192066556057

`∑[(n+2)*A034008(n+1)]`
-/

namespace A087323.P1196080192066556057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A034008 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087323.P1196080192066556057

namespace A087323

/-- `∑[(n+2)*A034008(n+1)]` -/
def P1196080192066556057.Spec : Prop :=
  ∀ n, P1196080192066556057.a n = A087323 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1196080192066556057.correct : P1196080192066556057.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087323] [A087323.P1196080192066556057.f1, A087323.P1196080192066556057.a, A087323.P14968093904984587548.a] [A034008, A034008.P3865077651518371232.a]

end A087323

/-! ## A087323.P5611872410626053785

`∑[(n+2)*A158780(2*n)]`
-/

namespace A087323.P5611872410626053785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A158780 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087323.P5611872410626053785

namespace A087323

/-- `∑[(n+2)*A158780(2*n)]` -/
def P5611872410626053785.Spec : Prop :=
  ∀ n, P5611872410626053785.a n = A087323 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5611872410626053785.correct : P5611872410626053785.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087323] [A087323.P5611872410626053785.f1, A087323.P5611872410626053785.a, A087323.P14968093904984587548.a] [A158780, A158780.P14805444417345533651.a]

end A087323

/-! ## A087323.P10267288606906187814

`xor(A000225(n), A036289(n))`
-/

namespace A087323.P10267288606906187814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000225 n) (A036289 n)

end

end A087323.P10267288606906187814

namespace A087323

/-- `xor(A000225(n), A036289(n))` -/
def P10267288606906187814.Spec : Prop :=
  ∀ n, P10267288606906187814.a n = A087323 n

end A087323

/-! ## A087323.P13950408433210400628

`xor(A000295(n), A069229(n))`
-/

namespace A087323.P13950408433210400628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000295 n) (A069229 n)

end

end A087323.P13950408433210400628

namespace A087323

/-- `xor(A000295(n), A069229(n))` -/
def P13950408433210400628.Spec : Prop :=
  ∀ n, P13950408433210400628.a n = A087323 n

end A087323

/-! ## A087323.P12448620560731595388

`xor(A134401(n), A255047(n))`
-/

namespace A087323.P12448620560731595388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A134401 n) (A255047 n)

end

end A087323.P12448620560731595388

namespace A087323

/-- `xor(A134401(n), A255047(n))` -/
def P12448620560731595388.Spec : Prop :=
  ∀ n, P12448620560731595388.a n = A087323 n

end A087323

/-!
# A087324: Numbers n such that n and its 9's complement both have the same prime signature.

The programs for A087324, there is no canonical definition to state claims against.
-/

/-! ## A087324.P10706639013244207972

`eq[A104725(A061601(n)), A104725(n)]`
-/

namespace A087324.P10706639013244207972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104725 (A061601 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104725 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A087324.P10706639013244207972

/-! ## A087324.P4550384712010463071

`eq[A211437(A061601(n)), A211437(n)]`
-/

namespace A087324.P4550384712010463071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211437 (A061601 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211437 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A087324.P4550384712010463071

/-!
# A087325: Numbers k such that k and its 10's complement both have the same prime signature.

The programs for A087325, the canonical program `A087325.P5441634123151142221` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087325 has offset 1).

The definition of A087325 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2359 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A087325.P14251649929721310777

`eq[A002033(A061601(n)), A074206(n)]`
-/

namespace A087325.P14251649929721310777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002033 (A061601 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074206 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A087325.P14251649929721310777

namespace A087325

/-- `eq[A002033(A061601(n)), A074206(n)]` -/
def P14251649929721310777.Spec : Prop :=
  ∀ n, (P14251649929721310777.a n : ℤ) = A087325 (n + 1)

end A087325

/-! ## A087325.P18405170506224671236

`eq[A074206(A061601(n)+1), A074206(n)]`
-/

namespace A087325.P18405170506224671236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074206 (A061601 n + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074206 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A087325.P18405170506224671236

namespace A087325

/-- `eq[A074206(A061601(n)+1), A074206(n)]` -/
def P18405170506224671236.Spec : Prop :=
  ∀ n, (P18405170506224671236.a n : ℤ) = A087325 (n + 1)

end A087325

/-! ## A087325.P8015027878490909355

`eq[A104725(A061601(n)+1), A104725(n)]`
-/

namespace A087325.P8015027878490909355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104725 (A061601 n + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104725 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A087325.P8015027878490909355

namespace A087325

/-- `eq[A104725(A061601(n)+1), A104725(n)]` -/
def P8015027878490909355.Spec : Prop :=
  ∀ n, (P8015027878490909355.a n : ℤ) = A087325 (n + 1)

end A087325

/-! ## A087325.P3683120287308778221

`eq[A002033(A061601(n+1)), A002033(n)]+1`
-/

namespace A087325.P3683120287308778221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002033 (A061601 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002033 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A087325.P3683120287308778221

namespace A087325

/-- `eq[A002033(A061601(n+1)), A002033(n)]+1` -/
def P3683120287308778221.Spec : Prop :=
  ∀ n, (P3683120287308778221.a n : ℤ) = A087325 (n + 1)

end A087325

/-! ## A087325.P5441634123151142221

`eq[A046523(A061601(n+1)+1), A046523(n+1)]+1`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A087325

/-- `eq[A046523(A061601(n+1)+1), A046523(n+1)]+1` -/
def P5441634123151142221.Spec : Prop :=
  ∀ n, (P5441634123151142221.a n : ℤ) = A087325 (n + 1)

theorem P5441634123151142221.correct : P5441634123151142221.Spec := by
  intro n
  simp only [A087325, Nat.add_sub_cancel]

end A087325

/-! ## A087325.P922682676817335169

`eq[A097272(A061601(n+1)+1), A097272(n+1)]+1`
-/

namespace A087325.P922682676817335169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097272 (A061601 (n + 1) + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097272 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A087325.P922682676817335169

namespace A087325

/-- `eq[A097272(A061601(n+1)+1), A097272(n+1)]+1` -/
def P922682676817335169.Spec : Prop :=
  ∀ n, (P922682676817335169.a n : ℤ) = A087325 (n + 1)

end A087325

/-!
# A087327: Independence numbers for KT_2 knight on triangular board.

The programs for A087327, the canonical program `A087327.P5731388795706403858` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087327 has offset 1).

The definition of A087327 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A087327.P1457533069059959031

`ogf((1+2x^2-2x^3+2x^5-x^6)/(1-2x+2x^3-x^4))`
-/

namespace A087327.P1457533069059959031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 2, -2, 0, 2, -1] [1, -2, 0, 2, -1] n

end

end A087327.P1457533069059959031

namespace A087327

/-- `ogf((1+2x^2-2x^3+2x^5-x^6)/(1-2x+2x^3-x^4))` -/
def P1457533069059959031.Spec : Prop :=
  ∀ n, P1457533069059959031.a n = A087327 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1457533069059959031.correct : P1457533069059959031.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A087327, Nat.add_sub_cancel, A087327.P1457533069059959031.a, A087327.P5731388795706403858.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A087327

/-! ## A087327.P5731388795706403858

`2*a(n-1)-2*a(n-3)+a(n-4)` with `a(0)=1, a(1)=2, a(2)=6, a(3)=8, a(4)=13, a(5)=18, a(6)=25`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087327

/-- `2*a(n-1)-2*a(n-3)+a(n-4)` -/
def P5731388795706403858.Spec : Prop :=
  ∀ n, P5731388795706403858.a n = A087327 (n + 1)

theorem P5731388795706403858.correct : P5731388795706403858.Spec := by
  intro n
  simp only [A087327, Nat.add_sub_cancel]

end A087327

/-! ## A087327.P12708413604562288631

`char[2]+∑[or(1, n)]`
-/

namespace A087327.P12708413604562288631
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = n then 1 else 0) + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A087327.P12708413604562288631

namespace A087327

/-- `char[2]+∑[or(1, n)]` -/
def P12708413604562288631.Spec : Prop :=
  ∀ n, (P12708413604562288631.a n : ℤ) = A087327 (n + 1)

end A087327

/-! ## A087327.P5612108366733583673

`ceil(char[2]+(n+1)²/2)`
-/

namespace A087327.P5612108366733583673
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℚ) + ((n + 1) ^ 2 : ℚ) / 2⌉

end

end A087327.P5612108366733583673

namespace A087327

/-- `ceil(char[2]+(n+1)²/2)` -/
def P5612108366733583673.Spec : Prop :=
  ∀ n, P5612108366733583673.a n = A087327 (n + 1)

end A087327

/-! ## A087327.P12912569118867519320

`char[2]+n+∑[and(n, -2)]+1`
-/

namespace A087327.P12912569118867519320
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-2)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((if ∃ j, f1 j = n then 1 else 0) + n : ℕ) : ℤ) + ∑ j ∈ Finset.range (n + 1), f2 j + 1

end

end A087327.P12912569118867519320

namespace A087327

/-- `char[2]+n+∑[and(n, -2)]+1` -/
def P12912569118867519320.Spec : Prop :=
  ∀ n, P12912569118867519320.a n = A087327 (n + 1)

end A087327

/-! ## A087327.P1137956347873074046

`∑[or(1, n)]+C(2, n)%(n+1)`
-/

namespace A087327.P1137956347873074046
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose 2 n % (n + 1)

end

end A087327.P1137956347873074046

namespace A087327

/-- `∑[or(1, n)]+C(2, n)%(n+1)` -/
def P1137956347873074046.Spec : Prop :=
  ∀ n, (P1137956347873074046.a n : ℤ) = A087327 (n + 1)

end A087327

/-! ## A087327.P5620799566230328462

`∑[a(n-2)+2]` with `a(0)=1, a(1)=1, a(2)=4, a(3)=2, a(4)=5, a(5)=5`
-/

namespace A087327.P5620799566230328462
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 4, 2, 5, 5] fun n f1 =>
  f1 (n - 2) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087327.P5620799566230328462

namespace A087327

/-- `∑[a(n-2)+2]` -/
def P5620799566230328462.Spec : Prop :=
  ∀ n, (P5620799566230328462.a n : ℤ) = A087327 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5620799566230328462.correct : P5620799566230328462.Spec := by
  sequence_tactic Tactics.keepers_merged [A087327] [A087327.P5620799566230328462.f1, A087327.P5620799566230328462.a, A087327.P5731388795706403858.a] []

end A087327

/-! ## A087327.P12498329154075946941

`floor((n+1)/(2/n-1/a(n-1)))` with `a(0)=1`
-/

namespace A087327.P12498329154075946941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(n + 1 : ℚ) / (2 / (n : ℚ) - 1 / (a (n - 1) : ℚ))⌋

end

end A087327.P12498329154075946941

namespace A087327

/-- `floor((n+1)/(2/n-1/a(n-1)))` -/
def P12498329154075946941.Spec : Prop :=
  ∀ n, P12498329154075946941.a n = A087327 (n + 1)

end A087327

/-! ## A087327.P5115139896663831412

`char[2]+∑[A109613(n)]`
-/

namespace A087327.P5115139896663831412
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A087327.P5115139896663831412

namespace A087327

/-- `char[2]+∑[A109613(n)]` -/
def P5115139896663831412.Spec : Prop :=
  ∀ n, P5115139896663831412.a n = A087327 (n + 1)

end A087327

/-! ## A087327.P16929597484529243438

`char[2]+A099392(n+1)+n`
-/

namespace A087327.P16929597484529243438
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (A099392 (n + 1) + (n : ℤ))

end

end A087327.P16929597484529243438

namespace A087327

/-- `char[2]+A099392(n+1)+n` -/
def P16929597484529243438.Spec : Prop :=
  ∀ n, P16929597484529243438.a n = A087327 (n + 1)

end A087327

/-! ## A087327.P8623956144389868814

`A342939(n+1)+A004526(n)`
-/

namespace A087327.P8623956144389868814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342939 (n + 1) + A004526 n

end

end A087327.P8623956144389868814

namespace A087327

/-- `A342939(n+1)+A004526(n)` -/
def P8623956144389868814.Spec : Prop :=
  ∀ n, P8623956144389868814.a n = A087327 (n + 1)

end A087327

/-! ## A087327.P3567960194480873374

`char[2]+A004526(n)+A000124(n)`
-/

namespace A087327.P3567960194480873374
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (A004526 n + A000124 n)

end

end A087327.P3567960194480873374

namespace A087327

/-- `char[2]+A004526(n)+A000124(n)` -/
def P3567960194480873374.Spec : Prop :=
  ∀ n, P3567960194480873374.a n = A087327 (n + 1)

end A087327

/-! ## A087327.P16212152425468866094

`char[2]+A008619(n)+A000217(n)`
-/

namespace A087327.P16212152425468866094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (A008619 n + A000217 n)

end

end A087327.P16212152425468866094

namespace A087327

/-- `char[2]+A008619(n)+A000217(n)` -/
def P16212152425468866094.Spec : Prop :=
  ∀ n, P16212152425468866094.a n = A087327 (n + 1)

end A087327

/-! ## A087327.P15539829876181861045

`∑[n]+A329684(n)+A004526(n)`
-/

namespace A087327.P15539829876181861045
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (A329684 n + A004526 n)

end

end A087327.P15539829876181861045

namespace A087327

/-- `∑[n]+A329684(n)+A004526(n)` -/
def P15539829876181861045.Spec : Prop :=
  ∀ n, P15539829876181861045.a n = A087327 (n + 1)

end A087327

/-! ## A087327.P4311154176000064943

`A000982(n+1)+char[2]`
-/

namespace A087327.P4311154176000064943
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000982 (n + 1) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A087327.P4311154176000064943

namespace A087327

/-- `A000982(n+1)+char[2]` -/
def P4311154176000064943.Spec : Prop :=
  ∀ n, P4311154176000064943.a n = A087327 (n + 1)

end A087327

/-! ## A087327.P2830205808225416712

`A008818(2*n)+char[2]`
-/

namespace A087327.P2830205808225416712
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008818 (2 * n) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A087327.P2830205808225416712

namespace A087327

/-- `A008818(2*n)+char[2]` -/
def P2830205808225416712.Spec : Prop :=
  ∀ n, P2830205808225416712.a n = A087327 (n + 1)

end A087327

/-! ## A087327.P5812376395213163356

`A001971(2*(n+1))+char[2]`
-/

namespace A087327.P5812376395213163356
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001971 (2 * (n + 1)) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A087327.P5812376395213163356

namespace A087327

/-- `A001971(2*(n+1))+char[2]` -/
def P5812376395213163356.Spec : Prop :=
  ∀ n, P5812376395213163356.a n = A087327 (n + 1)

end A087327

/-! ## A087327.P1172075939380704589

`A166515(2*n+1)+char[2]`
-/

namespace A087327.P1172075939380704589
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166515 (2 * n + 1) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A087327.P1172075939380704589

namespace A087327

/-- `A166515(2*n+1)+char[2]` -/
def P1172075939380704589.Spec : Prop :=
  ∀ n, P1172075939380704589.a n = A087327 (n + 1)

end A087327

/-! ## A087327.P11662820944882170058

`char[2]+∑[A004525(2*n+1)]`
-/

namespace A087327.P11662820944882170058
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (2 * n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A087327.P11662820944882170058

namespace A087327

/-- `char[2]+∑[A004525(2*n+1)]` -/
def P11662820944882170058.Spec : Prop :=
  ∀ n, P11662820944882170058.a n = A087327 (n + 1)

end A087327

/-! ## A087327.P6609893602321435532

`A185015(2*n+1)+A000982(n+1)`
-/

namespace A087327.P6609893602321435532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185015 (2 * n + 1) + A000982 (n + 1)

end

end A087327.P6609893602321435532

namespace A087327

/-- `A185015(2*n+1)+A000982(n+1)` -/
def P6609893602321435532.Spec : Prop :=
  ∀ n, P6609893602321435532.a n = A087327 (n + 1)

end A087327

/-!
# A087328: Independence numbers for KT_3 knight on hexagonal board.

The programs for A087328, the canonical program `A087328.P16119625338141665826` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087328 has offset 1).

The definition of A087328 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A087328.P16119625338141665826

`ogf((1+x-2x^2-2x^3+6x^4-x^5-4x^6+x^7+3x^8-x^9+x^11-2x^12+2x^14-x^15)/(1-2x+2x^3-x^4+x^6-2x^7+2x^9-x^10))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087328

/-- `ogf((1+x-2x^2-2x^3+6x^4-x^5-4x^6+x^7+3x^8-x^9+x^11-2x^12+2x^14-x^15)/(1-2x+2x^3-x^4+x^6-2x^7+2x^9-x^10))` -/
def P16119625338141665826.Spec : Prop :=
  ∀ n, P16119625338141665826.a n = A087328 (n + 1)

theorem P16119625338141665826.correct : P16119625338141665826.Spec := by
  intro n
  simp only [A087328, Nat.add_sub_cancel]

end A087328

/-!
# A087330: Sum of all digits of all integers less than or equal to 555...55 (with n 5's) in base 10.

The programs for A087330, the canonical program `A087330.P466872286233333181` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087330 has offset 0).

The definition of A087330 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A087330.P466872286233333181

`ogf((15x+40x^2+125x^3)/(1-22x+141x^2-220x^3+100x^4))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087330

/-- `ogf((15x+40x^2+125x^3)/(1-22x+141x^2-220x^3+100x^4))` -/
def P466872286233333181.Spec : Prop :=
  ∀ n, P466872286233333181.a n = A087330 n

theorem P466872286233333181.correct : P466872286233333181.Spec := by
  intro n
  simp only [A087330]

end A087330

/-! ## A087330.P8299680505849542787

`20/9*n-110/81*10^n+110/81+5/2*n*10^n`
-/

namespace A087330.P8299680505849542787
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (20 : ℚ) / 9 * (n : ℚ) - (110 : ℚ) / 81 * (10 ^ n : ℚ) + (110 : ℚ) / 81 + (5 : ℚ) / 2 * (n : ℚ) * (10 ^ n : ℚ)

end

end A087330.P8299680505849542787

namespace A087330

/-- `20/9*n-110/81*10^n+110/81+5/2*n*10^n` -/
def P8299680505849542787.Spec : Prop :=
  ∀ n, P8299680505849542787.a n = (A087330 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8299680505849542787.correct : P8299680505849542787.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A087330, Nat.add_sub_cancel, A087330.P8299680505849542787.a, A087330.P466872286233333181.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A087330

/-! ## A087330.P3479687449769463854

`5*(A089905(n)-A089904(n))`
-/

namespace A087330.P3479687449769463854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * (A089905 n - A089904 n)

end

end A087330.P3479687449769463854

namespace A087330

/-- `5*(A089905(n)-A089904(n))` -/
def P3479687449769463854.Spec : Prop :=
  ∀ n, P3479687449769463854.a n = A087330 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3479687449769463854.correct : P3479687449769463854.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A087330, Nat.add_sub_cancel, A087330.P3479687449769463854.a, A087330.P466872286233333181.a, A089904, A089904.P15757998751764769370.a, A089905, A089905.P7701449760727718640.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 15, 40, 125] [1, -22, 141, -220, 100] [1] [1, -22, 141, -220, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 6, 51, 105] [1, -22, 141, -220, 100] [1] [1, -22, 141, -220, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 3, 43, 80] [1, -22, 141, -220, 100] [1] [1, -22, 141, -220, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A087330

/-! ## A087330.P4141430495230183856

`5*(A089903(n)+A089906(n)/2-A089904(n))`
-/

namespace A087330.P4141430495230183856
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  5 * ((A089903 n : ℚ) + (A089906 n : ℚ) / 2 - (A089904 n : ℚ))

end

end A087330.P4141430495230183856

namespace A087330

/-- `5*(A089903(n)+A089906(n)/2-A089904(n))` -/
def P4141430495230183856.Spec : Prop :=
  ∀ n, P4141430495230183856.a n = (A087330 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P4141430495230183856.correct : P4141430495230183856.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A087330, Nat.add_sub_cancel, A087330.P4141430495230183856.a, A087330.P466872286233333181.a, A089903, A089903.P14150955505724677414.a, A089904, A089904.P15757998751764769370.a, A089906, A089906.P1757740372229809339.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 15, 40, 125] [1, -22, 141, -220, 100] [1] [1, -22, 141, -220, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 10, 50, 120] [1, -22, 141, -220, 100] [1] [1, -22, 141, -220, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 3, 43, 80] [1, -22, 141, -220, 100] [1] [1, -22, 141, -220, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, 26, 45] [1, -22, 141, -220, 100] [1] [1, -22, 141, -220, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A087330

/-! ## A087330.P6001091225696307993

`5*(A089905(n)-(A089903(n)+A089905(n)/3))`
-/

namespace A087330.P6001091225696307993
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  5 * ((A089905 n : ℚ) - ((A089903 n : ℚ) + (A089905 n : ℚ) / 3))

end

end A087330.P6001091225696307993

namespace A087330

/-- `5*(A089905(n)-(A089903(n)+A089905(n)/3))` -/
def P6001091225696307993.Spec : Prop :=
  ∀ n, P6001091225696307993.a n = (A087330 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P6001091225696307993.correct : P6001091225696307993.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A087330, Nat.add_sub_cancel, A087330.P6001091225696307993.a, A087330.P466872286233333181.a, A089903, A089903.P14150955505724677414.a, A089905, A089905.P7701449760727718640.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 15, 40, 125] [1, -22, 141, -220, 100] [1] [1, -22, 141, -220, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 6, 51, 105] [1, -22, 141, -220, 100] [1] [1, -22, 141, -220, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, 26, 45] [1, -22, 141, -220, 100] [1] [1, -22, 141, -220, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A087330

/-! ## A087330.P16350044723901840623

`5*(A089907(n)-A034967(n)/3-A089904(n))`
-/

namespace A087330.P16350044723901840623
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  5 * ((A089907 n : ℚ) - (A034967 n : ℚ) / 3 - (A089904 n : ℚ))

end

end A087330.P16350044723901840623

namespace A087330

/-- `5*(A089907(n)-A034967(n)/3-A089904(n))` -/
def P16350044723901840623.Spec : Prop :=
  ∀ n, P16350044723901840623.a n = (A087330 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P16350044723901840623.correct : P16350044723901840623.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A087330, Nat.add_sub_cancel, A087330.P16350044723901840623.a, A087330.P466872286233333181.a, A034967, A034967.P6083688236937074284.a, A089904, A089904.P15757998751764769370.a, A089907, A089907.P1675625180487579952.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 15, 40, 125] [1, -22, 141, -220, 100] [1] [1, -22, 141, -220, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 21, 21, 120] [1, -22, 141, -220, 100] [1] [1, -22, 141, -220, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 3, 43, 80] [1, -22, 141, -220, 100] [1] [1, -22, 141, -220, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A087330

/-! ## A087330.P1526346820489005852

`5*(A089903(n)+A089906(n)/2-(A089906(n)-A089907(n)/3))`
-/

namespace A087330.P1526346820489005852
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  5 * ((A089903 n : ℚ) + (A089906 n : ℚ) / 2 - ((A089906 n : ℚ) - (A089907 n : ℚ) / 3))

end

end A087330.P1526346820489005852

namespace A087330

/-- `5*(A089903(n)+A089906(n)/2-(A089906(n)-A089907(n)/3))` -/
def P1526346820489005852.Spec : Prop :=
  ∀ n, P1526346820489005852.a n = (A087330 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P1526346820489005852.correct : P1526346820489005852.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A087330, Nat.add_sub_cancel, A087330.P1526346820489005852.a, A087330.P466872286233333181.a, A089903, A089903.P14150955505724677414.a, A089906, A089906.P1757740372229809339.a, A089907, A089907.P1675625180487579952.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 15, 40, 125] [1, -22, 141, -220, 100] [1] [1, -22, 141, -220, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 21, 21, 120] [1, -22, 141, -220, 100] [1] [1, -22, 141, -220, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 10, 50, 120] [1, -22, 141, -220, 100] [1] [1, -22, 141, -220, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, 26, 45] [1, -22, 141, -220, 100] [1] [1, -22, 141, -220, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A087330

/-! ## A087330.P4576355300808421087

`5*(A089907(n)-A034967(n)/3-(A089906(n)-A089907(n)/3))`
-/

namespace A087330.P4576355300808421087
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  5 * ((A089907 n : ℚ) - (A034967 n : ℚ) / 3 - ((A089906 n : ℚ) - (A089907 n : ℚ) / 3))

end

end A087330.P4576355300808421087

namespace A087330

/-- `5*(A089907(n)-A034967(n)/3-(A089906(n)-A089907(n)/3))` -/
def P4576355300808421087.Spec : Prop :=
  ∀ n, P4576355300808421087.a n = (A087330 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P4576355300808421087.correct : P4576355300808421087.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A087330, Nat.add_sub_cancel, A087330.P4576355300808421087.a, A087330.P466872286233333181.a, A034967, A034967.P6083688236937074284.a, A089906, A089906.P1757740372229809339.a, A089907, A089907.P1675625180487579952.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 15, 40, 125] [1, -22, 141, -220, 100] [1] [1, -22, 141, -220, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 21, 21, 120] [1, -22, 141, -220, 100] [1] [1, -22, 141, -220, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 10, 50, 120] [1, -22, 141, -220, 100] [1] [1, -22, 141, -220, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A087330

/-!
# A087331: Smallest number with all identical digits having n distinct prime divisors.

The programs for A087331, there is no canonical definition to state claims against.
-/

/-! ## A087331.P14215902222320411063

`∏{p}[∏[A336400(n)], #]`
-/

namespace A087331.P14215902222320411063
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336400 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A087331.P14215902222320411063

/-!
# A087335: Squares pertaining to A087334: a(n) = n-th partial product of A087334 + 1.

The programs for A087335, there is no canonical definition to state claims against.
-/

/-! ## A087335.P8322141557747077162

`A068859(n+1)+1`
-/

namespace A087335.P8322141557747077162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068859 (n + 1) + 1

end

end A087335.P8322141557747077162

/-! ## A087335.P468391335788766734

`∏[A087334(n+1)]+1`
-/

namespace A087335.P468391335788766734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087334 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j + 1

end

end A087335.P468391335788766734

/-!
# A087337: Cubes pertaining to A087336. a(n) = n-th partial product of A087336 + 1.

The programs for A087337, there is no canonical definition to state claims against.
-/

/-! ## A087337.P5800789896493819801

`∏[A087336(n+1)]+1`
-/

namespace A087337.P5800789896493819801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087336 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j + 1

end

end A087337.P5800789896493819801

/-!
# A087339: Numbers k such that both the sum of the digits of k and 1 plus the product of its digits are primes.

The programs for A087339, there is no canonical definition to state claims against.
-/

/-! ## A087339.P11546889233708059197

`∩[A028834(n+1), A081988(n+1)]`
-/

namespace A087339.P11546889233708059197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028834 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081988 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087339.P11546889233708059197

/-! ## A087339.P1569456603550572335

`∪[A210767(n+1), A328954(A011557(n))]`
-/

namespace A087339.P1569456603550572335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210767 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328954 (A011557 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A087339.P1569456603550572335

/-! ## A087339.P3083042994410719205

`A210767(n%A151728(2*(a(n-1)+n%2)-1))` with `a(0)=2`
-/

namespace A087339.P3083042994410719205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A210767 (Int.tmod (n : ℤ) (A151728 (2 * (a (n - 1) + ((n % 2 : ℕ) : ℤ)) - 1).toNat)).toNat

end

end A087339.P3083042994410719205

/-!
# A087340: Primes p such that the sum of the digits of p as well as 1 plus the product of its digits are also primes.

The programs for A087340, the canonical program `A087340.P6235532930102355137` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087340 has offset 1).

The definition of A087340 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2654 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A087340.P6235532930102355137

`∩[A046704(n+1), A066725(n+1)]`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A087340

/-- `∩[A046704(n+1), A066725(n+1)]` -/
def P6235532930102355137.Spec : Prop :=
  ∀ n, (P6235532930102355137.a n : ℤ) = A087340 (n + 1)

theorem P6235532930102355137.correct : P6235532930102355137.Spec := by
  intro n
  simp only [A087340, Nat.add_sub_cancel]

end A087340

/-! ## A087340.P13586574294210127191

`p?[A087339(n+1)]`
-/

namespace A087340.P13586574294210127191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087339 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A087340.P13586574294210127191

namespace A087340

/-- `p?[A087339(n+1)]` -/
def P13586574294210127191.Spec : Prop :=
  ∀ n, P13586574294210127191.a n = A087340 (n + 1)

end A087340

/-! ## A087340.P8150003154079905453

`∩[A046704(n+1), A087339(n+1)]`
-/

namespace A087340.P8150003154079905453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046704 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087339 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087340.P8150003154079905453

namespace A087340

/-- `∩[A046704(n+1), A087339(n+1)]` -/
def P8150003154079905453.Spec : Prop :=
  ∀ n, (P8150003154079905453.a n : ℤ) = A087340 (n + 1)

end A087340

/-! ## A087340.P10743924819048917771

`∩[A066725(n+1), A087339(n+1)]`
-/

namespace A087340.P10743924819048917771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066725 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087339 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087340.P10743924819048917771

namespace A087340

/-- `∩[A066725(n+1), A087339(n+1)]` -/
def P10743924819048917771.Spec : Prop :=
  ∀ n, (P10743924819048917771.a n : ℤ) = A087340 (n + 1)

end A087340

/-! ## A087340.P3391975017298639738

`∩[A084354(n+1), A087339(n+1)]`
-/

namespace A087340.P3391975017298639738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084354 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087339 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087340.P3391975017298639738

namespace A087340

/-- `∩[A084354(n+1), A087339(n+1)]` -/
def P3391975017298639738.Spec : Prop :=
  ∀ n, (P3391975017298639738.a n : ℤ) = A087340 (n + 1)

end A087340

/-! ## A087340.P16947421541737675112

`∩[A087339(n+1), A373789(n+1)]`
-/

namespace A087340.P16947421541737675112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087339 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373789 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087340.P16947421541737675112

namespace A087340

/-- `∩[A087339(n+1), A373789(n+1)]` -/
def P16947421541737675112.Spec : Prop :=
  ∀ n, (P16947421541737675112.a n : ℤ) = A087340 (n + 1)

end A087340

/-! ## A087340.P3067478828341456969

`∩[A038618(n+1), A087339(n+1)]`
-/

namespace A087340.P3067478828341456969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038618 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087339 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087340.P3067478828341456969

namespace A087340

/-- `∩[A038618(n+1), A087339(n+1)]` -/
def P3067478828341456969.Spec : Prop :=
  ∀ n, (P3067478828341456969.a n : ℤ) = A087340 (n + 1)

end A087340

/-! ## A087340.P13630993578810077303

`filter[A087339(n+1), A010051(#)]`
-/

namespace A087340.P13630993578810077303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087339 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A087340.P13630993578810077303

namespace A087340

/-- `filter[A087339(n+1), A010051(#)]` -/
def P13630993578810077303.Spec : Prop :=
  ∀ n, P13630993578810077303.a n = A087340 (n + 1)

end A087340

/-! ## A087340.P5924483112598036916

`record[A020639(A087339(ceil((n+1)/2)))]`
-/

namespace A087340.P5924483112598036916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A087339 ⌈(n + 1 : ℚ) / 2⌉.toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087340.P5924483112598036916

namespace A087340

/-- `record[A020639(A087339(ceil((n+1)/2)))]` -/
def P5924483112598036916.Spec : Prop :=
  ∀ n, P5924483112598036916.a n = A087340 (n + 1)

end A087340

/-! ## A087340.P8793258123557401005

`∩[A000040(n+1), A087339(n+1)]`
-/

namespace A087340.P8793258123557401005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087339 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087340.P8793258123557401005

namespace A087340

/-- `∩[A000040(n+1), A087339(n+1)]` -/
def P8793258123557401005.Spec : Prop :=
  ∀ n, (P8793258123557401005.a n : ℤ) = A087340 (n + 1)

end A087340

/-! ## A087340.P1674120032546418775

`∩[A008578(n+1), A087339(n+1)]`
-/

namespace A087340.P1674120032546418775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087339 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087340.P1674120032546418775

namespace A087340

/-- `∩[A008578(n+1), A087339(n+1)]` -/
def P1674120032546418775.Spec : Prop :=
  ∀ n, (P1674120032546418775.a n : ℤ) = A087340 (n + 1)

end A087340

/-! ## A087340.P7465664531760600311

`∩[A033946(n+1), A087339(n+1)]`
-/

namespace A087340.P7465664531760600311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087339 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087340.P7465664531760600311

namespace A087340

/-- `∩[A033946(n+1), A087339(n+1)]` -/
def P7465664531760600311.Spec : Prop :=
  ∀ n, (P7465664531760600311.a n : ℤ) = A087340 (n + 1)

end A087340

/-! ## A087340.P16764882659061012008

`∩[A045319(n+1), A087339(n+1)]`
-/

namespace A087340.P16764882659061012008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087339 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087340.P16764882659061012008

namespace A087340

/-- `∩[A045319(n+1), A087339(n+1)]` -/
def P16764882659061012008.Spec : Prop :=
  ∀ n, (P16764882659061012008.a n : ℤ) = A087340 (n + 1)

end A087340

/-! ## A087340.P1729739775205687389

`∩[A045344(n+1), A087339(n+1)]`
-/

namespace A087340.P1729739775205687389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087339 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087340.P1729739775205687389

namespace A087340

/-- `∩[A045344(n+1), A087339(n+1)]` -/
def P1729739775205687389.Spec : Prop :=
  ∀ n, (P1729739775205687389.a n : ℤ) = A087340 (n + 1)

end A087340

/-! ## A087340.P8117215367146282265

`∩[A046022(n+1), A087339(n+1)]`
-/

namespace A087340.P8117215367146282265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087339 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087340.P8117215367146282265

namespace A087340

/-- `∩[A046022(n+1), A087339(n+1)]` -/
def P8117215367146282265.Spec : Prop :=
  ∀ n, (P8117215367146282265.a n : ℤ) = A087340 (n + 1)

end A087340

/-! ## A087340.P8109743153254595941

`∩[A051948(n+1), A087339(n+1)]`
-/

namespace A087340.P8109743153254595941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087339 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087340.P8109743153254595941

namespace A087340

/-- `∩[A051948(n+1), A087339(n+1)]` -/
def P8109743153254595941.Spec : Prop :=
  ∀ n, (P8109743153254595941.a n : ℤ) = A087340 (n + 1)

end A087340

/-! ## A087340.P7364467251442464675

`∩[A053813(n+1), A087339(n+1)]`
-/

namespace A087340.P7364467251442464675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087339 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087340.P7364467251442464675

namespace A087340

/-- `∩[A053813(n+1), A087339(n+1)]` -/
def P7364467251442464675.Spec : Prop :=
  ∀ n, (P7364467251442464675.a n : ℤ) = A087340 (n + 1)

end A087340

/-! ## A087340.P8358890270068673673

`∩[A062972(n+1), A087339(n+1)]`
-/

namespace A087340.P8358890270068673673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062972 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087339 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087340.P8358890270068673673

namespace A087340

/-- `∩[A062972(n+1), A087339(n+1)]` -/
def P8358890270068673673.Spec : Prop :=
  ∀ n, (P8358890270068673673.a n : ℤ) = A087340 (n + 1)

end A087340

/-! ## A087340.P17479559430851169866

`∩[A066050(n+1), A087339(n+1)]`
-/

namespace A087340.P17479559430851169866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066050 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087339 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087340.P17479559430851169866

namespace A087340

/-- `∩[A066050(n+1), A087339(n+1)]` -/
def P17479559430851169866.Spec : Prop :=
  ∀ n, (P17479559430851169866.a n : ℤ) = A087340 (n + 1)

end A087340

/-! ## A087340.P2995828578753782074

`∩[A067126(n+1), A087339(n+1)]`
-/

namespace A087340.P2995828578753782074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087339 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087340.P2995828578753782074

namespace A087340

/-- `∩[A067126(n+1), A087339(n+1)]` -/
def P2995828578753782074.Spec : Prop :=
  ∀ n, (P2995828578753782074.a n : ℤ) = A087340 (n + 1)

end A087340

/-!
# A087346: a(n) = A088116(100+n).

The programs for A087346, the canonical program `A087346.P12336224984943542324` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087346 has offset 1).

The definition of A087346 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A088116, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A087346.P12336224984943542324

`A088116(100+n+1)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A087346

/-- `A088116(100+n+1)` -/
def P12336224984943542324.Spec : Prop :=
  ∀ n, P12336224984943542324.a n = A087346 (n + 1)

theorem P12336224984943542324.correct : P12336224984943542324.Spec := by
  intro n
  simp only [A087346, Nat.add_sub_cancel]

end A087346

/-!
# A087347: Numbers k that divide Sum_{j=1..k} Fibonacci(j*k).

The programs for A087347, there is no canonical definition to state claims against.
-/

/-! ## A087347.P15584197172975126566

`A048262(∩[A048264(n+1), A189796(n+1)])`
-/

namespace A087347.P15584197172975126566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048264 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189796 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048262 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A087347.P15584197172975126566

/-!
# A087348: a(n) = 10*n^2 - 6*n + 1.

The programs for A087348, the canonical program `A087348.P10061918180564744892` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087348 has offset 1).

The definition of A087348 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10*(n+1)²-6*(n+1)+1` (program `A087348.P10061918180564744892`, by `A087348.P10061918180564744892.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087348.P6041610756989379241

`ogf((5+14x+x^2)/(1-3x+3x^2-x^3))`
-/

namespace A087348.P6041610756989379241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 14, 1] [1, -3, 3, -1] n

end

end A087348.P6041610756989379241

namespace A087348

/-- `ogf((5+14x+x^2)/(1-3x+3x^2-x^3))` -/
def P6041610756989379241.Spec : Prop :=
  ∀ n, P6041610756989379241.a n = A087348 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6041610756989379241.correct : P6041610756989379241.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A087348, Nat.add_sub_cancel, A087348.P6041610756989379241.a, A087348.P10061918180564744892.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A087348

/-! ## A087348.P10061918180564744892

`10*(n+1)²-6*(n+1)+1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087348

/-- `10*(n+1)²-6*(n+1)+1` -/
def P10061918180564744892.Spec : Prop :=
  ∀ n, P10061918180564744892.a n = A087348 (n + 1)

theorem P10061918180564744892.correct : P10061918180564744892.Spec := by
  intro n
  simp only [A087348, Nat.add_sub_cancel]

end A087348

/-! ## A087348.P7576084630070184417

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=5, a(1)=29, a(2)=73`
-/

namespace A087348.P7576084630070184417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 29, 73] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A087348.P7576084630070184417

namespace A087348

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P7576084630070184417.Spec : Prop :=
  ∀ n, P7576084630070184417.a n = A087348 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P7576084630070184417.correct : P7576084630070184417.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A087348, Nat.add_sub_cancel, A087348.P7576084630070184417.a, A087348.P10061918180564744892.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A087348, Nat.add_sub_cancel, A087348.P7576084630070184417.a, A087348.P10061918180564744892.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A087348

/-! ## A087348.P9706211303109530676

`∑[a(n-1)+20]` with `a(0)=5, a(1)=24`
-/

namespace A087348.P9706211303109530676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [5, 24] fun n f1 =>
  f1 (n - 1) + 20

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087348.P9706211303109530676

namespace A087348

/-- `∑[a(n-1)+20]` -/
def P9706211303109530676.Spec : Prop :=
  ∀ n, (P9706211303109530676.a n : ℤ) = A087348 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9706211303109530676.correct : P9706211303109530676.Spec := by
  sequence_tactic Tactics.keepers_merged [A087348] [A087348.P9706211303109530676.f1, A087348.P9706211303109530676.a, A087348.P10061918180564744892.a] []

end A087348

/-! ## A087348.P14389133177236381382

`∑[ogf((5+14x+x^2)/(1-2x+x^2))]`
-/

namespace A087348.P14389133177236381382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 14, 1] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087348.P14389133177236381382

namespace A087348

/-- `∑[ogf((5+14x+x^2)/(1-2x+x^2))]` -/
def P14389133177236381382.Spec : Prop :=
  ∀ n, P14389133177236381382.a n = A087348 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14389133177236381382.correct : P14389133177236381382.Spec := by
  sequence_tactic Tactics.keepers_merged [A087348] [A087348.P14389133177236381382.f1, A087348.P14389133177236381382.a, A087348.P10061918180564744892.a] []

end A087348

/-! ## A087348.P8614397304676996073

`or(1, ∑[4*(5*n+1)])`
-/

namespace A087348.P8614397304676996073
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (5 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A087348.P8614397304676996073

namespace A087348

/-- `or(1, ∑[4*(5*n+1)])` -/
def P8614397304676996073.Spec : Prop :=
  ∀ n, (P8614397304676996073.a n : ℤ) = A087348 (n + 1)

end A087348

/-! ## A087348.P6230744374146222893

`5*C(2*(n+1), 2)-n`
-/

namespace A087348.P6230744374146222893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * Nat.choose (2 * (n + 1)) 2 : ℤ) - (n : ℤ)

end

end A087348.P6230744374146222893

namespace A087348

/-- `5*C(2*(n+1), 2)-n` -/
def P6230744374146222893.Spec : Prop :=
  ∀ n, P6230744374146222893.a n = A087348 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6230744374146222893.correct : P6230744374146222893.Spec := by
  intro n
  simp only [A087348, Nat.add_sub_cancel, A087348.P6230744374146222893.a, A087348.P10061918180564744892.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A087348

/-! ## A087348.P7605590678627673454

`a(n-1)+20*n+4` with `a(0)=5`
-/

namespace A087348.P7605590678627673454
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5] fun n a =>
  a (n - 1) + 20 * n + 4

end

end A087348.P7605590678627673454

namespace A087348

/-- `a(n-1)+20*n+4` -/
def P7605590678627673454.Spec : Prop :=
  ∀ n, (P7605590678627673454.a n : ℤ) = A087348 (n + 1)

/-- Found by the tactic `induction_first_order`. -/
theorem P7605590678627673454.correct : P7605590678627673454.Spec := by
  intro n
  induction n with
  | zero => simp [A087348, A087348.P7605590678627673454.a, A087348.P10061918180564744892.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A087348, Nat.add_sub_cancel, A087348.P7605590678627673454.a, A087348.P10061918180564744892.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A087348

/-! ## A087348.P12129319154581990377

`∑[A063143(n+1)]`
-/

namespace A087348.P12129319154581990377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063143 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087348.P12129319154581990377

namespace A087348

/-- `∑[A063143(n+1)]` -/
def P12129319154581990377.Spec : Prop :=
  ∀ n, P12129319154581990377.a n = A087348 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12129319154581990377.correct : P12129319154581990377.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087348] [A087348.P12129319154581990377.f1, A087348.P12129319154581990377.a, A087348.P10061918180564744892.a] [A063143, A063143.P4951813144617025985.a]

end A087348

/-! ## A087348.P5399180498001566348

`∑[A063144(n+1)-3]`
-/

namespace A087348.P5399180498001566348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063144 (n + 1) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087348.P5399180498001566348

namespace A087348

/-- `∑[A063144(n+1)-3]` -/
def P5399180498001566348.Spec : Prop :=
  ∀ n, P5399180498001566348.a n = A087348 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5399180498001566348.correct : P5399180498001566348.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087348] [A087348.P5399180498001566348.f1, A087348.P5399180498001566348.a, A087348.P10061918180564744892.a] [A063144, A063144.P7156297613437423811.a]

end A087348

/-! ## A087348.P16974393936074306493

`∑[A063155(n+1)-4]`
-/

namespace A087348.P16974393936074306493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063155 (n + 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087348.P16974393936074306493

namespace A087348

/-- `∑[A063155(n+1)-4]` -/
def P16974393936074306493.Spec : Prop :=
  ∀ n, P16974393936074306493.a n = A087348 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16974393936074306493.correct : P16974393936074306493.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087348] [A087348.P16974393936074306493.f1, A087348.P16974393936074306493.a, A087348.P10061918180564744892.a] [A063155, A063155.P13626336318527280880.a]

end A087348

/-! ## A087348.P14611890150664023487

`xor(1, 2*(n+1)*A016873(n))`
-/

namespace A087348.P14611890150664023487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((2 * (n + 1) : ℤ) * A016873 n)

end

end A087348.P14611890150664023487

namespace A087348

/-- `xor(1, 2*(n+1)*A016873(n))` -/
def P14611890150664023487.Spec : Prop :=
  ∀ n, P14611890150664023487.a n = A087348 (n + 1)

end A087348

/-! ## A087348.P8080154873785431222

`abs(∑[4*(n-A016921(n))]-1)`
-/

namespace A087348.P8080154873785431222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ((n : ℤ) - A016921 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j - 1|

end

end A087348.P8080154873785431222

namespace A087348

/-- `abs(∑[4*(n-A016921(n))]-1)` -/
def P8080154873785431222.Spec : Prop :=
  ∀ n, P8080154873785431222.a n = A087348 (n + 1)

end A087348

/-! ## A087348.P16492610795762590210

`A146301(n)%A304506(n)`
-/

namespace A087348.P16492610795762590210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A146301 n) (A304506 n)

end

end A087348.P16492610795762590210

namespace A087348

/-- `A146301(n)%A304506(n)` -/
def P16492610795762590210.Spec : Prop :=
  ∀ n, P16492610795762590210.a n = A087348 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16492610795762590210.correct : P16492610795762590210.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087348] [A087348.P16492610795762590210.a, A087348.P10061918180564744892.a] [A146301, A146301.P6561632266534080762.a, A304506, A304506.P1966474818931232204.a]

end A087348

/-! ## A087348.P11838249289138145147

`A291582(n+1)%A158551(n+1)`
-/

namespace A087348.P11838249289138145147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A291582 (n + 1)) (A158551 (n + 1))

end

end A087348.P11838249289138145147

namespace A087348

/-- `A291582(n+1)%A158551(n+1)` -/
def P11838249289138145147.Spec : Prop :=
  ∀ n, P11838249289138145147.a n = A087348 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11838249289138145147.correct : P11838249289138145147.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087348] [A087348.P11838249289138145147.a, A087348.P10061918180564744892.a] [A158551, A158551.P5984939618370270517.a, A291582, A291582.P5457921454360212602.a]

end A087348

/-! ## A087348.P12243048841257167581

`Δ[∑[A153784(n)]+n]`
-/

namespace A087348.P12243048841257167581
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153784 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A087348.P12243048841257167581

namespace A087348

/-- `Δ[∑[A153784(n)]+n]` -/
def P12243048841257167581.Spec : Prop :=
  ∀ n, P12243048841257167581.a n = A087348 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12243048841257167581.correct : P12243048841257167581.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087348] [A087348.P12243048841257167581.f2, A087348.P12243048841257167581.f1, A087348.P12243048841257167581.a, A087348.P10061918180564744892.a] [A153784, A153784.P16889375824211601871.a]

end A087348

/-! ## A087348.P597742346039338833

`A104099(n+1)/(n+1)`
-/

namespace A087348.P597742346039338833
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A104099 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A087348.P597742346039338833

namespace A087348

/-- `A104099(n+1)/(n+1)` -/
def P597742346039338833.Spec : Prop :=
  ∀ n, P597742346039338833.a n = (A087348 (n + 1) : ℚ)

end A087348

/-! ## A087348.P15416977962599489658

`record[A153784(abs(1-n))+1]`
-/

namespace A087348.P15416977962599489658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153784 |1 - (n : ℤ)|.toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087348.P15416977962599489658

namespace A087348

/-- `record[A153784(abs(1-n))+1]` -/
def P15416977962599489658.Spec : Prop :=
  ∀ n, P15416977962599489658.a n = A087348 (n + 1)

end A087348

/-! ## A087348.P3391057317107674195

`A220082(2*(n+1))`
-/

namespace A087348.P3391057317107674195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220082 (2 * (n + 1))

end

end A087348.P3391057317107674195

namespace A087348

/-- `A220082(2*(n+1))` -/
def P3391057317107674195.Spec : Prop :=
  ∀ n, P3391057317107674195.a n = A087348 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3391057317107674195.correct : P3391057317107674195.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087348] [A087348.P3391057317107674195.a, A087348.P10061918180564744892.a] [A220082, A220082.P4767613609164849461.a, A085787, A085787.P15793213974452487297.a]

end A087348

/-! ## A087348.P4828530087167629159

`∑[A063232(2*n+1)]`
-/

namespace A087348.P4828530087167629159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063232 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087348.P4828530087167629159

namespace A087348

/-- `∑[A063232(2*n+1)]` -/
def P4828530087167629159.Spec : Prop :=
  ∀ n, P4828530087167629159.a n = A087348 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4828530087167629159.correct : P4828530087167629159.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087348] [A087348.P4828530087167629159.f1, A087348.P4828530087167629159.a, A087348.P10061918180564744892.a] [A063232, A063232.P6767471423208825915.a]

end A087348

/-!
# A087349: a(n) = n + (smallest prime-factor of n+1).

The programs for A087349, the canonical program `A087349.P15107742474444681163` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087349 has offset 1).

The definition of A087349 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A087349.P5563714509210183920

`n+1+A020639(n+2)`
-/

namespace A087349.P5563714509210183920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + A020639 (n + 2)

end

end A087349.P5563714509210183920

namespace A087349

/-- `n+1+A020639(n+2)` -/
def P5563714509210183920.Spec : Prop :=
  ∀ n, P5563714509210183920.a n = A087349 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5563714509210183920.correct : P5563714509210183920.Spec := by
  intro n
  simp only [A087349, Nat.add_sub_cancel, A087349.P5563714509210183920.a, A087349.P15107742474444681163.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A061228, A061228.P15642375842617063633.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A087349

/-! ## A087349.P15107742474444681163

`A061228(n+2)-1`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A087349

/-- `A061228(n+2)-1` -/
def P15107742474444681163.Spec : Prop :=
  ∀ n, P15107742474444681163.a n = A087349 (n + 1)

theorem P15107742474444681163.correct : P15107742474444681163.Spec := by
  intro n
  simp only [A087349, Nat.add_sub_cancel]

end A087349

/-! ## A087349.P9570191804976661807

`A092067(1+n)+1+n`
-/

namespace A087349.P9570191804976661807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092067 (1 + n) + (1 + n : ℤ)

end

end A087349.P9570191804976661807

namespace A087349

/-- `A092067(1+n)+1+n` -/
def P9570191804976661807.Spec : Prop :=
  ∀ n, P9570191804976661807.a n = A087349 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9570191804976661807.correct : P9570191804976661807.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087349] [A087349.P9570191804976661807.a, A087349.P15107742474444681163.a] [A061228, A061228.P15642375842617063633.a, A092067, A092067.P15301257153028573810.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a]

end A087349

/-! ## A087349.P17398283463870617243

`A057237(n+2)+2+n`
-/

namespace A087349.P17398283463870617243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057237 (n + 2) + 2 + (n : ℤ)

end

end A087349.P17398283463870617243

namespace A087349

/-- `A057237(n+2)+2+n` -/
def P17398283463870617243.Spec : Prop :=
  ∀ n, P17398283463870617243.a n = A087349 (n + 1)

end A087349

/-! ## A087349.P10016895658087536592

`2*n+3-A046666(n+2)`
-/

namespace A087349.P10016895658087536592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 3 : ℤ) - A046666 (n + 2)

end

end A087349.P10016895658087536592

namespace A087349

/-- `2*n+3-A046666(n+2)` -/
def P10016895658087536592.Spec : Prop :=
  ∀ n, P10016895658087536592.a n = A087349 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10016895658087536592.correct : P10016895658087536592.Spec := by
  intro n
  simp only [A087349, Nat.add_sub_cancel, A087349.P10016895658087536592.a, A087349.P15107742474444681163.a, A046666, A046666.P977647153724462194.a, A061228, A061228.P15642375842617063633.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A087349

/-! ## A087349.P16850127977816244818

`2*n-(n-1-A020639(2*n-(n-2)))`
-/

namespace A087349.P16850127977816244818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - ((n : ℤ) - 1 - A020639 ((2 * n : ℤ) - ((n : ℤ) - 2)).toNat)

end

end A087349.P16850127977816244818

namespace A087349

/-- `2*n-(n-1-A020639(2*n-(n-2)))` -/
def P16850127977816244818.Spec : Prop :=
  ∀ n, P16850127977816244818.a n = A087349 (n + 1)

end A087349

/-! ## A087349.P4489483418241293366

`A000203(A092067(n+1))+n`
-/

namespace A087349.P4489483418241293366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A092067 (n + 1)).toNat + (n : ℤ)

end

end A087349.P4489483418241293366

namespace A087349

/-- `A000203(A092067(n+1))+n` -/
def P4489483418241293366.Spec : Prop :=
  ∀ n, P4489483418241293366.a n = A087349 (n + 1)

end A087349

/-! ## A087349.P13508169220681340758

`A000113(A020639(n+2))+n`
-/

namespace A087349.P13508169220681340758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000113 (A020639 (n + 2)).toNat + (n : ℤ)

end

end A087349.P13508169220681340758

namespace A087349

/-- `A000113(A020639(n+2))+n` -/
def P13508169220681340758.Spec : Prop :=
  ∀ n, P13508169220681340758.a n = A087349 (n + 1)

end A087349

/-! ## A087349.P335070832846597805

`A000203(n+2)-(A326146(n+2)+1)`
-/

namespace A087349.P335070832846597805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 2) - (A326146 (n + 2) + 1)

end

end A087349.P335070832846597805

namespace A087349

/-- `A000203(n+2)-(A326146(n+2)+1)` -/
def P335070832846597805.Spec : Prop :=
  ∀ n, P335070832846597805.a n = A087349 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P335070832846597805.correct : P335070832846597805.Spec := by
  intro n
  simp only [A087349, Nat.add_sub_cancel, A087349.P335070832846597805.a, A087349.P15107742474444681163.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A061228, A061228.P15642375842617063633.a, A326146, A326146.P10916270591434650742.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A087349

/-! ## A087349.P16890221246484361158

`A159475(2+n)-1`
-/

namespace A087349.P16890221246484361158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159475 (2 + n) - 1

end

end A087349.P16890221246484361158

namespace A087349

/-- `A159475(2+n)-1` -/
def P16890221246484361158.Spec : Prop :=
  ∀ n, P16890221246484361158.a n = A087349 (n + 1)

end A087349

/-! ## A087349.P906858413010863571

`sqrt(A088377(n+2))+n+1`
-/

namespace A087349.P906858413010863571
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A088377 (n + 2) : ℝ) + (n + 1 : ℝ)

end

end A087349.P906858413010863571

namespace A087349

/-- `sqrt(A088377(n+2))+n+1` -/
def P906858413010863571.Spec : Prop :=
  ∀ n, P906858413010863571.a n = (A087349 (n + 1) : ℝ)

end A087349

/-! ## A087349.P15694319954264135690

`Δ[A046669(n+1)]+1+n`
-/

namespace A087349.P15694319954264135690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046669 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1 + (n : ℤ)

end

end A087349.P15694319954264135690

namespace A087349

/-- `Δ[A046669(n+1)]+1+n` -/
def P15694319954264135690.Spec : Prop :=
  ∀ n, P15694319954264135690.a n = A087349 (n + 1)

end A087349

/-! ## A087349.P9955271867048754007

`Δ[A088821(n+1)]+1+n`
-/

namespace A087349.P9955271867048754007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088821 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1 + (n : ℤ)

end

end A087349.P9955271867048754007

namespace A087349

/-- `Δ[A088821(n+1)]+1+n` -/
def P9955271867048754007.Spec : Prop :=
  ∀ n, P9955271867048754007.a n = A087349 (n + 1)

end A087349

/-! ## A087349.P15922075223122694455

`(n+2)/A032742(n+2)+1+n`
-/

namespace A087349.P15922075223122694455
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (A032742 (n + 2) : ℚ) + 1 + (n : ℚ)

end

end A087349.P15922075223122694455

namespace A087349

/-- `(n+2)/A032742(n+2)+1+n` -/
def P15922075223122694455.Spec : Prop :=
  ∀ n, P15922075223122694455.a n = (A087349 (n + 1) : ℚ)

end A087349

/-! ## A087349.P4339359665901927276

`A325962(A061228(n+2))`
-/

namespace A087349.P4339359665901927276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325962 (A061228 (n + 2)).toNat

end

end A087349.P4339359665901927276

namespace A087349

/-- `A325962(A061228(n+2))` -/
def P4339359665901927276.Spec : Prop :=
  ∀ n, P4339359665901927276.a n = A087349 (n + 1)

end A087349

/-! ## A087349.P13761160645025552649

`A008864(A055396(n+2))+n`
-/

namespace A087349.P13761160645025552649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (A055396 (n + 2)).toNat + (n : ℤ)

end

end A087349.P13761160645025552649

namespace A087349

/-- `A008864(A055396(n+2))+n` -/
def P13761160645025552649.Spec : Prop :=
  ∀ n, P13761160645025552649.a n = A087349 (n + 1)

end A087349

/-! ## A087349.P15938249607420433664

`A048250(A028233(n+2))+n`
-/

namespace A087349.P15938249607420433664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048250 (A028233 (n + 2)).toNat + (n : ℤ)

end

end A087349.P15938249607420433664

namespace A087349

/-- `A048250(A028233(n+2))+n` -/
def P15938249607420433664.Spec : Prop :=
  ∀ n, P15938249607420433664.a n = A087349 (n + 1)

end A087349

/-! ## A087349.P6097749523577868719

`A006530(A068794(n+2))+n+1`
-/

namespace A087349.P6097749523577868719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A068794 (n + 2)).toNat + (n + 1 : ℤ)

end

end A087349.P6097749523577868719

namespace A087349

/-- `A006530(A068794(n+2))+n+1` -/
def P6097749523577868719.Spec : Prop :=
  ∀ n, P6097749523577868719.a n = A087349 (n + 1)

end A087349

/-!
# A087350: a(n) = Sum_{k=0..n} (3*n)!/(3*k)!.

The programs for A087350, the canonical program `A087350.P3628797350260084741` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087350 has offset 0).

The definition of A087350 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A087350.P3628797350260084741

`∑{#}[n, (3*n)!/(3*#)!]`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087350

/-- `∑{#}[n, (3*n)!/(3*#)!]` -/
def P3628797350260084741.Spec : Prop :=
  ∀ n, P3628797350260084741.a n = (A087350 n : ℚ)

end A087350

/-! ## A087350.P11003383189841403781

`A330044(3*n)`
-/

namespace A087350.P11003383189841403781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330044 (3 * n)

end

end A087350.P11003383189841403781

namespace A087350

/-- `A330044(3*n)` -/
def P11003383189841403781.Spec : Prop :=
  ∀ n, P11003383189841403781.a n = A087350 n

end A087350

/-! ## A087350.P14659589958645077958

`A352659(3*n)`
-/

namespace A087350.P14659589958645077958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352659 (3 * n)

end

end A087350.P14659589958645077958

namespace A087350

/-- `A352659(3*n)` -/
def P14659589958645077958.Spec : Prop :=
  ∀ n, P14659589958645077958.a n = A087350 n

end A087350

/-! ## A087350.P15814910210027288451

`a(n-1)*A054776(n)+1` with `a(0)=1`
-/

namespace A087350.P15814910210027288451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A054776 n + 1

end

end A087350.P15814910210027288451

namespace A087350

/-- `a(n-1)*A054776(n)+1` -/
def P15814910210027288451.Spec : Prop :=
  ∀ n, P15814910210027288451.a n = A087350 n

end A087350

/-! ## A087350.P8059259090047044009

`1+A007531(3*n)*a(n-1)` with `a(0)=1`
-/

namespace A087350.P8059259090047044009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 + A007531 (3 * n) * a (n - 1)

end

end A087350.P8059259090047044009

namespace A087350

/-- `1+A007531(3*n)*a(n-1)` -/
def P8059259090047044009.Spec : Prop :=
  ∀ n, P8059259090047044009.a n = A087350 n

end A087350

/-!
# A087351: Smallest noncomposite number which is the concatenation of n successive squares, or 0 if no such number exists.

The programs for A087351, there is no canonical definition to state claims against.
-/

/-! ## A087351.P2210077058304986202

`A104343(n+1)+floor(acot(n))`
-/

namespace A087351.P2210077058304986202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104343 (n + 1) + ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A087351.P2210077058304986202

/-! ## A087351.P14390268631782520761

`A104343(n+1)-A330025(A336509(n+1))`
-/

namespace A087351.P14390268631782520761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104343 (n + 1) - A330025 (A336509 (n + 1)).toNat

end

end A087351.P14390268631782520761

/-!
# A087352: a(n+1) is the smallest square > a(n) such that every concatenation (n > 1) is a prime.

The programs for A087352, there is no canonical definition to state claims against.
-/

/-! ## A087352.P7504470477147823405

`record[A023136(A294130(n+1))²]`
-/

namespace A087352.P7504470477147823405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023136 (A294130 (n + 1)).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087352.P7504470477147823405

/-! ## A087352.P3847358674417522419

`∏{e}[10^n, A056652(#)]`
-/

namespace A087352.P3847358674417522419
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A056652 (Nat.factorization (f1 n) p)

end

end A087352.P3847358674417522419

/-!
# A087354: Smallest square which is the concatenation of n nonzero squares.

The programs for A087354, there is no canonical definition to state claims against.
-/

/-! ## A087354.P10580242459441041980

`A006716(comp[∑[n]]^ceil((13*n-6)/47))`
-/

namespace A087354.P10580242459441041980
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006716 (SequenceMachineLib.roundAway ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℚ) ^ (⌈((13 * n : ℤ) - 6 : ℚ) / 47⌉ : ℤ))).toNat

end

end A087354.P10580242459441041980

/-!
# A087355: n^10 mod 10^n.

The programs for A087355, the canonical program `A087355.P8726566517715082254` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087355 has offset 1).

The definition of A087355 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((n+1)^10)%(10^(n+1))` (program `A087355.P8726566517715082254`, by `A087355.P8726566517715082254.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087355.P8726566517715082254

`((n+1)^10)%(10^(n+1))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087355

/-- `((n+1)^10)%(10^(n+1))` -/
def P8726566517715082254.Spec : Prop :=
  ∀ n, (P8726566517715082254.a n : ℤ) = A087355 (n + 1)

theorem P8726566517715082254.correct : P8726566517715082254.Spec := by
  intro n
  simp only [A087355, Nat.add_sub_cancel]

end A087355

/-!
# A087356: Beginning with 2, smallest primes such that a(k)-a(k-1) is a distinct power of 2.

The programs for A087356, there is no canonical definition to state claims against.
-/

/-! ## A087356.P11008572687379654757

`record[p?[A179821(A294205(n+1))]]`
-/

namespace A087356.P11008572687379654757
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179821 (A294205 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087356.P11008572687379654757

/-! ## A087356.P7325691919447426987

`A172183(a(n-1))` with `a(0)=2, a(1)=3, a(2)=5`
-/

namespace A087356.P7325691919447426987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 5] fun n a =>
  A172183 (a (n - 1)).toNat

end

end A087356.P7325691919447426987

/-!
# A087357: Index of powers of 2 arising as the difference of a pair of successive terms of A087356.

The programs for A087357, there is no canonical definition to state claims against.
-/

/-! ## A087357.P12960827101402685345

`log2(Δ[A087356(n)])`
-/

namespace A087357.P12960827101402685345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087356 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (f1 (n + 1) - f1 n : ℝ)

end

end A087357.P12960827101402685345

/-!
# A087358: a(n+1) is the smallest prime > a(n) such that a(n+1) - a(n) == 0 (mod n^n).

The programs for A087358, there is no canonical definition to state claims against.
-/

/-! ## A087358.P5628197610473006262

`A365769(A005506(n))`
-/

namespace A087358.P5628197610473006262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365769 (A005506 n).toNat

end

end A087358.P5628197610473006262

/-!
# A087359: For n > 2, a(n) is the smallest triangular number > a(n-1) and congruent to a(n-1) (mod a(n-2)).

The programs for A087359, there is no canonical definition to state claims against.
-/

/-! ## A087359.P854717005397676420

`C(A087360(n+1)+1, 2)`
-/

namespace A087359.P854717005397676420
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A087360 (n + 1) + 1).toNat 2

end

end A087359.P854717005397676420

/-! ## A087359.P8121754781474456825

`A000217(A087360(n+1))`
-/

namespace A087359.P8121754781474456825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A087360 (n + 1)).toNat

end

end A087359.P8121754781474456825

/-! ## A087359.P14880099852280469706

`A161680(A087360(n+1)+1)`
-/

namespace A087359.P14880099852280469706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 (A087360 (n + 1) + 1).toNat

end

end A087359.P14880099852280469706

/-! ## A087359.P11661325150781665907

`A000096(A087360(n+1)-1)+1`
-/

namespace A087359.P11661325150781665907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000096 (A087360 (n + 1) - 1).toNat + 1

end

end A087359.P11661325150781665907

/-! ## A087359.P13911034524781506070

`A321804(n)+A000124(A087360(n+1))`
-/

namespace A087359.P13911034524781506070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321804 n + A000124 (A087360 (n + 1)).toNat

end

end A087359.P13911034524781506070

/-!
# A087360: Indices of triangular numbers in A087359.

The programs for A087360, there is no canonical definition to state claims against.
-/

/-! ## A087360.P4234026853454834032

`floor(sqrt(2*A087359(n+1)))`
-/

namespace A087360.P4234026853454834032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (2 * A087359 (n + 1))

end

end A087360.P4234026853454834032

/-! ## A087360.P3032692497009699291

`A002024(A087359(n+1))`
-/

namespace A087360.P3032692497009699291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A087359 (n + 1)).toNat

end

end A087360.P3032692497009699291

/-! ## A087360.P4565139991562508432

`A003056(A087359(n+1)+1)`
-/

namespace A087360.P4565139991562508432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A087359 (n + 1) + 1).toNat

end

end A087360.P4565139991562508432

/-! ## A087360.P6176240739459645106

`A007318(A087359(n+1)+1)`
-/

namespace A087360.P6176240739459645106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (A087359 (n + 1) + 1).toNat

end

end A087360.P6176240739459645106

/-! ## A087360.P1119025760786892544

`A077028(A087359(n+1)+1)`
-/

namespace A087360.P1119025760786892544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077028 (A087359 (n + 1) + 1).toNat

end

end A087360.P1119025760786892544

/-!
# A087361: For n > 2, a(n) = smallest square > a(n-1) and congruent to a(n-1) (mod a(n-2)).

The programs for A087361, there is no canonical definition to state claims against.
-/

/-! ## A087361.P2945561143984714288

`A087362(n+1)²`
-/

namespace A087361.P2945561143984714288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087362 (n + 1) ^ 2

end

end A087361.P2945561143984714288

/-! ## A087361.P8627776188618597157

`A087362(A272215(n+1))^2`
-/

namespace A087361.P8627776188618597157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087362 (A272215 (n + 1)).toNat ^ 2

end

end A087361.P8627776188618597157

/-! ## A087361.P1583039211747818390

`root(A087362(n+1), 1/A040000(n))`
-/

namespace A087361.P1583039211747818390
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A087362 (n + 1) : ℝ) ^ (1 / (1 / (A040000 n : ℚ) : ℝ))

end

end A087361.P1583039211747818390

/-! ## A087361.P7283499140600036745

`A087362(n+1)^(A000034(2*(n+2))+1)`
-/

namespace A087361.P7283499140600036745
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087362 (n + 1) : ℚ) ^ (A000034 (2 * (n + 2)) + 1 : ℤ)

end

end A087361.P7283499140600036745

/-! ## A087361.P16575749472169678163

`A087362(n+1)^(A358692(3*n+1)+1)`
-/

namespace A087361.P16575749472169678163
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087362 (n + 1) : ℚ) ^ (A358692 (3 * n + 1) + 1 : ℤ)

end

end A087361.P16575749472169678163

/-!
# A087362: a(n) = A087361(n)^(1/2).

The programs for A087362, there is no canonical definition to state claims against.
-/

/-! ## A087362.P16280608952264957703

`A087361(n+1)^(1/2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A087362.P16280608952264957703
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A087361 (n + 1) : ℝ) ^ ((1 : ℚ) / 2 : ℝ)

end

end A087362.P16280608952264957703

/-! ## A087362.P7436786546795601997

`sqrt(A087361(n+1))`
-/

namespace A087362.P7436786546795601997
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A087361 (n + 1) : ℝ)

end

end A087362.P7436786546795601997

/-! ## A087362.P9285482206563415991

`root(A087361(n+1), A040000(n))`
-/

namespace A087362.P9285482206563415991
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A087361 (n + 1) : ℝ) ^ (1 / (A040000 n : ℝ))

end

end A087362.P9285482206563415991

/-! ## A087362.P16055655897417540957

`root(A087361(n+1), A000034(Δ[n²]))`
-/

namespace A087362.P16055655897417540957
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A087361 (n + 1) : ℝ) ^ (1 / (A000034 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℝ))

end

end A087362.P16055655897417540957

/-! ## A087362.P1117534008545541446

`root(A087361(n+1), A133265(2*(n+2)))`
-/

namespace A087362.P1117534008545541446
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A087361 (n + 1) : ℝ) ^ (1 / (A133265 (2 * (n + 2)) : ℝ))

end

end A087362.P1117534008545541446

/-!
# A087363: Primes having only {3, 5, 7} as digits.

The programs for A087363, there is no canonical definition to state claims against.
-/

/-! ## A087363.P3014494225403411863

`∩[A386062(n+1), A386181(n+1)]`
-/

namespace A087363.P3014494225403411863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386062 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386181 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087363.P3014494225403411863

/-! ## A087363.P11126945653070620481

`∩[A386062(n+1), A386178(n+1)]`
-/

namespace A087363.P11126945653070620481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386062 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386178 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087363.P11126945653070620481

/-! ## A087363.P5437554969490019468

`∩[A386178(n+1), A386181(n+1)]`
-/

namespace A087363.P5437554969490019468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386178 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386181 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087363.P5437554969490019468

/-! ## A087363.P5591470859469001381

`∩[A386062(n+1), A386170(n+1)]`
-/

namespace A087363.P5591470859469001381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386062 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386170 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087363.P5591470859469001381

/-! ## A087363.P8250451054887309458

`∩[A386170(n+1), A386178(n+1)]`
-/

namespace A087363.P8250451054887309458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386170 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386178 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087363.P8250451054887309458

/-! ## A087363.P16737110488759372712

`∩[A386170(n+1), A386181(n+1)]`
-/

namespace A087363.P16737110488759372712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386170 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386181 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087363.P16737110488759372712

/-! ## A087363.P4951660786173835889

`∩[A386062(n+1), A386182(n+1)]`
-/

namespace A087363.P4951660786173835889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386062 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386182 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087363.P4951660786173835889

/-! ## A087363.P3007255360651165298

`∩[A386170(n+1), A386182(n+1)]`
-/

namespace A087363.P3007255360651165298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386170 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386182 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087363.P3007255360651165298

/-! ## A087363.P290149887452296346

`∩[A386178(n+1), A386182(n+1)]`
-/

namespace A087363.P290149887452296346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386178 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386182 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087363.P290149887452296346

/-! ## A087363.P17995026932815009783

`∩[A019546(n+1), A386062(n+1)]`
-/

namespace A087363.P17995026932815009783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019546 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386062 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087363.P17995026932815009783

/-! ## A087363.P12207979111665312802

`∩[A019546(n+1), A386111(n+1)]`
-/

namespace A087363.P12207979111665312802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019546 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386111 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087363.P12207979111665312802

/-! ## A087363.P412720704014720486

`∩[A019546(n+1), A386170(n+1)]`
-/

namespace A087363.P412720704014720486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019546 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386170 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087363.P412720704014720486

/-! ## A087363.P10375946512533008758

`∩[A019546(n+1), A386178(n+1)]`
-/

namespace A087363.P10375946512533008758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019546 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386178 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087363.P10375946512533008758

/-! ## A087363.P4154167712876590980

`∩[A019546(n+1), A386181(n+1)]`
-/

namespace A087363.P4154167712876590980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019546 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386181 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087363.P4154167712876590980

/-! ## A087363.P13103740115445439333

`∩[A019546(n+1), A386182(n+1)]`
-/

namespace A087363.P13103740115445439333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019546 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386182 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087363.P13103740115445439333

/-! ## A087363.P9942723703048038126

`∩[A386062(n+1), A386111(n+1)]`
-/

namespace A087363.P9942723703048038126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386062 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386111 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087363.P9942723703048038126

/-! ## A087363.P5412807789787217839

`∩[A386111(n+1), A386170(n+1)]`
-/

namespace A087363.P5412807789787217839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386111 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386170 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087363.P5412807789787217839

/-! ## A087363.P1280737555179301039

`∩[A386111(n+1), A386178(n+1)]`
-/

namespace A087363.P1280737555179301039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386111 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386178 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087363.P1280737555179301039

/-! ## A087363.P16465075997649310728

`∩[A386111(n+1), A386181(n+1)]`
-/

namespace A087363.P16465075997649310728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386111 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386181 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087363.P16465075997649310728

/-! ## A087363.P9402792088037490444

`∩[A386111(n+1), A386182(n+1)]`
-/

namespace A087363.P9402792088037490444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386111 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386182 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087363.P9402792088037490444

/-!
# A087364: Smallest palindromic prime built using the palindromes with odd number of digits as central digits.

The programs for A087364, there is no canonical definition to state claims against.
-/

/-! ## A087364.P5663325971250590491

`A256048(A056525(n+1)%A128945(n+1))`
-/

namespace A087364.P5663325971250590491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256048 (Int.tmod (A056525 (n + 1)) (A128945 (n + 1))).toNat

end

end A087364.P5663325971250590491

/-! ## A087364.P17733708436268708987

`A256048(A056525(n+1)%A303500(n))`
-/

namespace A087364.P17733708436268708987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256048 (Int.tmod (A056525 (n + 1)) (A303500 n)).toNat

end

end A087364.P17733708436268708987

/-!
# A087365: Smallest palindrome divisible by n^n, or 0 if none exists.

The programs for A087365, there is no canonical definition to state claims against.
-/

/-! ## A087365.P7801261491261896912

`record[A236961(n)]*A087366(n+1)`
-/

namespace A087365.P7801261491261896912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236961 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A087366 (n + 1)

end

end A087365.P7801261491261896912

/-! ## A087365.P14458010592195123305

`A087366(n+1)*A236961(∑[n+1])`
-/

namespace A087365.P14458010592195123305
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087366 (n + 1) * A236961 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A087365.P14458010592195123305

/-! ## A087365.P5865414802427858732

`record[A057075(n+1)]*A087366(n+1)`
-/

namespace A087365.P5865414802427858732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057075 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A087366 (n + 1)

end

end A087365.P5865414802427858732

/-! ## A087365.P9827579846353586192

`record[A247026(n)]*A087366(n+1)`
-/

namespace A087365.P9827579846353586192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247026 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A087366 (n + 1)

end

end A087365.P9827579846353586192

/-! ## A087365.P1057457799808765257

`record[A344658(n)]*A087366(n+1)`
-/

namespace A087365.P1057457799808765257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344658 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A087366 (n + 1)

end

end A087365.P1057457799808765257

/-!
# A087366: Smallest k such that k*n^n is a palindrome, or 0 if none exists.

The programs for A087366, there is no canonical definition to state claims against.
-/

/-! ## A087366.P8943666474749378228

`A087365(n+1)/(n+1)^(n+1)`
-/

namespace A087366.P8943666474749378228
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087365 (n + 1) : ℚ) / ((n + 1) ^ (n + 1) : ℚ)

end

end A087366.P8943666474749378228

/-!
# A087367: Lesser twin primes whose digits are primes.

The programs for A087367, there is no canonical definition to state claims against.
-/

/-! ## A087367.P13563193522465225863

`∩[A001359(n+1), A019546(n+1)]`
-/

namespace A087367.P13563193522465225863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019546 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087367.P13563193522465225863

/-! ## A087367.P11600760373121794401

`∩[A001359(n+1), A062087(n+1)]`
-/

namespace A087367.P11600760373121794401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062087 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087367.P11600760373121794401

/-! ## A087367.P4406478251442884957

`∩[A001359(n+1), A046034(n+1)]`
-/

namespace A087367.P4406478251442884957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046034 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087367.P4406478251442884957

/-! ## A087367.P13059153947738171073

`p?[A019546(n+1)+2]-2`
-/

namespace A087367.P13059153947738171073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019546 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 2

end

end A087367.P13059153947738171073

/-! ## A087367.P14601457817562112644

`∩[A001838(n+1), A019546(n+1)]`
-/

namespace A087367.P14601457817562112644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001838 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019546 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087367.P14601457817562112644

/-!
# A087368: Prime-indexed primes (PIPs) whose digits are all primes.

The programs for A087368, there is no canonical definition to state claims against.
-/

/-! ## A087368.P16316869001603910509

`∩[A006450(n+1), A019546(n+1)]`
-/

namespace A087368.P16316869001603910509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019546 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087368.P16316869001603910509

/-! ## A087368.P142134803849929609

`∩[A006450(n+1), A062087(n+1)]`
-/

namespace A087368.P142134803849929609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062087 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087368.P142134803849929609

/-! ## A087368.P3172824409520118318

`∩[A006450(n+1), A046034(n+1)]`
-/

namespace A087368.P3172824409520118318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046034 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087368.P3172824409520118318

/-! ## A087368.P6973498511281540192

`∩[A019546(n+1), A302596(n+1)]`
-/

namespace A087368.P6973498511281540192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019546 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302596 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087368.P6973498511281540192

/-! ## A087368.P3602280997582871903

`∩[A062087(n+1), A302596(n+1)]`
-/

namespace A087368.P3602280997582871903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062087 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302596 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087368.P3602280997582871903

/-!
# A087369: Smallest palindromic square multiple of the n-th palindrome.

The programs for A087369, there is no canonical definition to state claims against.
-/

/-! ## A087369.P13313424072613814691

`A111443(A195686(n))`
-/

namespace A087369.P13313424072613814691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111443 (A195686 n).toNat

end

end A087369.P13313424072613814691

/-!
# A087370: Numbers n such that 3n - 1 is a prime.

The programs for A087370, the canonical program `A087370.P13081478273326354661` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087370 has offset 1).

The definition of A087370 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A087370.P13081478273326354661

`A024893(n+1)+1`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A087370

/-- `A024893(n+1)+1` -/
def P13081478273326354661.Spec : Prop :=
  ∀ n, P13081478273326354661.a n = A087370 (n + 1)

theorem P13081478273326354661.correct : P13081478273326354661.Spec := by
  intro n
  simp only [A087370, Nat.add_sub_cancel]

end A087370

/-! ## A087370.P847855552149614519

`A088879(n+1)+2`
-/

namespace A087370.P847855552149614519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088879 (n + 1) + 2

end

end A087370.P847855552149614519

namespace A087370

/-- `A088879(n+1)+2` -/
def P847855552149614519.Spec : Prop :=
  ∀ n, P847855552149614519.a n = A087370 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P847855552149614519.correct : P847855552149614519.Spec := by
  intro n
  simp only [A087370, Nat.add_sub_cancel, A087370.P847855552149614519.a, A087370.P13081478273326354661.a, A024893, A024893.P13828910964466952161.a, A088879, A088879.P17861856931991418043.a, A003627, A003627.P15428665616045919031.f1, A003627.P15428665616045919031.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A087370

/-! ## A087370.P228920344288005238

`(p?[3*n-1]+1)/3`
-/

namespace A087370.P228920344288005238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1 : ℚ) / 3

end

end A087370.P228920344288005238

namespace A087370

/-- `(p?[3*n-1]+1)/3` -/
def P228920344288005238.Spec : Prop :=
  ∀ n, P228920344288005238.a n = (A087370 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P228920344288005238.correct : P228920344288005238.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087370] [A087370.P228920344288005238.f1, A087370.P228920344288005238.a, A087370.P13081478273326354661.a] [A024893, A024893.P13828910964466952161.a, A003627, A003627.P15428665616045919031.f1, A003627.P15428665616045919031.a]

end A087370

/-! ## A087370.P10213750288017011940

`A228121(1+n)-1`
-/

namespace A087370.P10213750288017011940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228121 (1 + n) - 1

end

end A087370.P10213750288017011940

namespace A087370

/-- `A228121(1+n)-1` -/
def P10213750288017011940.Spec : Prop :=
  ∀ n, P10213750288017011940.a n = A087370 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10213750288017011940.correct : P10213750288017011940.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087370] [A087370.P10213750288017011940.a, A087370.P13081478273326354661.a] [A024893, A024893.P13828910964466952161.a, A228121, A228121.P1458711502036451659.a, A003627, A003627.P15428665616045919031.f1, A003627.P15428665616045919031.a]

end A087370

/-! ## A087370.P11228474387234494211

`ceil(A034934(n+1)/2)`
-/

namespace A087370.P11228474387234494211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A034934 (n + 1) : ℚ) / 2⌉

end

end A087370.P11228474387234494211

namespace A087370

/-- `ceil(A034934(n+1)/2)` -/
def P11228474387234494211.Spec : Prop :=
  ∀ n, P11228474387234494211.a n = A087370 (n + 1)

end A087370

/-! ## A087370.P5184864869075386417

`ceil(A003627(n+1)/3)`
-/

namespace A087370.P5184864869075386417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A003627 (n + 1) : ℚ) / 3⌉

end

end A087370.P5184864869075386417

namespace A087370

/-- `ceil(A003627(n+1)/3)` -/
def P5184864869075386417.Spec : Prop :=
  ∀ n, P5184864869075386417.a n = A087370 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5184864869075386417.correct : P5184864869075386417.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087370] [A087370.P5184864869075386417.a, A087370.P13081478273326354661.a] [A003627, A003627.P15428665616045919031.f1, A003627.P15428665616045919031.a, A024893, A024893.P13828910964466952161.a]

end A087370

/-! ## A087370.P8074665177732704787

`ceil(A112774(n+1)/6)`
-/

namespace A087370.P8074665177732704787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A112774 (n + 1) : ℚ) / 6⌉

end

end A087370.P8074665177732704787

namespace A087370

/-- `ceil(A112774(n+1)/6)` -/
def P8074665177732704787.Spec : Prop :=
  ∀ n, P8074665177732704787.a n = A087370 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8074665177732704787.correct : P8074665177732704787.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087370] [A087370.P8074665177732704787.a, A087370.P13081478273326354661.a] [A024893, A024893.P13828910964466952161.a, A112774, A112774.P17976456391943950983.a, A003627, A003627.P15428665616045919031.f1, A003627.P15428665616045919031.a]

end A087370

/-! ## A087370.P3572913464157451721

`A003627(n+1)-A034934(n+1)`
-/

namespace A087370.P3572913464157451721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003627 (n + 1) - A034934 (n + 1)

end

end A087370.P3572913464157451721

namespace A087370

/-- `A003627(n+1)-A034934(n+1)` -/
def P3572913464157451721.Spec : Prop :=
  ∀ n, P3572913464157451721.a n = A087370 (n + 1)

end A087370

/-! ## A087370.P13445580786235359614

`record[A228121(A133310(n))-1]`
-/

namespace A087370.P13445580786235359614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228121 (A133310 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087370.P13445580786235359614

namespace A087370

/-- `record[A228121(A133310(n))-1]` -/
def P13445580786235359614.Spec : Prop :=
  ∀ n, P13445580786235359614.a n = A087370 (n + 1)

end A087370

/-! ## A087370.P5121711707903791441

`A283419(A091177(n+1))`
-/

namespace A087370.P5121711707903791441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283419 (A091177 (n + 1)).toNat

end

end A087370.P5121711707903791441

namespace A087370

/-- `A283419(A091177(n+1))` -/
def P5121711707903791441.Spec : Prop :=
  ∀ n, P5121711707903791441.a n = A087370 (n + 1)

end A087370

/-! ## A087370.P6791699740090623999

`record[(A000040(n+1)+1)/A023585(n+1)]`
-/

namespace A087370.P6791699740090623999
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (n + 1) + 1 : ℚ) / (A023585 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087370.P6791699740090623999

namespace A087370

/-- `record[(A000040(n+1)+1)/A023585(n+1)]` -/
def P6791699740090623999.Spec : Prop :=
  ∀ n, P6791699740090623999.a n = (A087370 (n + 1) : ℚ)

end A087370

/-! ## A087370.P10562459090852380182

`A000040(A091177(n+1))-A034934(n+1)`
-/

namespace A087370.P10562459090852380182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A091177 (n + 1)).toNat - A034934 (n + 1)

end

end A087370.P10562459090852380182

namespace A087370

/-- `A000040(A091177(n+1))-A034934(n+1)` -/
def P10562459090852380182.Spec : Prop :=
  ∀ n, P10562459090852380182.a n = A087370 (n + 1)

end A087370

/-! ## A087370.P8401705045833618258

`eq[1, A001222(3*n+2)]+1`
-/

namespace A087370.P8401705045833618258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (3 * n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A087370.P8401705045833618258

namespace A087370

/-- `eq[1, A001222(3*n+2)]+1` -/
def P8401705045833618258.Spec : Prop :=
  ∀ n, (P8401705045833618258.a n : ℤ) = A087370 (n + 1)

end A087370

/-! ## A087370.P18172169843012146411

`eq[2, A000005(3*n+2)]+1`
-/

namespace A087370.P18172169843012146411
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (3 * n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A087370.P18172169843012146411

namespace A087370

/-- `eq[2, A000005(3*n+2)]+1` -/
def P18172169843012146411.Spec : Prop :=
  ∀ n, (P18172169843012146411.a n : ℤ) = A087370 (n + 1)

end A087370

/-! ## A087370.P7711675717825811658

`lt[n, A020639(3*n+2)]+1`
-/

namespace A087370.P7711675717825811658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (3 * n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A087370.P7711675717825811658

namespace A087370

/-- `lt[n, A020639(3*n+2)]+1` -/
def P7711675717825811658.Spec : Prop :=
  ∀ n, (P7711675717825811658.a n : ℤ) = A087370 (n + 1)

end A087370

/-! ## A087370.P3530243467388451371

`record[A000010(3*n+2)-2*n]`
-/

namespace A087370.P3530243467388451371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (3 * n + 2) - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087370.P3530243467388451371

namespace A087370

/-- `record[A000010(3*n+2)-2*n]` -/
def P3530243467388451371.Spec : Prop :=
  ∀ n, P3530243467388451371.a n = A087370 (n + 1)

end A087370

/-! ## A087370.P2056110488144056262

`lt[2*n, A006530(3*n+2)]+1`
-/

namespace A087370.P2056110488144056262
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (3 * n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A087370.P2056110488144056262

namespace A087370

/-- `lt[2*n, A006530(3*n+2)]+1` -/
def P2056110488144056262.Spec : Prop :=
  ∀ n, (P2056110488144056262.a n : ℤ) = A087370 (n + 1)

end A087370

/-! ## A087370.P3548497281839310123

`eq[1, A337135(3*n+2)]+1`
-/

namespace A087370.P3548497281839310123
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337135 (3 * n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A087370.P3548497281839310123

namespace A087370

/-- `eq[1, A337135(3*n+2)]+1` -/
def P3548497281839310123.Spec : Prop :=
  ∀ n, (P3548497281839310123.a n : ℤ) = A087370 (n + 1)

end A087370

/-! ## A087370.P769892177649009890

`A033686(eq[n+1, A033686(n)])`
-/

namespace A087370.P769892177649009890
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033686 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033686 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A087370.P769892177649009890

namespace A087370

/-- `A033686(eq[n+1, A033686(n)])` -/
def P769892177649009890.Spec : Prop :=
  ∀ n, P769892177649009890.a n = A087370 (n + 1)

end A087370

/-! ## A087370.P6476968132555258463

`eq[1, ∑{e}[2*n+n-1, #]]`
-/

namespace A087370.P6476968132555258463
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) + ((n : ℤ) - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, Nat.factorization (f3 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A087370.P6476968132555258463

namespace A087370

/-- `eq[1, ∑{e}[2*n+n-1, #]]` -/
def P6476968132555258463.Spec : Prop :=
  ∀ n, (P6476968132555258463.a n : ℤ) = A087370 (n + 1)

end A087370

/-!
# A087371: Smallest k such that 10^k + 2n-1 is a prime >10, or 0 if no such k exists. Index of the smallest power of 10 which when increased by the n-th odd number yields a prime.

The programs for A087371, there is no canonical definition to state claims against.
-/

/-! ## A087371.P9020421428217118085

`A024940(A007953(n))%A376842(2*(n+3))`
-/

namespace A087371.P9020421428217118085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A024940 (A007953 n).toNat) (A376842 (2 * (n + 3)))

end

end A087371.P9020421428217118085

/-! ## A087371.P2575175079591288589

`and(A057856(n+5), A141523(A331569(n)))`
-/

namespace A087371.P2575175079591288589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A057856 (n + 5)) (A141523 (A331569 n).toNat)

end

end A087371.P2575175079591288589

/-! ## A087371.P18386579112279495436

`A058064(A058071(n+2))^A058064(n+5)`
-/

namespace A087371.P18386579112279495436
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A058064 (A058071 (n + 2)).toNat : ℚ) ^ (A058064 (n + 5) : ℤ)

end

end A087371.P18386579112279495436

/-! ## A087371.P17265726249030736106

`val(A167617(2*(n+2)), A285528(A007318(n)))`
-/

namespace A087371.P17265726249030736106
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A167617 (2 * (n + 2))).toNat (A285528 (A007318 n).toNat).toNat

end

end A087371.P17265726249030736106

/-! ## A087371.P14635166443409505887

`and(A057856(n+5), A367948(A344972(3*n+5)))`
-/

namespace A087371.P14635166443409505887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A057856 (n + 5)) (A367948 (A344972 (3 * n + 5)).toNat)

end

end A087371.P14635166443409505887

/-!
# A087372: Smallest k such that 3^k + 2n is a prime, or 0 if no such k exists. Index of the smallest power of 3 which when increased by the n-th even number yields a prime.

The programs for A087372, there is no canonical definition to state claims against.
-/

/-! ## A087372.P18063860364663649847

`floor(A113604(2*n+5)/A113646(n+4))`
-/

namespace A087372.P18063860364663649847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A113604 (2 * n + 5) : ℚ) / (A113646 (n + 4) : ℚ)⌋

end

end A087372.P18063860364663649847

/-! ## A087372.P213676496759510001

`A087508(A052126(2*n+5)%A077797(2*n+1))`
-/

namespace A087372.P213676496759510001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087508 (Int.tmod (A052126 (2 * n + 5)) (A077797 (2 * n + 1))).toNat

end

end A087372.P213676496759510001

/-! ## A087372.P7362992180038763191

`A138066(n+2)%A038567(A333627(3*n+4))`
-/

namespace A087372.P7362992180038763191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A138066 (n + 2)) (A038567 (A333627 (3 * n + 4)).toNat)

end

end A087372.P7362992180038763191

/-! ## A087372.P6591415352380085829

`A174981(C(A052307(2*n+3), A010142(n+4)))`
-/

namespace A087372.P6591415352380085829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174981 (Nat.choose (A052307 (2 * n + 3)).toNat (A010142 (n + 4)).toNat)

end

end A087372.P6591415352380085829

/-!
# A087373: Twin-prime-indexed primes (TWIPS): members of a pair of twin primes whose prime index is also a member of a pair of twin primes.

The programs for A087373, there is no canonical definition to state claims against.
-/

/-! ## A087373.P5188415080081327840

`A120426(A087382(n+3))`
-/

namespace A087373.P5188415080081327840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120426 (A087382 (n + 3)).toNat

end

end A087373.P5188415080081327840

/-! ## A087373.P9798228336722444931

`A000040(A087382(n+3))`
-/

namespace A087373.P9798228336722444931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A087382 (n + 3)).toNat

end

end A087373.P9798228336722444931

/-! ## A087373.P724420550807481486

`A006005(∩[A001097(n+1), A334142(n+1)])`
-/

namespace A087373.P724420550807481486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001097 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334142 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A087373.P724420550807481486

/-! ## A087373.P698920833216500939

`record[A163646(A163646(n+1))]`
-/

namespace A087373.P698920833216500939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163646 (A163646 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087373.P698920833216500939

/-! ## A087373.P4377912951849103564

`filter[A316091(n+2), A164292(#)]`
-/

namespace A087373.P4377912951849103564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316091 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A164292 (f1 j).toNat = 1) n)

end

end A087373.P4377912951849103564

/-!
# A087374: Smallest square >= n!.

The programs for A087374, there is no canonical definition to state claims against.
-/

/-! ## A087374.P6265099340951022664

`ceil(sqrt((1+n)!))²`
-/

namespace A087374.P6265099340951022664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (Nat.factorial (1 + n) : ℝ)⌉ ^ 2

end

end A087374.P6265099340951022664

/-! ## A087374.P13617367226927340244

`ceil(∏[sqrt(1+n)])²`
-/

namespace A087374.P13617367226927340244
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (1 + n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∏ j ∈ Finset.range (n + 1), f1 j⌉ ^ 2

end

end A087374.P13617367226927340244

/-! ## A087374.P3952604858515237544

`ceil(sqrt((1+n)!))^2`
-/

namespace A087374.P3952604858515237544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (Nat.factorial (1 + n) : ℝ)⌉ ^ 2

end

end A087374.P3952604858515237544

/-! ## A087374.P3119470237646204267

`ceil(sqrt((n+1)!))*ceil(sqrt((n+1)!))`
-/

namespace A087374.P3119470237646204267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (Nat.factorial (n + 1) : ℝ)⌉ * ⌈Real.sqrt (Nat.factorial (n + 1) : ℝ)⌉

end

end A087374.P3119470237646204267

/-! ## A087374.P7983313493892936115

`∏[ratio[A055228(n)]²]`
-/

namespace A087374.P7983313493892936115
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055228 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f2 (n + 1) : ℚ) / (f2 n : ℚ)) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A087374.P7983313493892936115

/-! ## A087374.P6381657610239018598

`A055228(n+1)^2`
-/

namespace A087374.P6381657610239018598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055228 (n + 1) ^ 2

end

end A087374.P6381657610239018598

/-! ## A087374.P9703465661941837954

`A068869(n+1)+A000142(n+1)`
-/

namespace A087374.P9703465661941837954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068869 (n + 1) + A000142 (n + 1)

end

end A087374.P9703465661941837954

/-!
# A087375: Smallest n-th power > n!.

The programs for A087375, there is no canonical definition to state claims against.
-/

/-! ## A087375.P1507574961237352252

`(floor(exp(∑[log(n+1)]/(n+1)))+1)^(n+1)`
-/

namespace A087375.P1507574961237352252
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (n + 1 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (⌊Real.exp ((∑ j ∈ Finset.range (n + 1), f1 j) / (n + 1 : ℝ))⌋ + 1) ^ (n + 1)

end

end A087375.P1507574961237352252

/-! ## A087375.P1663325143888539212

`A000007(n)+A214046(n+1)^(n+1)`
-/

namespace A087375.P1663325143888539212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + A214046 (n + 1) ^ (n + 1)

end

end A087375.P1663325143888539212

/-! ## A087375.P15945842024386341847

`A000007(n)+(A061375(n+1)+A057427(n))^(n+1)`
-/

namespace A087375.P15945842024386341847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (A061375 (n + 1) + A057427 n) ^ (n + 1)

end

end A087375.P15945842024386341847

/-! ## A087375.P1145685484947001728

`A000007(n)+(A061375(n+1)-A057428(n))^(n+1)`
-/

namespace A087375.P1145685484947001728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (A061375 (n + 1) - A057428 n) ^ (n + 1)

end

end A087375.P1145685484947001728

/-! ## A087375.P5863880814456653714

`record[A316843(A316843(n+2))^A065120(2*n+3)]`
-/

namespace A087375.P5863880814456653714
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A316843 (A316843 (n + 2)).toNat : ℚ) ^ (A065120 (2 * n + 3) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087375.P5863880814456653714

/-!
# A087376: Leading diagonal of A087377.

The programs for A087376, there is no canonical definition to state claims against.
-/

/-! ## A087376.P208274688976909949

`(A077317(1+n)-1)/(1+n)`
-/

namespace A087376.P208274688976909949
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077317 (1 + n) - 1 : ℚ) / (1 + n : ℚ)

end

end A087376.P208274688976909949

/-! ## A087376.P16921089445804825168

`floor(A077317(n+1)/A254667(n+1))`
-/

namespace A087376.P16921089445804825168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A077317 (n + 1) : ℚ) / (A254667 (n + 1) : ℚ)⌋

end

end A087376.P16921089445804825168

/-! ## A087376.P14189794008071125904

`A087377(∑[1+n])`
-/

namespace A087376.P14189794008071125904
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087377 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A087376.P14189794008071125904

/-! ## A087376.P2947326975702876723

`(A077316(A000096(n)+1)-1)/(n+1)`
-/

namespace A087376.P2947326975702876723
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077316 (A000096 n + 1).toNat - 1 : ℚ) / (n + 1 : ℚ)

end

end A087376.P2947326975702876723

/-! ## A087376.P10473292622990761381

`A000010(A077317(n+1))/(n+1)`
-/

namespace A087376.P10473292622990761381
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (A077317 (n + 1)).toNat : ℚ) / (n + 1 : ℚ)

end

end A087376.P10473292622990761381

/-! ## A087376.P15481861045038694900

`A000010(A077316(∑[n+1]))/(n+1)`
-/

namespace A087376.P15481861045038694900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (A077316 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat : ℚ) / (n + 1 : ℚ)

end

end A087376.P15481861045038694900

/-!
# A087377: Triangle read by rows: n-th row contains n smallest numbers k (say) such that nk+1 is a prime.

The programs for A087377, there is no canonical definition to state claims against.
-/

/-! ## A087377.P5113911388442540063

`(A077316(n+1)-1)/A002024(n+1)`
-/

namespace A087377.P5113911388442540063
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077316 (n + 1) - 1 : ℚ) / (A002024 (n + 1) : ℚ)

end

end A087377.P5113911388442540063

/-! ## A087377.P12926259944902419501

`A000010(A077316(1+n))/∑[A010054(n)]`
-/

namespace A087377.P12926259944902419501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (A077316 (1 + n)).toNat : ℚ) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ)

end

end A087377.P12926259944902419501

/-! ## A087377.P18350419177916327439

`A000010(A077316(n+1))/A002024(n+1)`
-/

namespace A087377.P18350419177916327439
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (A077316 (n + 1)).toNat : ℚ) / (A002024 (n + 1) : ℚ)

end

end A087377.P18350419177916327439

/-! ## A087377.P6467568584726657643

`A000010(A077316(n+1))/(A003056(n)+1)`
-/

namespace A087377.P6467568584726657643
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (A077316 (n + 1)).toNat : ℚ) / (A003056 n + 1 : ℚ)

end

end A087377.P6467568584726657643

/-! ## A087377.P6848417602014119093

`A000010(A077316(n+1))/sqrt(A093995(n+1))`
-/

namespace A087377.P6848417602014119093
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A000010 (A077316 (n + 1)).toNat : ℝ) / Real.sqrt (A093995 (n + 1) : ℝ)

end

end A087377.P6848417602014119093

/-! ## A087377.P8606180335684894788

`A063994(A077316(n+1))/A002024(A000027(n+1))`
-/

namespace A087377.P8606180335684894788
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063994 (A077316 (n + 1)).toNat : ℚ) / (A002024 (A000027 (n + 1)).toNat : ℚ)

end

end A087377.P8606180335684894788

/-! ## A087377.P16986392868680215892

`A000010(A077316(n+1))/A000005(A137688(n))`
-/

namespace A087377.P16986392868680215892
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (A077316 (n + 1)).toNat : ℚ) / (A000005 (A137688 n).toNat : ℚ)

end

end A087377.P16986392868680215892

/-! ## A087377.P11261568305584345691

`A344006(A002024(n+1)*A077316(n+1))`
-/

namespace A087377.P11261568305584345691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344006 (A002024 (n + 1) * A077316 (n + 1)).toNat

end

end A087377.P11261568305584345691

/-!
# A087378: Smallest k such that both k-n and k+n are primes and there are no primes between them.

The programs for A087378, there is no canonical definition to state claims against.
-/

/-! ## A087378.P13214480257881772922

`A000230(n)+n`
-/

namespace A087378.P13214480257881772922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000230 n + (n : ℤ)

end

end A087378.P13214480257881772922

/-! ## A087378.P8231287175187871474

`A045881(n)+n+1-a(floor(1/(n+1)))` with `a(0)=2`
-/

namespace A087378.P8231287175187871474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A045881 n + (n + 1 : ℤ) - a ⌊1 / (n + 1 : ℚ)⌋.toNat

end

end A087378.P8231287175187871474

/-! ## A087378.P12069817568543495499

`A045881(A028310(n))-C(2, C(2, n²))+n`
-/

namespace A087378.P12069817568543495499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045881 (A028310 n).toNat - (Nat.choose 2 (Nat.choose 2 (n ^ 2)) : ℤ) + (n : ℤ)

end

end A087378.P12069817568543495499

/-! ## A087378.P1635869202805315070

`A008619(A005408(n))-(1-A000230(n))`
-/

namespace A087378.P1635869202805315070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A005408 n).toNat - (1 - A000230 n)

end

end A087378.P1635869202805315070

/-! ## A087378.P18084868273291964806

`A045881(A028310(n))+n-A054977(n)`
-/

namespace A087378.P18084868273291964806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045881 (A028310 n).toNat + ((n : ℤ) - A054977 n)

end

end A087378.P18084868273291964806

/-! ## A087378.P6628013735124513554

`A151800(n)-(A013632(n)-A000230(n))`
-/

namespace A087378.P6628013735124513554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 n - (A013632 n - A000230 n)

end

end A087378.P6628013735124513554

/-! ## A087378.P14791582724252985597

`A174350(A179865(n+1))+n-A000007(n)`
-/

namespace A087378.P14791582724252985597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174350 (A179865 (n + 1)).toNat + ((n : ℤ) - A000007 n)

end

end A087378.P14791582724252985597

/-!
# A087379: Beginning with 2, primes such that the difference between two successive terms is a distinct composite number.

The programs for A087379, there is no canonical definition to state claims against.
-/

/-! ## A087379.P7559581642042787537

`∑[A068632(n)]`
-/

namespace A087379.P7559581642042787537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068632 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087379.P7559581642042787537

/-! ## A087379.P14612319229239250426

`A000010(a(n-1))+A068632(n)+1` with `a(0)=2`
-/

namespace A087379.P14612319229239250426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A000010 (a (n - 1)).toNat + (A068632 n + 1)

end

end A087379.P14612319229239250426

/-! ## A087379.P9587680387814603954

`A006530(A068632(n)+a(n-1))` with `a(0)=2`
-/

namespace A087379.P9587680387814603954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A006530 (A068632 n + a (n - 1)).toNat

end

end A087379.P9587680387814603954

/-! ## A087379.P3000599348658258635

`A080305(A068632(n)+a(n-1))` with `a(0)=2`
-/

namespace A087379.P3000599348658258635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A080305 (A068632 n + a (n - 1)).toNat

end

end A087379.P3000599348658258635

/-! ## A087379.P1990134591661688969

`A157488(a(n-1))+A068632(n)` with `a(0)=2`
-/

namespace A087379.P1990134591661688969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A157488 (a (n - 1)).toNat + A068632 n

end

end A087379.P1990134591661688969

/-! ## A087379.P12371700408715318224

`A183091(a(n-1))+A068632(n)` with `a(0)=2`
-/

namespace A087379.P12371700408715318224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A183091 (a (n - 1)).toNat + A068632 n

end

end A087379.P12371700408715318224

/-! ## A087379.P7301648122501591859

`A026741(A068632(n)+a(n-1))` with `a(0)=2`
-/

namespace A087379.P7301648122501591859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A026741 (A068632 n + a (n - 1)).toNat

end

end A087379.P7301648122501591859

/-! ## A087379.P15604094558511010581

`A091684(A068632(n)+a(n-1))` with `a(0)=2`
-/

namespace A087379.P15604094558511010581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A091684 (A068632 n + a (n - 1)).toNat

end

end A087379.P15604094558511010581

/-! ## A087379.P9551174578642233539

`A129527(A068632(n)+a(n-1))` with `a(0)=2`
-/

namespace A087379.P9551174578642233539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A129527 (A068632 n + a (n - 1)).toNat

end

end A087379.P9551174578642233539

/-! ## A087379.P12853551155787892550

`A250245(a(n-1))+A068632(n)` with `a(0)=2`
-/

namespace A087379.P12853551155787892550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A250245 (a (n - 1)).toNat + A068632 n

end

end A087379.P12853551155787892550

/-!
# A087380: Let Pricom(n) be defined as the number obtained by replacing each prime digit (2,3,5,7) of n with a '0' and a composite digit (0,4,6,8,9) with a '1' . A 1 remains the same. a(n) = Pricom(n).

The programs for A087380, there is no canonical definition to state claims against.
-/

/-! ## A087380.P1347857031865220422

`A103181(A167678(1+n))`
-/

namespace A087380.P1347857031865220422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103181 (A167678 (1 + n)).toNat

end

end A087380.P1347857031865220422

/-! ## A087380.P14602532612968241584

`A106747(A167677(1+n))`
-/

namespace A087380.P14602532612968241584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106747 (A167677 (1 + n)).toNat

end

end A087380.P14602532612968241584

/-! ## A087380.P7240276821102018645

`A087381(2*A167678(n+1))`
-/

namespace A087380.P7240276821102018645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087381 (2 * A167678 (n + 1)).toNat

end

end A087380.P7240276821102018645

/-! ## A087380.P16629085207063339728

`A167677(A167677(n+1)+24)-11`
-/

namespace A087380.P16629085207063339728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167677 (A167677 (n + 1) + 24).toNat - 11

end

end A087380.P16629085207063339728

/-! ## A087380.P8621021603838619494

`A136400(A167677(n+1)-A136400(n))`
-/

namespace A087380.P8621021603838619494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136400 (A167677 (n + 1) - A136400 n).toNat

end

end A087380.P8621021603838619494

/-! ## A087380.P2168090009275180301

`A065031(2*A065031(n+1))-A167678(n+1)`
-/

namespace A087380.P2168090009275180301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065031 (2 * A065031 (n + 1)).toNat - A167678 (n + 1)

end

end A087380.P2168090009275180301

/-!
# A087381: Let Compri(n) be the number obtained by replacing each prime digit (2,3,5,7) of n with a '1' and a composite digit( 0,4,6,8,9) with a '0'. A 1 remains the same. a(n) = Compri(n).

The programs for A087381, there is no canonical definition to state claims against.
-/

/-! ## A087381.P5718560595280095864

`A103181(A222233(1+n))`
-/

namespace A087381.P5718560595280095864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103181 (A222233 (1 + n)).toNat

end

end A087381.P5718560595280095864

/-! ## A087381.P16056152620181114118

`A167678(A216556(n))-A136400(n)`
-/

namespace A087381.P16056152620181114118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167678 (A216556 n).toNat - A136400 n

end

end A087381.P16056152620181114118

/-! ## A087381.P3290250638180661450

`A167678(A216556(n))+A235049(n)-n`
-/

namespace A087381.P3290250638180661450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167678 (A216556 n).toNat + (A235049 n - (n : ℤ))

end

end A087381.P3290250638180661450

/-! ## A087381.P8639287072999440759

`A063543(n+1)+A000035(A066313(n+1))`
-/

namespace A087381.P8639287072999440759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063543 (n + 1) + A000035 (A066313 (n + 1)).toNat

end

end A087381.P8639287072999440759

/-!
# A087382: Twin prime indices of primes forming a twin prime member.

The programs for A087382, the canonical program `A087382.P14544232088826685932` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087382 has offset 3).

The definition of A087382 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 272 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A087382.P14544232088826685932

`∩[A001097(n+1), A334142(n+1)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A087382

/-- `∩[A001097(n+1), A334142(n+1)]` -/
def P14544232088826685932.Spec : Prop :=
  ∀ n, (P14544232088826685932.a n : ℤ) = A087382 (n + 3)

theorem P14544232088826685932.correct : P14544232088826685932.Spec := by
  intro n
  simp only [A087382, Nat.add_sub_cancel]

end A087382

/-! ## A087382.P10422197984149308421

`filter[A001097(n+1), A046929(#)]`
-/

namespace A087382.P10422197984149308421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001097 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A046929 (f1 j).toNat = 1) n)

end

end A087382.P10422197984149308421

namespace A087382

/-- `filter[A001097(n+1), A046929(#)]` -/
def P10422197984149308421.Spec : Prop :=
  ∀ n, P10422197984149308421.a n = A087382 (n + 3)

end A087382

/-! ## A087382.P7188406290012649481

`filter[A334142(n+1), A164292(#)]`
-/

namespace A087382.P7188406290012649481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334142 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A164292 (f1 j).toNat = 1) n)

end

end A087382.P7188406290012649481

namespace A087382

/-- `filter[A334142(n+1), A164292(#)]` -/
def P7188406290012649481.Spec : Prop :=
  ∀ n, P7188406290012649481.a n = A087382 (n + 3)

end A087382

/-! ## A087382.P14269669172095493103

`A000720(A087373(1+n))`
-/

namespace A087382.P14269669172095493103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A087373 (1 + n)).toNat

end

end A087382.P14269669172095493103

namespace A087382

/-- `A000720(A087373(1+n))` -/
def P14269669172095493103.Spec : Prop :=
  ∀ n, P14269669172095493103.a n = A087382 (n + 3)

end A087382

/-! ## A087382.P492203980162110003

`A061395(or(1, A087373(n+1)))`
-/

namespace A087382.P492203980162110003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (Int.lor 1 (A087373 (n + 1))).toNat

end

end A087382.P492203980162110003

namespace A087382

/-- `A061395(or(1, A087373(n+1)))` -/
def P492203980162110003.Spec : Prop :=
  ∀ n, P492203980162110003.a n = A087382 (n + 3)

end A087382

/-! ## A087382.P7389082514083289096

`∑{d}[A087373(n+1), A061395(#)]`
-/

namespace A087382.P7389082514083289096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087373 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A061395 d

end

end A087382.P7389082514083289096

namespace A087382

/-- `∑{d}[A087373(n+1), A061395(#)]` -/
def P7389082514083289096.Spec : Prop :=
  ∀ n, P7389082514083289096.a n = A087382 (n + 3)

end A087382

/-! ## A087382.P2130194530777439713

`A061395(2*A087373(n+1))`
-/

namespace A087382.P2130194530777439713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (2 * A087373 (n + 1)).toNat

end

end A087382.P2130194530777439713

namespace A087382

/-- `A061395(2*A087373(n+1))` -/
def P2130194530777439713.Spec : Prop :=
  ∀ n, P2130194530777439713.a n = A087382 (n + 3)

end A087382

/-! ## A087382.P7627113340136515436

`A066328(2*A087373(n+1))-1`
-/

namespace A087382.P7627113340136515436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066328 (2 * A087373 (n + 1)).toNat - 1

end

end A087382.P7627113340136515436

namespace A087382

/-- `A066328(2*A087373(n+1))-1` -/
def P7627113340136515436.Spec : Prop :=
  ∀ n, P7627113340136515436.a n = A087382 (n + 3)

end A087382

/-!
# A087383: Primes p such that p is a twin prime and prime(prime(p)) is also a twin prime.

The programs for A087383, there is no canonical definition to state claims against.
-/

/-! ## A087383.P9159079216503457562

`A000720(A000720(A087394(n+3)))`
-/

namespace A087383.P9159079216503457562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A000720 (A087394 (n + 3)).toNat).toNat

end

end A087383.P9159079216503457562

/-! ## A087383.P15195279067602195844

`A003963(∑{d}[A087394(n+3), A061395(#)])`
-/

namespace A087383.P15195279067602195844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087394 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (∑ d ∈ Nat.divisors (f1 n).natAbs, A061395 d).toNat

end

end A087383.P15195279067602195844

/-! ## A087383.P9295952479792035861

`A061395(∑{d}[A087394(n+3), A061395(#)])`
-/

namespace A087383.P9295952479792035861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087394 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (∑ d ∈ Nat.divisors (f1 n).natAbs, A061395 d).toNat

end

end A087383.P9295952479792035861

/-! ## A087383.P5952656386462643523

`A064557(A087394(n+3))`
-/

namespace A087383.P5952656386462643523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064557 (A087394 (n + 3)).toNat

end

end A087383.P5952656386462643523

/-!
# A087385: a(n) = smallest prime == 1 (mod T(n)) where T(n) is the n-th triangular number (A000217).

The programs for A087385, there is no canonical definition to state claims against.
-/

/-! ## A087385.P9293885423046084693

`C(n+2, 2)*A034693(C(n+2, 2))+1`
-/

namespace A087385.P9293885423046084693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 2) 2 : ℤ) * A034693 (Nat.choose (n + 2) 2) + 1

end

end A087385.P9293885423046084693

/-! ## A087385.P9876239917699148247

`A034694(∑[1+n])`
-/

namespace A087385.P9876239917699148247
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034694 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A087385.P9876239917699148247

/-! ## A087385.P16773021131934646353

`A000040(A391765(∑[n+1]))`
-/

namespace A087385.P16773021131934646353
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A391765 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A087385.P16773021131934646353

/-! ## A087385.P12608386730436363756

`A086507(A066043(∑[n+1]))`
-/

namespace A087385.P12608386730436363756
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086507 (A066043 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A087385.P12608386730436363756

/-! ## A087385.P4467696728435872628

`A050921(∑[n+1])`
-/

namespace A087385.P4467696728435872628
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050921 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A087385.P4467696728435872628

/-!
# A087386: a(n) = smallest prime == 1 (mod P(n)) where P(n) is the n-th Palindrome.

The programs for A087386, there is no canonical definition to state claims against.
-/

/-! ## A087386.P11703753652984974965

`A034694(A002113(n+2))`
-/

namespace A087386.P11703753652984974965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034694 (A002113 (n + 2)).toNat

end

end A087386.P11703753652984974965

/-! ## A087386.P12950630047148655982

`A050921(A010785(n+1))`
-/

namespace A087386.P12950630047148655982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050921 (A010785 (n + 1)).toNat

end

end A087386.P12950630047148655982

/-!
# A087387: Palindromes in A087386.

The programs for A087387, there is no canonical definition to state claims against.
-/

/-! ## A087387.P15496698185212391171

`filter[A087386(n+1), A136522(#)]`
-/

namespace A087387.P15496698185212391171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087386 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A136522 (f1 j).toNat = 1) n)

end

end A087387.P15496698185212391171

/-! ## A087387.P7471332690477578229

`filter[A034694(A110751(n+1)), A136522(#)]`
-/

namespace A087387.P7471332690477578229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034694 (A110751 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A136522 (f1 j).toNat = 1) n)

end

end A087387.P7471332690477578229

/-! ## A087387.P15172872712445110648

`filter[A034694(A227858(n+1)), A136522(#)]`
-/

namespace A087387.P15172872712445110648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034694 (A227858 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A136522 (f1 j).toNat = 1) n)

end

end A087387.P15172872712445110648

/-! ## A087387.P6178501137550648538

`filter[A034694(A342826(n+1)), A136522(#)]`
-/

namespace A087387.P6178501137550648538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034694 (A342826 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A136522 (f1 j).toNat = 1) n)

end

end A087387.P6178501137550648538

/-! ## A087387.P11762971510334201190

`filter[A034694(A002113(n+2)), A136522(#)]`
-/

namespace A087387.P11762971510334201190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034694 (A002113 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A136522 (f1 j).toNat = 1) n)

end

end A087387.P11762971510334201190

/-!
# A087389: a(1) = 3; a(n+1) is the least prime formed by adding one or more digits to the digit reversal of a(n).

The programs for A087389, there is no canonical definition to state claims against.
-/

/-! ## A087389.P10543214108008247864

`A030665(A004086(a(n-1)))` with `a(0)=3`
-/

namespace A087389.P10543214108008247864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A030665 (A004086 (a (n - 1)).toNat).toNat

end

end A087389.P10543214108008247864

/-!
# A087390: a(1) = 7; a(n+1) is the least prime formed by adding one or more digits to the digit reversal of a(n).

The programs for A087390, there is no canonical definition to state claims against.
-/

/-! ## A087390.P5075042944595127723

`A030665(A004086(a(n-1)))` with `a(0)=7`
-/

namespace A087390.P5075042944595127723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7] fun n a =>
  A030665 (A004086 (a (n - 1)).toNat).toNat

end

end A087390.P5075042944595127723

/-!
# A087391: a(1) = 11; a(n+1) is the least prime formed by adding one or more digits to the digit reversal of a(n).

The programs for A087391, there is no canonical definition to state claims against.
-/

/-! ## A087391.P16720652812730085244

`A090543(n+4)%A001737(A006862(n))`
-/

namespace A087391.P16720652812730085244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A090543 (n + 4)) (A001737 (A006862 n).toNat)

end

end A087391.P16720652812730085244

/-!
# A087392: a(1) = 1, a(n) = smallest multiple of n beginning with the digit reversal of a(n-1).

The programs for A087392, there is no canonical definition to state claims against.
-/

/-! ## A087392.P7355023318795290549

`A231920(A181565(n)-A261298(n+1))`
-/

namespace A087392.P7355023318795290549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231920 (A181565 n - A261298 (n + 1)).toNat

end

end A087392.P7355023318795290549

/-!
# A087393: a(1) = 1, a(n) = smallest number beginning with a(n-1) == 0 (mod n!).

The programs for A087393, there is no canonical definition to state claims against.
-/

/-! ## A087393.P16954491533839338265

`A336401(∑{e}[A144005(2*n+1)+n, #]+1)`
-/

namespace A087393.P16954491533839338265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144005 (2 * n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336401 (∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p + 1)

end

end A087393.P16954491533839338265

/-!
# A087394: Prime(prime(n)) when prime(prime(n)) and n are twin primes.

The programs for A087394, there is no canonical definition to state claims against.
-/

/-! ## A087394.P6706914182048070555

`A006450(A087383(n+1))`
-/

namespace A087394.P6706914182048070555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (A087383 (n + 1)).toNat

end

end A087394.P6706914182048070555

/-! ## A087394.P1441315391926850770

`∩[A001097(n+1), A006450(A001097(n+1))]`
-/

namespace A087394.P1441315391926850770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001097 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (A001097 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087394.P1441315391926850770

/-!
# A087396: Smallest nontrivial multiple of n with each digit occurring with the same frequency >1. By nontrivial we mean a(n) is not a concatenation of n with itself.

The programs for A087396, there is no canonical definition to state claims against.
-/

/-! ## A087396.P3947904841438492240

`A216556(eq[n, A321804(A109613(n))])`
-/

namespace A087396.P3947904841438492240
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321804 (A109613 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216556 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A087396.P3947904841438492240

/-!
# A087397: Smallest triangular number > 1 and == 1 (mod prime(n)).

The programs for A087397, the canonical program `A087397.P4446401010670239055` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087397 has offset 1).

The definition of A087397 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3245 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A087397.P4446401010670239055

`A000217(A000040(n+1)-A107393(2*n))`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A087397

/-- `A000217(A000040(n+1)-A107393(2*n))` -/
def P4446401010670239055.Spec : Prop :=
  ∀ n, P4446401010670239055.a n = A087397 (n + 1)

theorem P4446401010670239055.correct : P4446401010670239055.Spec := by
  intro n
  simp only [A087397, Nat.add_sub_cancel]

end A087397

/-! ## A087397.P8620820379771001137

`A076987(A000040(1+n))`
-/

namespace A087397.P8620820379771001137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076987 (A000040 (1 + n)).toNat

end

end A087397.P8620820379771001137

namespace A087397

/-- `A076987(A000040(1+n))` -/
def P8620820379771001137.Spec : Prop :=
  ∀ n, P8620820379771001137.a n = A087397 (n + 1)

end A087397

/-! ## A087397.P8432663224447570749

`A161680(xor(1, char[1]+A000040(n+1)))`
-/

namespace A087397.P8432663224447570749
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 (Int.xor 1 (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + A000040 (n + 1))).toNat

end

end A087397.P8432663224447570749

namespace A087397

/-- `A161680(xor(1, char[1]+A000040(n+1)))` -/
def P8432663224447570749.Spec : Prop :=
  ∀ n, P8432663224447570749.a n = A087397 (n + 1)

end A087397

/-! ## A087397.P13509716177083540637

`A253145(A002016(p?[A072774(n+1)]))`
-/

namespace A087397.P13509716177083540637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072774 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253145 (A002016 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat).toNat

end

end A087397.P13509716177083540637

namespace A087397

/-- `A253145(A002016(p?[A072774(n+1)]))` -/
def P13509716177083540637.Spec : Prop :=
  ∀ n, P13509716177083540637.a n = A087397 (n + 1)

end A087397

/-! ## A087397.P8447421785672906164

`A008795(A074845(n+2)-3)`
-/

namespace A087397.P8447421785672906164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008795 (A074845 (n + 2) - 3).toNat

end

end A087397.P8447421785672906164

namespace A087397

/-- `A008795(A074845(n+2)-3)` -/
def P8447421785672906164.Spec : Prop :=
  ∀ n, P8447421785672906164.a n = A087397 (n + 1)

end A087397

/-! ## A087397.P18095702194460043295

`A000217(A008864(n+1))-A326937(A001748(n+1))`
-/

namespace A087397.P18095702194460043295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A008864 (n + 1)).toNat - A326937 (A001748 (n + 1)).toNat

end

end A087397.P18095702194460043295

namespace A087397

/-- `A000217(A008864(n+1))-A326937(A001748(n+1))` -/
def P18095702194460043295.Spec : Prop :=
  ∀ n, P18095702194460043295.a n = A087397 (n + 1)

end A087397

/-!
# A087398: Primes of the form primorial(P(k))/2-2.

The programs for A087398, there is no canonical definition to state claims against.
-/

/-! ## A087398.P11081667623219862378

`A067024(A067026(n+1)-1)`
-/

namespace A087398.P11081667623219862378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067024 (A067026 (n + 1) - 1).toNat

end

end A087398.P11081667623219862378

/-! ## A087398.P355567889871699856

`∩[A070826(n+1), A136353(n+1)]-2`
-/

namespace A087398.P355567889871699856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070826 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136353 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 2

end

end A087398.P355567889871699856

/-! ## A087398.P14095939820514763104

`A098027(A067026(n+1)-1)`
-/

namespace A087398.P14095939820514763104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098027 (A067026 (n + 1) - 1).toNat

end

end A087398.P14095939820514763104

/-! ## A087398.P4194042726267719861

`A103513(A269303(n+1)+2)`
-/

namespace A087398.P4194042726267719861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103513 (A269303 (n + 1) + 2).toNat

end

end A087398.P4194042726267719861

