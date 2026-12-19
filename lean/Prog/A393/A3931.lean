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
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C051
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A393100: A sequence constructed by greedily sampling the probability distribution given by 1/log_2(i+1) - 1/log_2(i+2) to minimize ratio discrepancy.

The programs for A393100, there is no canonical definition to state claims against.
-/

/-! ## A393100.P1360526190865407669

`A091050(comp[A161373(n+1)*A358371(2*n+5)%2])`
-/

namespace A393100.P1360526190865407669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161373 (n + 1) * Int.tmod (A358371 (2 * n + 5)) 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091050 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A393100.P1360526190865407669

/-!
# A393102: Numbers k whose smallest prime factor index is equal to the number of distinct prime factors of k and whose largest prime factor index is equal to the number of prime factors of k counted with multiplicity.

The programs for A393102, there is no canonical definition to state claims against.
-/

/-! ## A393102.P17258089028326476543

`∩[A106529(n+1), A324515(n+1)]`
-/

namespace A393102.P17258089028326476543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106529 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324515 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393102.P17258089028326476543

/-! ## A393102.P13990722970083995459

`∩[A324515(n+1), A340609(n+1)]`
-/

namespace A393102.P13990722970083995459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324515 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340609 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393102.P13990722970083995459

/-!
# A393103: Halting time for Wolfram's 2-state 2-symbol Turing machine 1285 when started with n on the tape.

The programs for A393103, there is no canonical definition to state claims against.
-/

/-! ## A393103.P17446561038151166741

`2*A393146(n+1)-A393106(n+1)`
-/

namespace A393103.P17446561038151166741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A393146 (n + 1) - A393106 (n + 1)

end

end A393103.P17446561038151166741

/-! ## A393103.P15950315342006743565

`A004277(A393146(n+1))-A393106(n+1)`
-/

namespace A393103.P15950315342006743565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A393146 (n + 1)).toNat - A393106 (n + 1)

end

end A393103.P15950315342006743565

/-! ## A393103.P3248340111835548496

`2*A393106(A163808(n+1))-A393106(n+1)`
-/

namespace A393103.P3248340111835548496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A393106 (A163808 (n + 1)).toNat - A393106 (n + 1)

end

end A393103.P3248340111835548496

/-! ## A393103.P17088579746480897391

`A393146(n+1)+A393106(A163808(n+1))-A393106(n+1)`
-/

namespace A393103.P17088579746480897391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393146 (n + 1) + A393106 (A163808 (n + 1)).toNat - A393106 (n + 1)

end

end A393103.P17088579746480897391

/-!
# A393104: a(n) is the minimum total surface area of five-element sets of distinct integer-sided cuboids that fill an n X n X n cube.

The programs for A393104, there is no canonical definition to state claims against.
-/

/-! ## A393104.P13888370728930196496

`A393267(Δ[A264443(n)]+2)`
-/

namespace A393104.P13888370728930196496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393267 (f1 (n + 1) - f1 n + 2).toNat

end

end A393104.P13888370728930196496

/-!
# A393105: a(n) is the maximum total surface area of five-element sets of distinct integer-sided cuboids that fill an n X n X n cube.

The programs for A393105, there is no canonical definition to state claims against.
-/

/-! ## A393105.P9972820396090576054

`A393319(A115744(n+5)-4)`
-/

namespace A393105.P9972820396090576054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393319 (A115744 (n + 5) - 4).toNat

end

end A393105.P9972820396090576054

/-!
# A393106: Halting time for Wolfram's 2-state 2-symbol Turing machine 261 when started with n on the tape.

The programs for A393106, there is no canonical definition to state claims against.
-/

/-! ## A393106.P4325446126326244945

`2*A393146(n+1)-A393103(n+1)`
-/

namespace A393106.P4325446126326244945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A393146 (n + 1) - A393103 (n + 1)

end

end A393106.P4325446126326244945

/-! ## A393106.P6234623309826119082

`A004277(A393146(n+1))-A393103(n+1)`
-/

namespace A393106.P6234623309826119082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A393146 (n + 1)).toNat - A393103 (n + 1)

end

end A393106.P6234623309826119082

/-! ## A393106.P15402426178234394403

`2*A393103(A163808(1+n))-A393103(n+1)`
-/

namespace A393106.P15402426178234394403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A393103 (A163808 (1 + n)).toNat - A393103 (n + 1)

end

end A393106.P15402426178234394403

/-! ## A393106.P355095267736508324

`A393146(n+1)+A393103(A163808(1+n))-A393103(n+1)`
-/

namespace A393106.P355095267736508324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393146 (n + 1) + A393103 (A163808 (1 + n)).toNat - A393103 (n + 1)

end

end A393106.P355095267736508324

/-!
# A393107: Primes in A000960.

The programs for A393107, there is no canonical definition to state claims against.
-/

/-! ## A393107.P3149921010835430877

`p?[Δ[A099074(n)]]`
-/

namespace A393107.P3149921010835430877
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099074 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A393107.P3149921010835430877

/-! ## A393107.P12432370800449258969

`p?[A000960(n+1)]`
-/

namespace A393107.P12432370800449258969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000960 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A393107.P12432370800449258969

/-! ## A393107.P2887418554824709143

`∩[A000960(n+1), A007645(n+1)]`
-/

namespace A393107.P2887418554824709143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000960 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007645 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393107.P2887418554824709143

/-! ## A393107.P1094334616214740861

`∩[A000960(n+1), A045331(n+1)]`
-/

namespace A393107.P1094334616214740861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000960 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045331 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393107.P1094334616214740861

/-! ## A393107.P2748594798162635988

`∩[A000960(n+1), A279815(n+1)]`
-/

namespace A393107.P2748594798162635988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000960 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279815 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393107.P2748594798162635988

/-! ## A393107.P5580259220738608639

`∩[A000960(n+1), A040116(n+1)]`
-/

namespace A393107.P5580259220738608639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000960 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040116 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393107.P5580259220738608639

/-! ## A393107.P9823949909787162778

`∩[A000960(n+1), A325143(n+1)]`
-/

namespace A393107.P9823949909787162778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000960 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325143 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393107.P9823949909787162778

/-! ## A393107.P11389228337189488476

`filter[A000960(n+1), A010051(#)]`
-/

namespace A393107.P11389228337189488476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000960 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A393107.P11389228337189488476

/-! ## A393107.P5769475317192798010

`filter[A000960(n+1), A379969(#)]`
-/

namespace A393107.P5769475317192798010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000960 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379969 (f1 j).toNat = 1) n)

end

end A393107.P5769475317192798010

/-! ## A393107.P13311083406221289283

`filter[A000960(n+2), A365716(#)]`
-/

namespace A393107.P13311083406221289283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000960 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365716 (f1 j).toNat = 1) n)

end

end A393107.P13311083406221289283

/-!
# A393110: a(n) = G(pi(10^n)) where pi is A000720 and G(n) is the "depth" of n in the sense of the Gilbreath-Proth conjecture.

The programs for A393110, there is no canonical definition to state claims against.
-/

/-! ## A393110.P11635504622380460601

`∑[5*A063123(n*n!+1)]`
-/

namespace A393110.P11635504622380460601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A063123 (n * Nat.factorial n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393110.P11635504622380460601

/-! ## A393110.P13365406676625393

`5*∑[A133950(A001563(n)+1)]`
-/

namespace A393110.P13365406676625393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133950 (A001563 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A393110.P13365406676625393

/-!
# A393122: Number of singular meanders with n intersections.

The programs for A393122, there is no canonical definition to state claims against.
-/

/-! ## A393122.P1211955991286703407

`∑{#}[n, A391919(C(n+1, 2)+#)]`
-/

namespace A393122.P1211955991286703407
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A391919 (Nat.choose (n + 1) 2 + k)

end

end A393122.P1211955991286703407

/-! ## A393122.P11964956527448410461

`A062401(A188168(n)+A074377(n))`
-/

namespace A393122.P11964956527448410461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062401 (A188168 n + A074377 n).toNat

end

end A393122.P11964956527448410461

/-!
# A393128: Positive integers not of the form floor(k + log(k) + log(Pi)).

The programs for A393128, there is no canonical definition to state claims against.
-/

/-! ## A393128.P13341975108497695655

`A173021(A291244(n))`
-/

namespace A393128.P13341975108497695655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173021 (A291244 n).toNat

end

end A393128.P13341975108497695655

/-! ## A393128.P14873274168464700631

`A400220(A292486(n)+n)`
-/

namespace A393128.P14873274168464700631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400220 (A292486 n + (n : ℤ)).toNat

end

end A393128.P14873274168464700631

/-!
# A393129: Numbers k such that there is a reversible prime of the form 10^k - 2*10^m - 1.

The programs for A393129, there is no canonical definition to state claims against.
-/

/-! ## A393129.P3994072893913498664

`A320339(A123761(n))`
-/

namespace A393129.P3994072893913498664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320339 (A123761 n).toNat

end

end A393129.P3994072893913498664

/-!
# A393131: a(n) = EulerPhi(2*n+1)/A329726(n); index of witnesses for Solovay-Strassen primality test of 2*n+1 as a subgroup of (Z/(2*n+1)Z)*.

The programs for A393131, there is no canonical definition to state claims against.
-/

/-! ## A393131.P11842203457164610501

`A000010(2*(n+1)+1)/A329726(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A393131.P11842203457164610501
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (2 * (n + 1) + 1) : ℚ) / (A329726 (n + 1) : ℚ)

end

end A393131.P11842203457164610501

/-! ## A393131.P18105883828772004127

`A046597(A007661(n))*A160595(2*n+3)`
-/

namespace A393131.P18105883828772004127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046597 (A007661 n).toNat * A160595 (2 * n + 3)

end

end A393131.P18105883828772004127

/-! ## A393131.P11936248116074381963

`A205959(2*n+3)%A279783(A016945(n))`
-/

namespace A393131.P11936248116074381963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A205959 (2 * n + 3)) (A279783 (A016945 n).toNat)

end

end A393131.P11936248116074381963

/-!
# A393134: Iteration numbers k for which MD5^k(128 bits 1) yields record lows.

The programs for A393134, there is no canonical definition to state claims against.
-/

/-! ## A393134.P9549260362313900947

`eq[A010881(n), A249070(n)]`
-/

namespace A393134.P9549260362313900947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010881 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249070 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A393134.P9549260362313900947

/-! ## A393134.P11128664179057429076

`A329144(∑[∑[A028242(3*n)]])`
-/

namespace A393134.P11128664179057429076
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (3 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329144 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A393134.P11128664179057429076

/-!
# A393136: G.f. A(x) satisfies A(x) = 1 - E(log(1 - x*(1 + E(A(x))))), where E is the Euler operator x*d/dx.

The programs for A393136, there is no canonical definition to state claims against.
-/

/-! ## A393136.P9562280576125952115

`A393959(n)/((2^n)%2+n)`
-/

namespace A393136.P9562280576125952115
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A393959 n : ℚ) / ((2 ^ n % 2 + n : ℕ) : ℚ)

end

end A393136.P9562280576125952115

/-! ## A393136.P6778443799080089074

`A000027(A393959(n))/A000700(3*n+3)`
-/

namespace A393136.P6778443799080089074
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000027 (A393959 n).toNat : ℚ) / (A000700 (3 * n + 3) : ℚ)

end

end A393136.P6778443799080089074

/-!
# A393137: a(n) is the number of nontrivial divisors {d | n, 1 < d < n} that are sum-irreducible, for n >= 1; by convention a(0) = 0.

The programs for A393137, there is no canonical definition to state claims against.
-/

/-! ## A393137.P7684150606749045821

`A172266(A032741(n)%A179406(n+1))`
-/

namespace A393137.P7684150606749045821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172266 (Int.tmod (A032741 n) (A179406 (n + 1))).toNat

end

end A393137.P7684150606749045821

/-! ## A393137.P7331336240493239781

`A070824(A233583(n+1))-A010060(A185037(n))`
-/

namespace A393137.P7331336240493239781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070824 (A233583 (n + 1)).toNat - A010060 (A185037 n).toNat

end

end A393137.P7331336240493239781

/-! ## A393137.P13319110013418048957

`A084114(4^A032741(n))`
-/

namespace A393137.P13319110013418048957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084114 (SequenceMachineLib.roundAway ((4 : ℚ) ^ (A032741 n : ℤ))).toNat

end

end A393137.P13319110013418048957

/-! ## A393137.P16394681930362949171

`A367581(A000041(A032741(n))²)`
-/

namespace A393137.P16394681930362949171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367581 (A000041 (A032741 n).toNat ^ 2).toNat

end

end A393137.P16394681930362949171

/-!
# A393138: Triangle read by rows. T(n, k) = Sum_{i=0..k} C(k, i) * C(n - i, floor((n - i) / 2)).

The programs for A393138, there is no canonical definition to state claims against.
-/

/-! ## A393138.P6486416252281581799

`A290726(A349147(n)+A017912(n))`
-/

namespace A393138.P6486416252281581799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290726 (A349147 n + A017912 n).toNat

end

end A393138.P6486416252281581799

/-!
# A393139: Row sums of A393138.

The programs for A393139, the canonical program `A393139.P6748471815250712617` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393139 has offset 0).

The definition of A393139 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 212 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A393139.P10550701727446919216

`∑{#}[n, C(1+n, #)*A001405(#)]`
-/

namespace A393139.P10550701727446919216
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (1 + n) k : ℤ) * A001405 k

end

end A393139.P10550701727446919216

namespace A393139

/-- `∑{#}[n, C(1+n, #)*A001405(#)]` -/
def P10550701727446919216.Spec : Prop :=
  ∀ n, P10550701727446919216.a n = A393139 n

end A393139

/-! ## A393139.P6748471815250712617

`A005773(n+2)-A001405(n+1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A393139

/-- `A005773(n+2)-A001405(n+1)` -/
def P6748471815250712617.Spec : Prop :=
  ∀ n, P6748471815250712617.a n = A393139 n

theorem P6748471815250712617.correct : P6748471815250712617.Spec := by
  intro n
  simp only [A393139]

end A393139

/-! ## A393139.P11408290858776784537

`A151312(n+1)/A001405(n+1)-A001405(n+1)`
-/

namespace A393139.P11408290858776784537
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A151312 (n + 1) : ℚ) / (A001405 (n + 1) : ℚ) - (A001405 (n + 1) : ℚ)

end

end A393139.P11408290858776784537

namespace A393139

/-- `A151312(n+1)/A001405(n+1)-A001405(n+1)` -/
def P11408290858776784537.Spec : Prop :=
  ∀ n, P11408290858776784537.a n = (A393139 n : ℚ)

end A393139

/-!
# A393140: Triangle read by rows. T(n, k) = C(n, k)*C(k, floor(k/2))*Sum_{i=0..k} C(k, i)*C(n-i, floor((n-i)/2)).

The programs for A393140, there is no canonical definition to state claims against.
-/

/-! ## A393140.P10931685924493679751

`A107230(C(row(n)+1, 2)+row(n)-col(n))*A393138(C(row(n)+1, 2)+col(n))`
-/

namespace A393140.P10931685924493679751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107230 ((Nat.choose (SequenceMachineLib.triRow n + 1) 2 : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))).toNat * A393138 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n)

end

end A393140.P10931685924493679751

/-!
# A393141: a(n) = numerator(hypergeom([1, -n], [], -1/(n + 1))).

The programs for A393141, there is no canonical definition to state claims against.
-/

/-! ## A393141.P8411342221796629047

`A090878(1+n)-A036505(n)`
-/

namespace A393141.P8411342221796629047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090878 (1 + n) - A036505 n

end

end A393141.P8411342221796629047

/-! ## A393141.P6484559674522246397

`A095996(n+1)/A214401(n+1)*A120266(n+1)-A036505(n)`
-/

namespace A393141.P6484559674522246397
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A095996 (n + 1) : ℚ) / (A214401 (n + 1) : ℚ) * (A120266 (n + 1) : ℚ) - (A036505 n : ℚ)

end

end A393141.P6484559674522246397

/-! ## A393141.P3022886966818042758

`A001865(n+1)/gcd(A000169(n+1), A001865(n+1))`
-/

namespace A393141.P3022886966818042758
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001865 (n + 1) : ℚ) / (Int.gcd (A000169 (n + 1)) (A001865 (n + 1)) : ℚ)

end

end A393141.P3022886966818042758

/-! ## A393141.P3772581264531618584

`A063170(n+1)/A000312(n+1)*A036505(n)-A036505(n)`
-/

namespace A393141.P3772581264531618584
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063170 (n + 1) : ℚ) / (A000312 (n + 1) : ℚ) * (A036505 n : ℚ) - (A036505 n : ℚ)

end

end A393141.P3772581264531618584

/-! ## A393141.P2155090972218880095

`A398484(eq[1, col(n)])`
-/

namespace A393141.P2155090972218880095
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398484 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A393141.P2155090972218880095

/-!
# A393142: Triangle read by rows. T(n, k) = k^(n-1)*hypergeom([1, 1 - k], [], 1/k) for k > 0; T(n, 0) = 0^n.

The programs for A393142, there is no canonical definition to state claims against.
-/

/-! ## A393142.P7041081262573806408

`A097865(A215080(n))`
-/

namespace A393142.P7041081262573806408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097865 (A215080 n).toNat

end

end A393142.P7041081262573806408

/-! ## A393142.P16744785172846844190

`A072137(A303535(n))`
-/

namespace A393142.P16744785172846844190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072137 (A303535 n).toNat

end

end A393142.P16744785172846844190

/-! ## A393142.P10099442400220314086

`A255270(A256069(n))`
-/

namespace A393142.P10099442400220314086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255270 (A256069 n).toNat

end

end A393142.P10099442400220314086

/-! ## A393142.P16412035411953166999

`A382760(A287315(n))`
-/

namespace A393142.P16412035411953166999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382760 (A287315 n).toNat

end

end A393142.P16412035411953166999

/-! ## A393142.P5442860201942719676

`A343638(A195739(n+1))`
-/

namespace A393142.P5442860201942719676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343638 (A195739 (n + 1)).toNat

end

end A393142.P5442860201942719676

/-!
# A393145: Minimal voucher cost for n distinct positive integer vouchers v_1, v_2, ..., v_n, where the cost is defined as v_1 + v_1*v_2 + v_2*v_3 + ... + v_(n-1)*v_n.

The programs for A393145, the canonical program `A393145.P2861122081500613122` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393145 has offset 1).

The definition of A393145 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A393145.P7155167478960421751

`ogf((1+2x^3-2x^4+x^5)/(1-3x+2x^2+2x^3-3x^4+x^5))`
-/

namespace A393145.P7155167478960421751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 2, -2, 1] [1, -3, 2, 2, -3, 1] n

end

end A393145.P7155167478960421751

namespace A393145

/-- `ogf((1+2x^3-2x^4+x^5)/(1-3x+2x^2+2x^3-3x^4+x^5))` -/
def P7155167478960421751.Spec : Prop :=
  ∀ n, P7155167478960421751.a n = A393145 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7155167478960421751.correct : P7155167478960421751.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A393145, Nat.add_sub_cancel, A393145.P7155167478960421751.a, A393145.P2861122081500613122.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A393145

/-! ## A393145.P2861122081500613122

`3*a(n-1)-2*a(n-2)-2*a(n-3)+3*a(n-4)-a(n-5)` with `a(0)=1, a(1)=3, a(2)=7, a(3)=15, a(4)=26, a(5)=43`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393145

/-- `3*a(n-1)-2*a(n-2)-2*a(n-3)+3*a(n-4)-a(n-5)` -/
def P2861122081500613122.Spec : Prop :=
  ∀ n, P2861122081500613122.a n = A393145 (n + 1)

theorem P2861122081500613122.correct : P2861122081500613122.Spec := by
  intro n
  simp only [A393145, Nat.add_sub_cancel]

end A393145

/-! ## A393145.P17786475018833020971

`floor(∑[∑[(1/3)^n+n]])`
-/

namespace A393145.P17786475018833020971
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((1 : ℚ) / 3) ^ n + (n : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A393145.P17786475018833020971

namespace A393145

/-- `floor(∑[∑[(1/3)^n+n]])` -/
def P17786475018833020971.Spec : Prop :=
  ∀ n, P17786475018833020971.a n = A393145 (n + 1)

end A393145

/-! ## A393145.P15268789565760443329

`a(n-2)+n²+3` with `a(0)=1, a(1)=3, a(2)=7`
-/

namespace A393145.P15268789565760443329
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 7] fun n a =>
  a (n - 2) + (n ^ 2 + 3)

end

end A393145.P15268789565760443329

namespace A393145

/-- `a(n-2)+n²+3` -/
def P15268789565760443329.Spec : Prop :=
  ∀ n, (P15268789565760443329.a n : ℤ) = A393145 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P15268789565760443329.correct : P15268789565760443329.Spec := by
  sequence_tactic Tactics.keepers_merged [A393145] [A393145.P15268789565760443329.a, A393145.P2861122081500613122.a] []

end A393145

/-! ## A393145.P1287153602771044091

`∑[∑[a(n-2)+2]]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=4, a(4)=3`
-/

namespace A393145.P1287153602771044091
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 4, 3] fun n f2 =>
  f2 (n - 2) + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393145.P1287153602771044091

namespace A393145

/-- `∑[∑[a(n-2)+2]]` -/
def P1287153602771044091.Spec : Prop :=
  ∀ n, (P1287153602771044091.a n : ℤ) = A393145 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1287153602771044091.correct : P1287153602771044091.Spec := by
  sequence_tactic Tactics.keepers_merged [A393145] [A393145.P1287153602771044091.f2, A393145.P1287153602771044091.f1, A393145.P1287153602771044091.a, A393145.P2861122081500613122.a] []

end A393145

/-! ## A393145.P3159390278233259173

`∑[3-(a(n-1)-n²)]` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A393145.P3159390278233259173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4] fun n f1 =>
  3 - (f1 (n - 1) - (n ^ 2 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393145.P3159390278233259173

namespace A393145

/-- `∑[3-(a(n-1)-n²)]` -/
def P3159390278233259173.Spec : Prop :=
  ∀ n, P3159390278233259173.a n = A393145 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P3159390278233259173.correct : P3159390278233259173.Spec := by
  sequence_tactic Tactics.keepers_merged [A393145] [A393145.P3159390278233259173.f1, A393145.P3159390278233259173.a, A393145.P2861122081500613122.a] []

end A393145

/-! ## A393145.P15252027991779495444

`A236453(n)+a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A393145.P15252027991779495444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A236453 n + a (n - 1)

end

end A393145.P15252027991779495444

namespace A393145

/-- `A236453(n)+a(n-1)` -/
def P15252027991779495444.Spec : Prop :=
  ∀ n, P15252027991779495444.a n = A393145 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15252027991779495444.correct : P15252027991779495444.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393145] [A393145.P15252027991779495444.a, A393145.P2861122081500613122.a] [A236453, A236453.P9836821866063138237.a]

end A393145

/-! ## A393145.P17729012996240045792

`A110654(n)+A003600(n)`
-/

namespace A393145.P17729012996240045792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 n + A003600 n

end

end A393145.P17729012996240045792

namespace A393145

/-- `A110654(n)+A003600(n)` -/
def P17729012996240045792.Spec : Prop :=
  ∀ n, P17729012996240045792.a n = A393145 (n + 1)

end A393145

/-! ## A393145.P17145915157468808847

`A064843(n+1)+A004277(n)`
-/

namespace A393145.P17145915157468808847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064843 (n + 1) + A004277 n

end

end A393145.P17145915157468808847

namespace A393145

/-- `A064843(n+1)+A004277(n)` -/
def P17145915157468808847.Spec : Prop :=
  ∀ n, P17145915157468808847.a n = A393145 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17145915157468808847.correct : P17145915157468808847.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393145] [A393145.P17145915157468808847.a, A393145.P2861122081500613122.a] [A004277, A004277.P16884561295845951342.a, A064843, A064843.P1542976873437180701.a]

end A393145

/-! ## A393145.P16746905640347946897

`A080476(n+1)+A004006(n)`
-/

namespace A393145.P16746905640347946897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080476 (n + 1) + A004006 n

end

end A393145.P16746905640347946897

namespace A393145

/-- `A080476(n+1)+A004006(n)` -/
def P16746905640347946897.Spec : Prop :=
  ∀ n, P16746905640347946897.a n = A393145 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16746905640347946897.correct : P16746905640347946897.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393145] [A393145.P16746905640347946897.a, A393145.P2861122081500613122.a] [A004006, A004006.P3732720668660365450.a, A080476, A080476.P12238013472229502131.a]

end A393145

/-! ## A393145.P11497620212625266694

`A184674(n+1)+A131941(n)`
-/

namespace A393145.P11497620212625266694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184674 (n + 1) + A131941 n

end

end A393145.P11497620212625266694

namespace A393145

/-- `A184674(n+1)+A131941(n)` -/
def P11497620212625266694.Spec : Prop :=
  ∀ n, P11497620212625266694.a n = A393145 (n + 1)

end A393145

/-! ## A393145.P50203847306020798

`A306262(n)+A131098(n+1)`
-/

namespace A393145.P50203847306020798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306262 n + A131098 (n + 1)

end

end A393145.P50203847306020798

namespace A393145

/-- `A306262(n)+A131098(n+1)` -/
def P50203847306020798.Spec : Prop :=
  ∀ n, P50203847306020798.a n = A393145 (n + 1)

end A393145

/-! ## A393145.P14272156058398450983

`A184632(n+1)-A084990(n)`
-/

namespace A393145.P14272156058398450983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184632 (n + 1) - A084990 n

end

end A393145.P14272156058398450983

namespace A393145

/-- `A184632(n+1)-A084990(n)` -/
def P14272156058398450983.Spec : Prop :=
  ∀ n, P14272156058398450983.a n = A393145 (n + 1)

end A393145

/-! ## A393145.P8852542620296915805

`A294732(n+2)+A000292(n)`
-/

namespace A393145.P8852542620296915805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294732 (n + 2) + A000292 n

end

end A393145.P8852542620296915805

namespace A393145

/-- `A294732(n+2)+A000292(n)` -/
def P8852542620296915805.Spec : Prop :=
  ∀ n, P8852542620296915805.a n = A393145 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8852542620296915805.correct : P8852542620296915805.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393145] [A393145.P8852542620296915805.a, A393145.P2861122081500613122.a] [A000292, A000292.P18322089543142633594.a, A294732, A294732.P10884492668465992703.a]

end A393145

/-! ## A393145.P3850310924541753359

`A177787(n+1)-A266977(n)`
-/

namespace A393145.P3850310924541753359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177787 (n + 1) - A266977 n

end

end A393145.P3850310924541753359

namespace A393145

/-- `A177787(n+1)-A266977(n)` -/
def P3850310924541753359.Spec : Prop :=
  ∀ n, P3850310924541753359.a n = A393145 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3850310924541753359.correct : P3850310924541753359.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393145] [A393145.P3850310924541753359.a, A393145.P2861122081500613122.a] [A177787, A177787.P18203894524224014824.a, A266977, A266977.P6846625566273109342.a]

end A393145

/-! ## A393145.P18179100509540392192

`A110610(n+1)-A393532(n+1)`
-/

namespace A393145.P18179100509540392192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110610 (n + 1) - A393532 (n + 1)

end

end A393145.P18179100509540392192

namespace A393145

/-- `A110610(n+1)-A393532(n+1)` -/
def P18179100509540392192.Spec : Prop :=
  ∀ n, P18179100509540392192.a n = A393145 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18179100509540392192.correct : P18179100509540392192.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393145] [A393145.P18179100509540392192.a, A393145.P2861122081500613122.a] [A110610, A110610.P4911889064478007420.a, A393532, A393532.P15979102273837115022.a]

end A393145

/-! ## A393145.P3921206683250308000

`A110611(n+1)+A306262(n)-A393532(n+1)`
-/

namespace A393145.P3921206683250308000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110611 (n + 1) + (A306262 n - A393532 (n + 1))

end

end A393145.P3921206683250308000

namespace A393145

/-- `A110611(n+1)+A306262(n)-A393532(n+1)` -/
def P3921206683250308000.Spec : Prop :=
  ∀ n, P3921206683250308000.a n = A393145 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3921206683250308000.correct : P3921206683250308000.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393145] [A393145.P3921206683250308000.a, A393145.P2861122081500613122.a] [A110611, A110611.P6473563554466649584.a, A306262, A306262.P9681407930267255523.a, A393532, A393532.P15979102273837115022.a]

end A393145

/-!
# A393146: Halting time for Wolfram's 2-state 2-symbol Turing machine 3333 when started with n on the tape.

The programs for A393146, there is no canonical definition to state claims against.
-/

/-! ## A393146.P11174065928159684274

`(A393103(n+1)+A393106(n+1))/2`
-/

namespace A393146.P11174065928159684274
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A393103 (n + 1) + A393106 (n + 1) : ℚ) / 2

end

end A393146.P11174065928159684274

/-! ## A393146.P17262462617472065931

`A000265(A393106(n+1)+A393103(n+1))`
-/

namespace A393146.P17262462617472065931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A393106 (n + 1) + A393103 (n + 1)).toNat

end

end A393146.P17262462617472065931

/-! ## A393146.P251567844706694200

`A004526(A393106(n+1)+A393103(n+1))`
-/

namespace A393146.P251567844706694200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A393106 (n + 1) + A393103 (n + 1)).toNat

end

end A393146.P251567844706694200

/-! ## A393146.P18077656457223176462

`A026741(A393106(n+1)+A393103(n+1))`
-/

namespace A393146.P18077656457223176462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A393106 (n + 1) + A393103 (n + 1)).toNat

end

end A393146.P18077656457223176462

/-! ## A393146.P4227696497306658063

`A106249(A393106(n+1)+A393103(n+1))`
-/

namespace A393146.P4227696497306658063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106249 (A393106 (n + 1) + A393103 (n + 1)).toNat

end

end A393146.P4227696497306658063

/-! ## A393146.P8012034066894831217

`A110654(A393106(n+1)+A393103(n+1))`
-/

namespace A393146.P8012034066894831217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A393106 (n + 1) + A393103 (n + 1)).toNat

end

end A393146.P8012034066894831217

/-! ## A393146.P2397689511322311304

`A139391(A393106(n+1)+A393103(n+1))`
-/

namespace A393146.P2397689511322311304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139391 (A393106 (n + 1) + A393103 (n + 1)).toNat

end

end A393146.P2397689511322311304

/-! ## A393146.P16772135191310930672

`A174221(A393106(n+1)+A393103(n+1))`
-/

namespace A393146.P16772135191310930672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174221 (A393106 (n + 1) + A393103 (n + 1)).toNat

end

end A393146.P16772135191310930672

/-! ## A393146.P15179568910152152686

`A348215(A393106(n+1)+A393103(n+1))`
-/

namespace A393146.P15179568910152152686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348215 (A393106 (n + 1) + A393103 (n + 1)).toNat

end

end A393146.P15179568910152152686

/-! ## A393146.P8632506087741030037

`A393103(A163808(1+n))`
-/

namespace A393146.P8632506087741030037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393103 (A163808 (1 + n)).toNat

end

end A393146.P8632506087741030037

/-! ## A393146.P17025703186453088596

`A393106(A163808(n+1))`
-/

namespace A393146.P17025703186453088596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393106 (A163808 (n + 1)).toNat

end

end A393146.P17025703186453088596

/-!
# A393148: Partial sums of truncated triangular pyramid numbers.

The programs for A393148, the canonical program `A393148.P3807850837529091985` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393148 has offset 4).

The definition of A393148 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A393148.P3807850837529091985

`ogf((1+3x-3x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393148

/-- `ogf((1+3x-3x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P3807850837529091985.Spec : Prop :=
  ∀ n, P3807850837529091985.a n = A393148 (n + 4)

theorem P3807850837529091985.correct : P3807850837529091985.Spec := by
  intro n
  simp only [A393148, Nat.add_sub_cancel]

end A393148

/-! ## A393148.P17677091688796033846

`1/24*(n+1)*(n+2)*((n+4)²+11*(n+4)-48)`
-/

namespace A393148.P17677091688796033846
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 24 * (n + 1 : ℚ) * (n + 2 : ℚ) * (((n + 4) ^ 2 + 11 * (n + 4) : ℤ) - 48 : ℚ)

end

end A393148.P17677091688796033846

namespace A393148

/-- `1/24*(n+1)*(n+2)*((n+4)²+11*(n+4)-48)` -/
def P17677091688796033846.Spec : Prop :=
  ∀ n, P17677091688796033846.a n = (A393148 (n + 4) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P17677091688796033846.correct : P17677091688796033846.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A393148, Nat.add_sub_cancel, A393148.P17677091688796033846.a, A393148.P3807850837529091985.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A393148

/-! ## A393148.P10530773582102380893

`∑[C(n, 3)]+(n+1)^3`
-/

namespace A393148.P10530773582102380893
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1) ^ 3

end

end A393148.P10530773582102380893

namespace A393148

/-- `∑[C(n, 3)]+(n+1)^3` -/
def P10530773582102380893.Spec : Prop :=
  ∀ n, (P10530773582102380893.a n : ℤ) = A393148 (n + 4)

/-- Found by the tactic `generating_function`. -/
theorem P10530773582102380893.correct : P10530773582102380893.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A393148, Nat.add_sub_cancel, A393148.P10530773582102380893.f1, A393148.P10530773582102380893.a, A393148.P3807850837529091985.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A393148

/-! ## A393148.P6018565343632415742

`Δ[C(n+1, 5)+∑[n]²]`
-/

namespace A393148.P6018565343632415742
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) 5 + (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A393148.P6018565343632415742

namespace A393148

/-- `Δ[C(n+1, 5)+∑[n]²]` -/
def P6018565343632415742.Spec : Prop :=
  ∀ n, P6018565343632415742.a n = A393148 (n + 4)

/-- Found by the tactic `generating_function`. -/
theorem P6018565343632415742.correct : P6018565343632415742.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A393148, Nat.add_sub_cancel, A393148.P6018565343632415742.f2, A393148.P6018565343632415742.f1, A393148.P6018565343632415742.a, A393148.P3807850837529091985.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A393148

/-! ## A393148.P14815312596941846720

`∑[∑[∑[and(n, n)+4]-3]]`
-/

namespace A393148.P14815312596941846720
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n n + 4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ) - 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393148.P14815312596941846720

namespace A393148

/-- `∑[∑[∑[and(n, n)+4]-3]]` -/
def P14815312596941846720.Spec : Prop :=
  ∀ n, P14815312596941846720.a n = A393148 (n + 4)

end A393148

/-! ## A393148.P14530856958922130701

`∑[∑[∑[n]+or(1, 4*n)]]`
-/

namespace A393148.P14530856958922130701
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + Nat.lor 1 (4 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393148.P14530856958922130701

namespace A393148

/-- `∑[∑[∑[n]+or(1, 4*n)]]` -/
def P14530856958922130701.Spec : Prop :=
  ∀ n, (P14530856958922130701.a n : ℤ) = A393148 (n + 4)

end A393148

/-! ## A393148.P14226174307625514984

`∑[∑[∑[n]+xor(1, 4*n)]]`
-/

namespace A393148.P14226174307625514984
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + Nat.xor 1 (4 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393148.P14226174307625514984

namespace A393148

/-- `∑[∑[∑[n]+xor(1, 4*n)]]` -/
def P14226174307625514984.Spec : Prop :=
  ∀ n, (P14226174307625514984.a n : ℤ) = A393148 (n + 4)

end A393148

/-! ## A393148.P8585357086005503818

`C(1+n, 4)+(n+1)^3`
-/

namespace A393148.P8585357086005503818
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + n) 4 + (n + 1) ^ 3

end

end A393148.P8585357086005503818

namespace A393148

/-- `C(1+n, 4)+(n+1)^3` -/
def P8585357086005503818.Spec : Prop :=
  ∀ n, (P8585357086005503818.a n : ℤ) = A393148 (n + 4)

/-- Found by the tactic `generating_function`. -/
theorem P8585357086005503818.correct : P8585357086005503818.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A393148, Nat.add_sub_cancel, A393148.P8585357086005503818.a, A393148.P3807850837529091985.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A393148

/-! ## A393148.P9408033880131642779

`∑[∑[∑[1+a(n-1)]]]` with `a(0)=1, a(1)=5`
-/

namespace A393148.P9408033880131642779
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n f3 =>
  1 + f3 (n - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393148.P9408033880131642779

namespace A393148

/-- `∑[∑[∑[1+a(n-1)]]]` -/
def P9408033880131642779.Spec : Prop :=
  ∀ n, (P9408033880131642779.a n : ℤ) = A393148 (n + 4)

end A393148

/-! ## A393148.P5040126541994800101

`∑[∑[C(n+3, 2)+2*(n-1)]]`
-/

namespace A393148.P5040126541994800101
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 3) 2 : ℤ) + 2 * ((n : ℤ) - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393148.P5040126541994800101

namespace A393148

/-- `∑[∑[C(n+3, 2)+2*(n-1)]]` -/
def P5040126541994800101.Spec : Prop :=
  ∀ n, P5040126541994800101.a n = A393148 (n + 4)

end A393148

/-! ## A393148.P1634294745710019044

`∑[∑[2*n+C(n+2, 2)+n]]`
-/

namespace A393148.P1634294745710019044
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + (Nat.choose (n + 2) 2 + n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393148.P1634294745710019044

namespace A393148

/-- `∑[∑[2*n+C(n+2, 2)+n]]` -/
def P1634294745710019044.Spec : Prop :=
  ∀ n, (P1634294745710019044.a n : ℤ) = A393148 (n + 4)

end A393148

/-! ## A393148.P16421660686868536637

`∑[A051937(n+4)]`
-/

namespace A393148.P16421660686868536637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051937 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393148.P16421660686868536637

namespace A393148

/-- `∑[A051937(n+4)]` -/
def P16421660686868536637.Spec : Prop :=
  ∀ n, P16421660686868536637.a n = A393148 (n + 4)

/-- Found by the tactic `common_recurrence`. -/
theorem P16421660686868536637.correct : P16421660686868536637.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A393148, Nat.add_sub_cancel, A393148.P16421660686868536637.f1, A393148.P16421660686868536637.a, A393148.P3807850837529091985.a, A051937, A051937.P932862796901659075.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 3, -3] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ, show m + 4 - 4 = m by omega, show m + 5 - 4 = m + 1 by omega, show m + 6 - 4 = m + 2 by omega, show m + 7 - 4 = m + 3 by omega, show m + 8 - 4 = m + 4 by omega, show m + 9 - 4 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A393148

/-! ## A393148.P7469587806160022394

`A008779(n)+∑[n]`
-/

namespace A393148.P7469587806160022394
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008779 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A393148.P7469587806160022394

namespace A393148

/-- `A008779(n)+∑[n]` -/
def P7469587806160022394.Spec : Prop :=
  ∀ n, P7469587806160022394.a n = A393148 (n + 4)

end A393148

/-! ## A393148.P8409300999611306167

`∑[A005286(n)+n²]`
-/

namespace A393148.P8409300999611306167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005286 n + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393148.P8409300999611306167

namespace A393148

/-- `∑[A005286(n)+n²]` -/
def P8409300999611306167.Spec : Prop :=
  ∀ n, P8409300999611306167.a n = A393148 (n + 4)

/-- Found by the tactic `common_recurrence`. -/
theorem P8409300999611306167.correct : P8409300999611306167.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A393148, Nat.add_sub_cancel, A393148.P8409300999611306167.f1, A393148.P8409300999611306167.a, A393148.P3807850837529091985.a, A005286, A005286.P17547056377097703813.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 3, -3] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A393148

/-! ## A393148.P10918783818953326490

`A119327(n+1)+n^3`
-/

namespace A393148.P10918783818953326490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119327 (n + 1) + (n ^ 3 : ℤ)

end

end A393148.P10918783818953326490

namespace A393148

/-- `A119327(n+1)+n^3` -/
def P10918783818953326490.Spec : Prop :=
  ∀ n, P10918783818953326490.a n = A393148 (n + 4)

/-- Found by the tactic `common_recurrence`. -/
theorem P10918783818953326490.correct : P10918783818953326490.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A393148, Nat.add_sub_cancel, A393148.P10918783818953326490.a, A393148.P3807850837529091985.a, A119327, A119327.P13126675522747056635.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 3, -3] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -4, 12, -16, 8] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A393148

/-! ## A393148.P4824249899857141349

`∑[A006503(n)+(n+1)²]`
-/

namespace A393148.P4824249899857141349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006503 n + ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393148.P4824249899857141349

namespace A393148

/-- `∑[A006503(n)+(n+1)²]` -/
def P4824249899857141349.Spec : Prop :=
  ∀ n, P4824249899857141349.a n = A393148 (n + 4)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4824249899857141349.correct : P4824249899857141349.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393148] [A393148.P4824249899857141349.f1, A393148.P4824249899857141349.a, A393148.P3807850837529091985.a] [A006503, A006503.P12448017910382800998.a]

end A393148

/-! ## A393148.P1979007527071013834

`∑[n+1]²-A002418(n)`
-/

namespace A393148.P1979007527071013834
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - A002418 n

end

end A393148.P1979007527071013834

namespace A393148

/-- `∑[n+1]²-A002418(n)` -/
def P1979007527071013834.Spec : Prop :=
  ∀ n, P1979007527071013834.a n = A393148 (n + 4)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1979007527071013834.correct : P1979007527071013834.Spec := by
  sequence_tactic Tactics.window7_closers_references [A393148] [A393148.P1979007527071013834.f1, A393148.P1979007527071013834.a, A393148.P3807850837529091985.a] [A002418, A002418.P11204346243049764513.a]

end A393148

/-! ## A393148.P10102879899545090608

`A387204(n)+A000125(n)`
-/

namespace A393148.P10102879899545090608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387204 n + A000125 n

end

end A393148.P10102879899545090608

namespace A393148

/-- `A387204(n)+A000125(n)` -/
def P10102879899545090608.Spec : Prop :=
  ∀ n, P10102879899545090608.a n = A393148 (n + 4)

end A393148

/-! ## A393148.P1289788800024400672

`A022815(n+1)+A000292(n)`
-/

namespace A393148.P1289788800024400672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022815 (n + 1) + A000292 n

end

end A393148.P1289788800024400672

namespace A393148

/-- `A022815(n+1)+A000292(n)` -/
def P1289788800024400672.Spec : Prop :=
  ∀ n, P1289788800024400672.a n = A393148 (n + 4)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1289788800024400672.correct : P1289788800024400672.Spec := by
  sequence_tactic Tactics.window7_closers_references [A393148] [A393148.P1289788800024400672.a, A393148.P3807850837529091985.a] [A000292, A000292.P18322089543142633594.a, A022815, A022815.P331160745446021146.a]

end A393148

/-! ## A393148.P7852053566852627709

`A081436(n)+A055795(n+1)`
-/

namespace A393148.P7852053566852627709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081436 n + A055795 (n + 1)

end

end A393148.P7852053566852627709

namespace A393148

/-- `A081436(n)+A055795(n+1)` -/
def P7852053566852627709.Spec : Prop :=
  ∀ n, P7852053566852627709.a n = A393148 (n + 4)

end A393148

/-!
# A393149: Numbers that cannot be represented as a sum or difference of two palindromes.

The programs for A393149, there is no canonical definition to state claims against.
-/

/-! ## A393149.P3365997099664795021

`∩[A035137(n+1), A084843(n+1)]`
-/

namespace A393149.P3365997099664795021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035137 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084843 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393149.P3365997099664795021

/-! ## A393149.P16872177789164603425

`∩[A035137(n+1), A104444(n+1)]`
-/

namespace A393149.P16872177789164603425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035137 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104444 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393149.P16872177789164603425

/-! ## A393149.P127186169847512114

`∩[A084843(n+1), A261910(n+1)]`
-/

namespace A393149.P127186169847512114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084843 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261910 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393149.P127186169847512114

/-! ## A393149.P9282595533663203858

`∩[A104444(n+1), A261910(n+1)]`
-/

namespace A393149.P9282595533663203858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104444 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261910 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393149.P9282595533663203858

/-! ## A393149.P2359221223186945953

`∩[A084843(n+1), A319477(n+1)]`
-/

namespace A393149.P2359221223186945953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084843 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319477 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393149.P2359221223186945953

/-! ## A393149.P11741257317681463702

`∩[A104444(n+1), A319477(n+1)]`
-/

namespace A393149.P11741257317681463702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104444 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319477 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393149.P11741257317681463702

/-!
# A393150: a(n) is chosen such that the root mean square of all terms so far is closest to n by absolute difference.

The programs for A393150, there is no canonical definition to state claims against.
-/

/-! ## A393150.P2469213300238392483

`A083026(n+1)+A080764(A131577(n))`
-/

namespace A393150.P2469213300238392483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083026 (n + 1) + A080764 (A131577 n).toNat

end

end A393150.P2469213300238392483

/-! ## A393150.P9994750358266768977

`A285524(A301714(n+1))`
-/

namespace A393150.P9994750358266768977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285524 (A301714 (n + 1)).toNat

end

end A393150.P9994750358266768977

/-! ## A393150.P6644505373742884511

`A030308(A304976(n))+floor((n+1)*ϕ)`
-/

namespace A393150.P6644505373742884511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030308 (A304976 n).toNat + ⌊(n + 1 : ℝ) * Real.goldenRatio⌋

end

end A393150.P6644505373742884511

/-!
# A393152: Irregular triangle read by rows: row n lists the distinct prime factors of the generalized Fermat number F_n(8) = 8^(2^n) + 1.

The programs for A393152, there is no canonical definition to state claims against.
-/

/-! ## A393152.P1668170598699255654

`A002716(record[n^gcd(5, n)])`
-/

namespace A393152.P1668170598699255654
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ Nat.gcd 5 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002716 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A393152.P1668170598699255654

/-!
# A393153: Number of social networks of n persons in which the statement "All of my friends have more friends than I have" is true for a majority of the persons.

The programs for A393153, there is no canonical definition to state claims against.
-/

/-! ## A393153.P3348987189994572155

`A328480((n+2)^(n+1))`
-/

namespace A393153.P3348987189994572155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328480 ((n + 2) ^ (n + 1))

end

end A393153.P3348987189994572155

/-!
# A393154: Number of involution pairs of graceful Prüfer codes on n vertices with one code in the first half and the other in the second half of the lexicographic order.

The programs for A393154, there is no canonical definition to state claims against.
-/

/-! ## A393154.P1591432351732988122

`A337274(n+3)-A393155(n+3)-A393156(n+3)`
-/

namespace A393154.P1591432351732988122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337274 (n + 3) - A393155 (n + 3) - A393156 (n + 3)

end

end A393154.P1591432351732988122

/-! ## A393154.P2014055185054713858

`A114147(A073063(n))`
-/

namespace A393154.P2014055185054713858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114147 (A073063 n).toNat

end

end A393154.P2014055185054713858

/-!
# A393155: Number of involution pairs of graceful Prüfer codes on n vertices with both codes in the first half of the lexicographic order.

The programs for A393155, there is no canonical definition to state claims against.
-/

/-! ## A393155.P17493797780492711118

`A337274(n+3)-A393154(n+3)-A393156(n+3)`
-/

namespace A393155.P17493797780492711118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337274 (n + 3) - A393154 (n + 3) - A393156 (n + 3)

end

end A393155.P17493797780492711118

/-!
# A393156: Number of involution pairs of graceful Prüfer codes on n vertices with both codes in the second half of the lexicographic order.

The programs for A393156, there is no canonical definition to state claims against.
-/

/-! ## A393156.P736185430343980749

`A337274(n+3)-A393155(n+3)-A393154(n+3)`
-/

namespace A393156.P736185430343980749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337274 (n + 3) - A393155 (n + 3) - A393154 (n + 3)

end

end A393156.P736185430343980749

/-! ## A393156.P9298112129503751666

`A176975(A288317(n))`
-/

namespace A393156.P9298112129503751666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176975 (A288317 n).toNat

end

end A393156.P9298112129503751666

/-!
# A393159: Square array A(n, k), n, k >= 0, read by antidiagonals: A(n, k) is the largest possible integer Euclidean distance between two lattice points with X-coordinates in the interval 0..n and Y-coordinates in the interval 0..k.

The programs for A393159, there is no canonical definition to state claims against.
-/

/-! ## A393159.P12701088247600282901

`A087061(n)+char[A389767(A165104(n+5))]`
-/

namespace A393159.P12701088247600282901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389767 (A165104 (n + 5)).toNat

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087061 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A393159.P12701088247600282901

/-! ## A393159.P17947069873128740502

`A003984(comp[A006954(2*n+3)+A003984(n+3)])`
-/

namespace A393159.P17947069873128740502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006954 (2 * n + 3) + A003984 (n + 3)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003984 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A393159.P17947069873128740502

/-!
# A393160: a(n) is the largest possible integer Euclidean distance between two lattice points with coordinates in the interval 0..n.

The programs for A393160, there is no canonical definition to state claims against.
-/

/-! ## A393160.P9679089156960462448

`A393159(C(n+n+1, 2)+n)`
-/

namespace A393160.P9679089156960462448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393159 (Nat.choose (n + n + 1) 2 + n)

end

end A393160.P9679089156960462448

/-! ## A393160.P3075759291640197665

`A393159(2*n²)`
-/

namespace A393160.P3075759291640197665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393159 (2 * n ^ 2)

end

end A393160.P3075759291640197665

/-!
# A393161: A sequence constructed by greedily sampling the Hermite distribution, with both parameters as 1, to minimize ratio discrepancy. The distribution indexing is adjusted to be strictly decreasing and support all positive integers.

The programs for A393161, there is no canonical definition to state claims against.
-/

/-! ## A393161.P4226167594455473633

`A324379(n+1)+A245562(A055690(n+1))`
-/

namespace A393161.P4226167594455473633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324379 (n + 1) + A245562 (A055690 (n + 1)).toNat

end

end A393161.P4226167594455473633

/-!
# A393164: Greatest common divisors of consecutive terms of numbers of the form 2^i*5^j.

The programs for A393164, there is no canonical definition to state claims against.
-/

/-! ## A393164.P11481785120600256721

`gcd(A003592(n+1), A003592(n+2))`
-/

namespace A393164.P11481785120600256721
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003592 (n + 1)) (A003592 (n + 2))

end

end A393164.P11481785120600256721

/-! ## A393164.P11761717942053084800

`gcd(A003592(n+1), A164768(n+1))`
-/

namespace A393164.P11761717942053084800
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003592 (n + 1)) (A164768 (n + 1))

end

end A393164.P11761717942053084800

/-! ## A393164.P1370198566579099219

`gcd(A086761(1+n)/5, Δ[A158911(n+1)])`
-/

namespace A393164.P1370198566579099219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158911 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway ((A086761 (1 + n) : ℚ) / 5)) (f1 (n + 1) - f1 n)

end

end A393164.P1370198566579099219

/-! ## A393164.P1001881241417520563

`gcd(A033846(n+1)/10, Δ[A033846(n+1)/10])`
-/

namespace A393164.P1001881241417520563
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A033846 (n + 1) : ℚ) / 10

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway ((A033846 (n + 1) : ℚ) / 10)) (SequenceMachineLib.roundAway (f1 (n + 1) - f1 n))

end

end A393164.P1001881241417520563

/-! ## A393164.P12995452912197029753

`gcd(A004647(n), A164768(n+1))`
-/

namespace A393164.P12995452912197029753
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A004647 n) (A164768 (n + 1))

end

end A393164.P12995452912197029753

/-! ## A393164.P10764780218630880281

`gcd(A004643(n), A164768(n+1))`
-/

namespace A393164.P10764780218630880281
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A004643 n) (A164768 (n + 1))

end

end A393164.P10764780218630880281

/-! ## A393164.P9651028745448368351

`gcd(Δ[A158911(n+1)], A093136(n))`
-/

namespace A393164.P9651028745448368351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158911 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A093136 n)

end

end A393164.P9651028745448368351

/-! ## A393164.P17762158621827237322

`A132741(A164768(n+1))`
-/

namespace A393164.P17762158621827237322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132741 (A164768 (n + 1)).toNat

end

end A393164.P17762158621827237322

/-!
# A393167: Number of m <= s(n) with the same squarefree kernel as s(n), where s = A025487.

The programs for A393167, there is no canonical definition to state claims against.
-/

/-! ## A393167.P9347428097854747204

`A008479(A025487(n+1))`
-/

namespace A393167.P9347428097854747204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008479 (A025487 (n + 1)).toNat

end

end A393167.P9347428097854747204

/-! ## A393167.P5957325840799724868

`A344096(A331119(1+n))`
-/

namespace A393167.P5957325840799724868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344096 (A331119 (1 + n)).toNat

end

end A393167.P5957325840799724868

/-!
# A393168: Integers k which can be written in the form x^2 + y^2 - z^2, where x, y, z are integers and x^2, y^2, z^2 <= k.

The programs for A393168, there is no canonical definition to state claims against.
-/

/-! ## A393168.P13056999516834604656

`comp[A390380(1+n)]`
-/

namespace A393168.P13056999516834604656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390380 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A393168.P13056999516834604656

/-! ## A393168.P2459031280262635797

`comp[A005005(A107111(n)+1)-1]`
-/

namespace A393168.P2459031280262635797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005005 (A107111 n + 1).toNat - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A393168.P2459031280262635797

/-! ## A393168.P18421447537145535425

`lt[A001511(n+1), A294476(A231735(n+3))]`
-/

namespace A393168.P18421447537145535425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294476 (A231735 (n + 3)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A393168.P18421447537145535425

/-! ## A393168.P16176767123481289591

`lt[A071928(3*n+2), A098350(A293724(n))]`
-/

namespace A393168.P16176767123481289591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071928 (3 * n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098350 (A293724 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A393168.P16176767123481289591

/-! ## A393168.P8901633935805290687

`lt[A087436(A103622(2*(n+1))), A261876(n+1)]`
-/

namespace A393168.P8901633935805290687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087436 (A103622 (2 * (n + 1))).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261876 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A393168.P8901633935805290687

/-!
# A393170: G.f. A(x) satisfies [x^n] 1/(A(x) - n*x) = 0 for n >= 1.

The programs for A393170, there is no canonical definition to state claims against.
-/

/-! ## A393170.P4200630789295925461

`A008621(abs(floor(ϕ*(n+1))*a(n-1)*n-5))` with `a(0)=1`
-/

namespace A393170.P4200630789295925461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A008621 |⌊Real.goldenRatio * (n + 1 : ℝ)⌋ * a (n - 1) * (n : ℤ) - 5|.toNat

end

end A393170.P4200630789295925461

/-! ## A393170.P1515619652838650944

`A286478(A001035(n))`
-/

namespace A393170.P1515619652838650944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286478 (A001035 n).toNat

end

end A393170.P1515619652838650944

/-!
# A393171: G.f. satisfies A(x) = x + A(C(x))^2, where C(x) = x + C(x)^2 is a g.f. of the Catalan numbers (A000108).

The programs for A393171, there is no canonical definition to state claims against.
-/

/-! ## A393171.P9328063845362736227

`A051275(or(3, A000172(n)))`
-/

namespace A393171.P9328063845362736227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051275 (Int.lor 3 (A000172 n)).toNat

end

end A393171.P9328063845362736227

/-! ## A393171.P9111886996263452513

`A008620(xor(3, A000172(n)))`
-/

namespace A393171.P9111886996263452513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (Int.xor 3 (A000172 n)).toNat

end

end A393171.P9111886996263452513

/-!
# A393172: G.f. A(x) satisfies A(x-x^2) = x + A(x)^2.

The programs for A393172, there is no canonical definition to state claims against.
-/

/-! ## A393172.P8232870861189122227

`A066087(A054993(n))+A054993(n)`
-/

namespace A393172.P8232870861189122227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066087 (A054993 n).toNat + A054993 n

end

end A393172.P8232870861189122227

/-! ## A393172.P5523357908845569583

`A383380(n)+A030385(A001147(n))`
-/

namespace A393172.P5523357908845569583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383380 n + A030385 (A001147 n).toNat

end

end A393172.P5523357908845569583

/-!
# A393175: Sum of the heights of symmetric peaks over all compositions of the integer n.

The programs for A393175, the canonical program `A393175.P11782359986201862491` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393175 has offset 0).

The definition of A393175 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A393175.P11782359986201862491

`ogf(x^4/(1-4x+4x^2-x^3+4x^4-4x^5))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393175

/-- `ogf(x^4/(1-4x+4x^2-x^3+4x^4-4x^5))` -/
def P11782359986201862491.Spec : Prop :=
  ∀ n, P11782359986201862491.a n = A393175 n

theorem P11782359986201862491.correct : P11782359986201862491.Spec := by
  intro n
  simp only [A393175]

end A393175

/-! ## A393175.P13737753596821561604

`A136013(A155803(n))`
-/

namespace A393175.P13737753596821561604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136013 (A155803 n).toNat

end

end A393175.P13737753596821561604

namespace A393175

/-- `A136013(A155803(n))` -/
def P13737753596821561604.Spec : Prop :=
  ∀ n, P13737753596821561604.a n = A393175 n

end A393175

/-! ## A393175.P14353334446742600521

`∑[∑[A135661(A124504(n))]]`
-/

namespace A393175.P14353334446742600521
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135661 (A124504 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393175.P14353334446742600521

namespace A393175

/-- `∑[∑[A135661(A124504(n))]]` -/
def P14353334446742600521.Spec : Prop :=
  ∀ n, P14353334446742600521.a n = A393175 n

end A393175

/-! ## A393175.P12102723620535780616

`A123578(A056329(n+1))`
-/

namespace A393175.P12102723620535780616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123578 (A056329 (n + 1)).toNat

end

end A393175.P12102723620535780616

namespace A393175

/-- `A123578(A056329(n+1))` -/
def P12102723620535780616.Spec : Prop :=
  ∀ n, P12102723620535780616.a n = A393175 n

end A393175

/-! ## A393175.P16157448788862233864

`A135034(A056281(n+1))`
-/

namespace A393175.P16157448788862233864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135034 (A056281 (n + 1)).toNat

end

end A393175.P16157448788862233864

namespace A393175

/-- `A135034(A056281(n+1))` -/
def P16157448788862233864.Spec : Prop :=
  ∀ n, P16157448788862233864.a n = A393175 n

end A393175

/-!
# A393177: Sum of the depths of symmetric valleys over all compositions of the integer n.

The programs for A393177, the canonical program `A393177.P13344091416009787386` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393177 has offset 0).

The definition of A393177 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A393177.P13344091416009787386

`ogf(x^5/(1-2x-3x^2+3x^3+6x^4+3x^5-4x^6-4x^7))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393177

/-- `ogf(x^5/(1-2x-3x^2+3x^3+6x^4+3x^5-4x^6-4x^7))` -/
def P13344091416009787386.Spec : Prop :=
  ∀ n, P13344091416009787386.a n = A393177 n

theorem P13344091416009787386.correct : P13344091416009787386.Spec := by
  intro n
  simp only [A393177]

end A393177

/-! ## A393177.P12334127479735994810

`A179510(A035082(n))`
-/

namespace A393177.P12334127479735994810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179510 (A035082 n).toNat

end

end A393177.P12334127479735994810

namespace A393177

/-- `A179510(A035082(n))` -/
def P12334127479735994810.Spec : Prop :=
  ∀ n, P12334127479735994810.a n = A393177 n

end A393177

/-! ## A393177.P13439725027835067121

`A118168(A000628(n))-1`
-/

namespace A393177.P13439725027835067121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118168 (A000628 n).toNat - 1

end

end A393177.P13439725027835067121

namespace A393177

/-- `A118168(A000628(n))-1` -/
def P13439725027835067121.Spec : Prop :=
  ∀ n, P13439725027835067121.a n = A393177 n

end A393177

/-! ## A393177.P4676991643755761784

`A140203(A238827(n+2))`
-/

namespace A393177.P4676991643755761784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140203 (A238827 (n + 2)).toNat

end

end A393177.P4676991643755761784

namespace A393177

/-- `A140203(A238827(n+2))` -/
def P4676991643755761784.Spec : Prop :=
  ∀ n, P4676991643755761784.a n = A393177 n

end A393177

/-! ## A393177.P11048867814725250035

`A121261(A284995(n+2))`
-/

namespace A393177.P11048867814725250035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121261 (A284995 (n + 2)).toNat

end

end A393177.P11048867814725250035

namespace A393177

/-- `A121261(A284995(n+2))` -/
def P11048867814725250035.Spec : Prop :=
  ∀ n, P11048867814725250035.a n = A393177 n

end A393177

/-!
# A393178: Main diagonal of A171698.

The programs for A393178, there is no canonical definition to state claims against.
-/

/-! ## A393178.P5278304418049041291

`A171698(C(n+n+1, 2)+n)`
-/

namespace A393178.P5278304418049041291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171698 (Nat.choose (n + n + 1) 2 + n)

end

end A393178.P5278304418049041291

/-! ## A393178.P10392738308451558919

`A274292(2*n²)`
-/

namespace A393178.P10392738308451558919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274292 (2 * n ^ 2)

end

end A393178.P10392738308451558919

/-! ## A393178.P13742230340460947646

`A375659(A117625(n))`
-/

namespace A393178.P13742230340460947646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375659 (A117625 n).toNat

end

end A393178.P13742230340460947646

/-!
# A393179: Number of k <= 2^(n-1) such that tau(k) = n where tau = A000005.

The programs for A393179, there is no canonical definition to state claims against.
-/

/-! ## A393179.P7762010880899030332

`A067004(2^n)`
-/

namespace A393179.P7762010880899030332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067004 (2 ^ n)

end

end A393179.P7762010880899030332

/-! ## A393179.P1308708798673797299

`1+A047983(2^n)`
-/

namespace A393179.P1308708798673797299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A047983 (2 ^ n)

end

end A393179.P1308708798673797299

/-! ## A393179.P13664404408305735020

`A047983(A000079(n))+1`
-/

namespace A393179.P13664404408305735020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047983 (A000079 n).toNat + 1

end

end A393179.P13664404408305735020

/-!
# A393181: G.f. A(x) satisfies: A(x) = 1 + x + x^2 + x^3 * A(x)^2 / (1 - x).

The programs for A393181, there is no canonical definition to state claims against.
-/

/-! ## A393181.P18176372645678289323

`A105224(A247103(n))`
-/

namespace A393181.P18176372645678289323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105224 (A247103 n).toNat

end

end A393181.P18176372645678289323

/-! ## A393181.P1418992031644509491

`A099258(A360811(n))`
-/

namespace A393181.P1418992031644509491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099258 (A360811 n).toNat

end

end A393181.P1418992031644509491

/-! ## A393181.P12888350916772838390

`A110029(A360889(n))`
-/

namespace A393181.P12888350916772838390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110029 (A360889 n).toNat

end

end A393181.P12888350916772838390

/-! ## A393181.P13026506107116495267

`A167025(A325473(n))`
-/

namespace A393181.P13026506107116495267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167025 (A325473 n).toNat

end

end A393181.P13026506107116495267

/-! ## A393181.P14954685423360509057

`A299703(A346733(n))`
-/

namespace A393181.P14954685423360509057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299703 (A346733 n).toNat

end

end A393181.P14954685423360509057

/-!
# A393184: Numbers that are the larger of two distinct positive integers with opposite abundances, where this pair of abundances occurs for the first time; sorted by the larger term.

The programs for A393184, there is no canonical definition to state claims against.
-/

/-! ## A393184.P8257552050249436308

`∩[A324652(n+1), A377286(n+1)]`
-/

namespace A393184.P8257552050249436308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324652 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377286 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393184.P8257552050249436308

/-! ## A393184.P4520029249135102008

`A324652(A020639(∑{e}[5^n+1, #]!)+n+1)`
-/

namespace A393184.P4520029249135102008
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 ^ n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324652 (A020639 (Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) + (n + 1 : ℤ)).toNat

end

end A393184.P4520029249135102008

/-!
# A393186: a(n) is the abundance of A393184(n) or, equivalently, the deficiency of A393185(n).

The programs for A393186, there is no canonical definition to state claims against.
-/

/-! ## A393186.P15258775732654723333

`2*A393185(n+1)-A000203(A393185(n+1))`
-/

namespace A393186.P15258775732654723333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A393185 (n + 1) - A000203 (A393185 (n + 1)).toNat

end

end A393186.P15258775732654723333

/-! ## A393186.P17039501609721994598

`A000203(A393184(n+1))-2*A393184(n+1)`
-/

namespace A393186.P17039501609721994598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A393184 (n + 1)).toNat - 2 * A393184 (n + 1)

end

end A393186.P17039501609721994598

/-! ## A393186.P14135952218684352362

`A393185(n+1)-A393184(n+1)+(A000203(A393184(n+1))-A000203(A393185(n+1)))/2`
-/

namespace A393186.P14135952218684352362
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A393185 (n + 1) - A393184 (n + 1) : ℚ) + (A000203 (A393184 (n + 1)).toNat - A000203 (A393185 (n + 1)).toNat : ℚ) / 2

end

end A393186.P14135952218684352362

/-! ## A393186.P6106034986609492782

`A033879(A393185(n+1))`
-/

namespace A393186.P6106034986609492782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033879 (A393185 (n + 1)).toNat

end

end A393186.P6106034986609492782

/-! ## A393186.P8783675974056045949

`A033880(A393184(n+1))`
-/

namespace A393186.P8783675974056045949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033880 (A393184 (n + 1)).toNat

end

end A393186.P8783675974056045949

/-!
# A393187: a(n) = n XOR (2 * (n AND -n)) assuming a two's complement representation of negative values.

The programs for A393187, the canonical program `A393187.P13182081975145190387` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393187 has offset 1).

The definition of A393187 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A393187.P13182081975145190387

`1+xor(1+xor(1+n, n), n)`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393187

/-- `1+xor(1+xor(1+n, n), n)` -/
def P13182081975145190387.Spec : Prop :=
  ∀ n, (P13182081975145190387.a n : ℤ) = A393187 (n + 1)

theorem P13182081975145190387.correct : P13182081975145190387.Spec := by
  intro n
  simp only [A393187, Nat.add_sub_cancel]

end A393187

/-! ## A393187.P15411090331447551801

`xor(n, A088837(1+n))`
-/

namespace A393187.P15411090331447551801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (A088837 (1 + n))

end

end A393187.P15411090331447551801

namespace A393187

/-- `xor(n, A088837(1+n))` -/
def P15411090331447551801.Spec : Prop :=
  ∀ n, P15411090331447551801.a n = A393187 (n + 1)

end A393187

/-! ## A393187.P13231738791186578866

`xor(n, A100892(n+1)+1)`
-/

namespace A393187.P13231738791186578866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (A100892 (n + 1) + 1)

end

end A393187.P13231738791186578866

namespace A393187

/-- `xor(n, A100892(n+1)+1)` -/
def P13231738791186578866.Spec : Prop :=
  ∀ n, P13231738791186578866.a n = A393187 (n + 1)

end A393187

/-! ## A393187.P11081436829115968398

`xor(1+n, A171977(n+1))`
-/

namespace A393187.P11081436829115968398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (1 + n : ℤ) (A171977 (n + 1))

end

end A393187.P11081436829115968398

namespace A393187

/-- `xor(1+n, A171977(n+1))` -/
def P11081436829115968398.Spec : Prop :=
  ∀ n, P11081436829115968398.a n = A393187 (n + 1)

end A393187

/-! ## A393187.P2456039617123935891

`xor(n, A059159(n+1)-1)`
-/

namespace A393187.P2456039617123935891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (A059159 (n + 1) - 1)

end

end A393187.P2456039617123935891

namespace A393187

/-- `xor(n, A059159(n+1)-1)` -/
def P2456039617123935891.Spec : Prop :=
  ∀ n, P2456039617123935891.a n = A393187 (n + 1)

end A393187

/-! ## A393187.P3345189115487945015

`xor(n, A393210(n+1)+2)`
-/

namespace A393187.P3345189115487945015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (A393210 (n + 1) + 2)

end

end A393187.P3345189115487945015

namespace A393187

/-- `xor(n, A393210(n+1)+2)` -/
def P3345189115487945015.Spec : Prop :=
  ∀ n, P3345189115487945015.a n = A393187 (n + 1)

end A393187

/-! ## A393187.P5417821954376254494

`xor(A004442(n), A100892(n+1))`
-/

namespace A393187.P5417821954376254494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A004442 n) (A100892 (n + 1))

end

end A393187.P5417821954376254494

namespace A393187

/-- `xor(A004442(n), A100892(n+1))` -/
def P5417821954376254494.Spec : Prop :=
  ∀ n, P5417821954376254494.a n = A393187 (n + 1)

end A393187

/-! ## A393187.P18116751443346327084

`xor(A048724(n), A144396(n+1))`
-/

namespace A393187.P18116751443346327084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A048724 n) (A144396 (n + 1))

end

end A393187.P18116751443346327084

namespace A393187

/-- `xor(A048724(n), A144396(n+1))` -/
def P18116751443346327084.Spec : Prop :=
  ∀ n, P18116751443346327084.a n = A393187 (n + 1)

end A393187

/-! ## A393187.P7122769465088562023

`xor(A004443(n), A393210(n+1))`
-/

namespace A393187.P7122769465088562023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A004443 n) (A393210 (n + 1))

end

end A393187.P7122769465088562023

namespace A393187

/-- `xor(A004443(n), A393210(n+1))` -/
def P7122769465088562023.Spec : Prop :=
  ∀ n, P7122769465088562023.a n = A393187 (n + 1)

end A393187

/-! ## A393187.P10683693069307695603

`A000265(A002516(n+1))*A006519(n+1)`
-/

namespace A393187.P10683693069307695603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A002516 (n + 1)).toNat * A006519 (n + 1)

end

end A393187.P10683693069307695603

namespace A393187

/-- `A000265(A002516(n+1))*A006519(n+1)` -/
def P10683693069307695603.Spec : Prop :=
  ∀ n, P10683693069307695603.a n = A393187 (n + 1)

end A393187

/-! ## A393187.P16909098857570821488

`xor(n, A014601(xor(n+1, n)))`
-/

namespace A393187.P16909098857570821488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (A014601 (Nat.xor (n + 1) n))

end

end A393187.P16909098857570821488

namespace A393187

/-- `xor(n, A014601(xor(n+1, n)))` -/
def P16909098857570821488.Spec : Prop :=
  ∀ n, P16909098857570821488.a n = A393187 (n + 1)

end A393187

/-! ## A393187.P2937991271777059827

`xor(A038712(2*(n+1)), n)`
-/

namespace A393187.P2937991271777059827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A038712 (2 * (n + 1))) (n : ℤ)

end

end A393187.P2937991271777059827

namespace A393187

/-- `xor(A038712(2*(n+1)), n)` -/
def P2937991271777059827.Spec : Prop :=
  ∀ n, P2937991271777059827.a n = A393187 (n + 1)

end A393187

/-! ## A393187.P13183477360166791209

`A055975(2*(n+1))+n+1`
-/

namespace A393187.P13183477360166791209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055975 (2 * (n + 1)) + (n + 1 : ℤ)

end

end A393187.P13183477360166791209

namespace A393187

/-- `A055975(2*(n+1))+n+1` -/
def P13183477360166791209.Spec : Prop :=
  ∀ n, P13183477360166791209.a n = A393187 (n + 1)

end A393187

/-!
# A393188: a(n) = u(n) OR (u(n) - 1) where u(n) = n + (n AND -n) assuming a two's complement representation for negative values.

The programs for A393188, the canonical program `A393188.P11336664658631460139` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393188 has offset 1).

The definition of A393188 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A393188.P11336664658631460139

`or(n+2, n+xor(n+1, n))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393188

/-- `or(n+2, n+xor(n+1, n))` -/
def P11336664658631460139.Spec : Prop :=
  ∀ n, (P11336664658631460139.a n : ℤ) = A393188 (n + 1)

theorem P11336664658631460139.correct : P11336664658631460139.Spec := by
  intro n
  simp only [A393188, Nat.add_sub_cancel]

end A393188

/-! ## A393188.P2899371195708867049

`or(or(n+1, n)+1, or(n+1, n))`
-/

namespace A393188.P2899371195708867049
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (Nat.lor (n + 1) n + 1) (Nat.lor (n + 1) n)

end

end A393188.P2899371195708867049

namespace A393188

/-- `or(or(n+1, n)+1, or(n+1, n))` -/
def P2899371195708867049.Spec : Prop :=
  ∀ n, (P2899371195708867049.a n : ℤ) = A393188 (n + 1)

end A393188

/-! ## A393188.P12136682036163087865

`or(n, A349102(n+1))`
-/

namespace A393188.P12136682036163087865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (A349102 (n + 1))

end

end A393188.P12136682036163087865

namespace A393188

/-- `or(n, A349102(n+1))` -/
def P12136682036163087865.Spec : Prop :=
  ∀ n, P12136682036163087865.a n = A393188 (n + 1)

end A393188

/-! ## A393188.P10509793686639056668

`or(1+n, A100710(n+1))`
-/

namespace A393188.P10509793686639056668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (1 + n : ℤ) (A100710 (n + 1))

end

end A393188.P10509793686639056668

namespace A393188

/-- `or(1+n, A100710(n+1))` -/
def P10509793686639056668.Spec : Prop :=
  ∀ n, P10509793686639056668.a n = A393188 (n + 1)

end A393188

/-! ## A393188.P3328427087021795834

`or(n+1, A171977(n+1)+n)`
-/

namespace A393188.P3328427087021795834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n + 1 : ℤ) (A171977 (n + 1) + (n : ℤ))

end

end A393188.P3328427087021795834

namespace A393188

/-- `or(n+1, A171977(n+1)+n)` -/
def P3328427087021795834.Spec : Prop :=
  ∀ n, P3328427087021795834.a n = A393188 (n + 1)

end A393188

/-! ## A393188.P12024659122771218116

`or(A038712(or(n+1, n)+1), n)`
-/

namespace A393188.P12024659122771218116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A038712 (Nat.lor (n + 1) n + 1)) (n : ℤ)

end

end A393188.P12024659122771218116

namespace A393188

/-- `or(A038712(or(n+1, n)+1), n)` -/
def P12024659122771218116.Spec : Prop :=
  ∀ n, P12024659122771218116.a n = A393188 (n + 1)

end A393188

/-! ## A393188.P8825981956778610237

`A086799(or(n, ϕ²-(ϕ-n))+1)`
-/

namespace A393188.P8825981956778610237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086799 (Int.lor (n : ℤ) (SequenceMachineLib.roundAway (Real.goldenRatio ^ 2 - (Real.goldenRatio - (n : ℝ)))) + 1).toNat

end

end A393188.P8825981956778610237

namespace A393188

/-- `A086799(or(n, ϕ²-(ϕ-n))+1)` -/
def P8825981956778610237.Spec : Prop :=
  ∀ n, P8825981956778610237.a n = A393188 (n + 1)

end A393188

/-! ## A393188.P14173174686407006749

`A285326(A285326(n+1))-1`
-/

namespace A393188.P14173174686407006749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285326 (A285326 (n + 1)).toNat - 1

end

end A393188.P14173174686407006749

namespace A393188

/-- `A285326(A285326(n+1))-1` -/
def P14173174686407006749.Spec : Prop :=
  ∀ n, P14173174686407006749.a n = A393188 (n + 1)

end A393188

/-! ## A393188.P8677231112092071109

`A322018(A006519(n+1)+n+1)`
-/

namespace A393188.P8677231112092071109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322018 (A006519 (n + 1) + (n + 1 : ℤ)).toNat

end

end A393188.P8677231112092071109

namespace A393188

/-- `A322018(A006519(n+1)+n+1)` -/
def P8677231112092071109.Spec : Prop :=
  ∀ n, P8677231112092071109.a n = A393188 (n + 1)

end A393188

/-! ## A393188.P5277823607213343962

`A004273(A285326(A140472(n+1)))`
-/

namespace A393188.P5277823607213343962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A285326 (A140472 (n + 1)).toNat).toNat

end

end A393188.P5277823607213343962

namespace A393188

/-- `A004273(A285326(A140472(n+1)))` -/
def P5277823607213343962.Spec : Prop :=
  ∀ n, P5277823607213343962.a n = A393188 (n + 1)

end A393188

/-! ## A393188.P16364007741748414036

`floor(A393189(2*n+1)/2)`
-/

namespace A393188.P16364007741748414036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A393189 (2 * n + 1) : ℚ) / 2⌋

end

end A393188.P16364007741748414036

namespace A393188

/-- `floor(A393189(2*n+1)/2)` -/
def P16364007741748414036.Spec : Prop :=
  ∀ n, P16364007741748414036.a n = A393188 (n + 1)

end A393188

/-! ## A393188.P5248012354898796908

`or(n, A086799(2*(n+1))-n)`
-/

namespace A393188.P5248012354898796908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (A086799 (2 * (n + 1)) - (n : ℤ))

end

end A393188.P5248012354898796908

namespace A393188

/-- `or(n, A086799(2*(n+1))-n)` -/
def P5248012354898796908.Spec : Prop :=
  ∀ n, P5248012354898796908.a n = A393188 (n + 1)

end A393188

/-!
# A393189: Number computed by Wolfram's 2-state 2-symbol Turing machine 3239 when started with n on the tape.

The programs for A393189, there is no canonical definition to state claims against.
-/

/-! ## A393189.P15995985724054644450

`or(n, A393208(2*n+1)-n)`
-/

namespace A393189.P15995985724054644450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (A393208 (2 * n + 1) - (n : ℤ))

end

end A393189.P15995985724054644450

/-! ## A393189.P7702612520973548695

`A393208(A362248(2*(n+1))+A352729(n))`
-/

namespace A393189.P7702612520973548695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393208 (A362248 (2 * (n + 1)) + A352729 n).toNat

end

end A393189.P7702612520973548695

/-! ## A393189.P11027386177293815558

`A393208(A001222(4^n+4^n))`
-/

namespace A393189.P11027386177293815558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393208 (A001222 (4 ^ n + 4 ^ n)).toNat

end

end A393189.P11027386177293815558

/-!
# A393191: Number of purely (not vacuously) transitive relations on an n-set.

The programs for A393191, there is no canonical definition to state claims against.
-/

/-! ## A393191.P1608999290423056381

`A006905(n)-A391878(n)`
-/

namespace A393191.P1608999290423056381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006905 n - A391878 n

end

end A393191.P1608999290423056381

/-! ## A393191.P6103189833872220933

`∑[A348151(A028310(n))]-A391878(n)`
-/

namespace A393191.P6103189833872220933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348151 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A391878 n

end

end A393191.P6103189833872220933

/-! ## A393191.P2070331364436240666

`A394405(n)+A000798(n)-A391878(n)`
-/

namespace A393191.P2070331364436240666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394405 n + A000798 n - A391878 n

end

end A393191.P2070331364436240666

/-! ## A393191.P1508000949401938785

`A395256(n)+A001035(n)-A391878(n)`
-/

namespace A393191.P1508000949401938785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395256 n + A001035 n - A391878 n

end

end A393191.P1508000949401938785

/-! ## A393191.P2088558733952146401

`∑[A348151(A000007(n)+n)]-A391878(n)`
-/

namespace A393191.P2088558733952146401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348151 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A391878 n

end

end A393191.P2088558733952146401

/-!
# A393192: a(n) = 32*n^3 - 72*n^2 + 60*n - 19.

The programs for A393192, the canonical program `A393192.P1074485609385906581` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393192 has offset 1).

The definition of A393192 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `32*(n+1)^3-72*(n+1)²+60*(n+1)-19` (program `A393192.P1074485609385906581`, by `A393192.P1074485609385906581.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A393192.P7284157045089444855

`ogf((1+65x+107x^2+19x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A393192.P7284157045089444855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 65, 107, 19] [1, -4, 6, -4, 1] n

end

end A393192.P7284157045089444855

namespace A393192

/-- `ogf((1+65x+107x^2+19x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P7284157045089444855.Spec : Prop :=
  ∀ n, P7284157045089444855.a n = A393192 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7284157045089444855.correct : P7284157045089444855.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A393192, Nat.add_sub_cancel, A393192.P7284157045089444855.a, A393192.P1074485609385906581.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A393192

/-! ## A393192.P13238799468886911765

`(4*(n+1)-3)^3-8*(4*(n+1)-1)*n²`
-/

namespace A393192.P13238799468886911765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((4 * (n + 1) : ℤ) - 3) ^ 3 - 8 * ((4 * (n + 1) : ℤ) - 1) * (n ^ 2 : ℤ)

end

end A393192.P13238799468886911765

namespace A393192

/-- `(4*(n+1)-3)^3-8*(4*(n+1)-1)*n²` -/
def P13238799468886911765.Spec : Prop :=
  ∀ n, P13238799468886911765.a n = A393192 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P13238799468886911765.correct : P13238799468886911765.Spec := by
  intro n
  simp only [A393192, Nat.add_sub_cancel, A393192.P13238799468886911765.a, A393192.P1074485609385906581.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A393192

/-! ## A393192.P1074485609385906581

`32*(n+1)^3-72*(n+1)²+60*(n+1)-19`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393192

/-- `32*(n+1)^3-72*(n+1)²+60*(n+1)-19` -/
def P1074485609385906581.Spec : Prop :=
  ∀ n, P1074485609385906581.a n = A393192 (n + 1)

theorem P1074485609385906581.correct : P1074485609385906581.Spec := by
  intro n
  simp only [A393192, Nat.add_sub_cancel]

end A393192

/-! ## A393192.P6014021391435292279

`2*Δ[C(2*n, 2)²]-1`
-/

namespace A393192.P6014021391435292279
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) 2 ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) - 1

end

end A393192.P6014021391435292279

namespace A393192

/-- `2*Δ[C(2*n, 2)²]-1` -/
def P6014021391435292279.Spec : Prop :=
  ∀ n, P6014021391435292279.a n = A393192 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6014021391435292279.correct : P6014021391435292279.Spec := by
  intro n
  simp only [A393192, Nat.add_sub_cancel, A393192.P6014021391435292279.f1, A393192.P6014021391435292279.a, A393192.P1074485609385906581.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A393192

/-! ## A393192.P17462306135293199501

`A382973(Δ[n²])`
-/

namespace A393192.P17462306135293199501
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382973 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A393192.P17462306135293199501

namespace A393192

/-- `A382973(Δ[n²])` -/
def P17462306135293199501.Spec : Prop :=
  ∀ n, P17462306135293199501.a n = A393192 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17462306135293199501.correct : P17462306135293199501.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393192] [A393192.P17462306135293199501.f1, A393192.P17462306135293199501.a, A393192.P1074485609385906581.a] [A382973, A382973.P15428187107624024989.a]

end A393192

/-! ## A393192.P2634777994853749164

`A132127(3*n+n+1)`
-/

namespace A393192.P2634777994853749164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132127 (3 * n + (n + 1))

end

end A393192.P2634777994853749164

namespace A393192

/-- `A132127(3*n+n+1)` -/
def P2634777994853749164.Spec : Prop :=
  ∀ n, P2634777994853749164.a n = A393192 (n + 1)

end A393192

/-! ## A393192.P2573034584782551098

`∩[A132127(n+1), A382973(n+1)]`
-/

namespace A393192.P2573034584782551098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132127 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382973 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393192.P2573034584782551098

namespace A393192

/-- `∩[A132127(n+1), A382973(n+1)]` -/
def P2573034584782551098.Spec : Prop :=
  ∀ n, (P2573034584782551098.a n : ℤ) = A393192 (n + 1)

end A393192

/-!
# A393199: a(n) is the least m such that the base m expansion of n contains exactly two ones.

The programs for A393199, there is no canonical definition to state claims against.
-/

/-! ## A393199.P12256634422448351946

`gcd(A122618(A129988(n)), n+1)+1`
-/

namespace A393199.P12256634422448351946
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A122618 (A129988 n).toNat) (n + 1 : ℤ) + 1

end

end A393199.P12256634422448351946

