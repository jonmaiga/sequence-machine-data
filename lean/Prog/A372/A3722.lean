import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C003
import Seq.B006.C000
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A372200: E.g.f. A(x) satisfies A(x) = exp( 2 * x / (1 - x * A(x)^(1/2))^2 ).

The programs for A372200, there is no canonical definition to state claims against.
-/

/-! ## A372200.P9190923605654160930

`A023807((n+1)*n^n+1)`
-/

namespace A372200.P9190923605654160930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023807 ((n + 1) * n ^ n + 1)

end

end A372200.P9190923605654160930

/-!
# A372202: E.g.f. A(x) satisfies A(x) = exp( 2 * x * (1 + x * A(x)^(1/2))^2 ).

The programs for A372202, there is no canonical definition to state claims against.
-/

/-! ## A372202.P8967576580816759087

`A060973((n+3)^n+n+1)`
-/

namespace A372202.P8967576580816759087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060973 ((n + 3) ^ n + (n + 1))

end

end A372202.P8967576580816759087

/-!
# A372203: E.g.f. A(x) satisfies A(x) = exp( 3 * x * (1 + x * A(x)^(1/3))^3 ).

The programs for A372203, there is no canonical definition to state claims against.
-/

/-! ## A372203.P14012761498316213370

`A300235(A363006(n))+A236770(n)`
-/

namespace A372203.P14012761498316213370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300235 (A363006 n).toNat + A236770 n

end

end A372203.P14012761498316213370

/-!
# A372205: a(n) = (-1)^n*a((n - 2^A007814(n))/2) + a(floor((2*n - 2^A007814(n))/2)) for n > 0 and a(0) = 1.

The programs for A372205, the canonical program `A372205.P8398281046845519076` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372205 has offset 0).

The definition of A372205 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(-1)^n*a((n-2^A007814(n))/2)+a(floor((2*n-2^A007814(n))/2))` (program `A372205.P8398281046845519076`, by `A372205.P8398281046845519076.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A372205.P8398281046845519076

`(-1)^n*a((n-2^A007814(n))/2)+a(floor((2*n-2^A007814(n))/2))` with `a(0)=1`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A372205

/-- `(-1)^n*a((n-2^A007814(n))/2)+a(floor((2*n-2^A007814(n))/2))` -/
def P8398281046845519076.Spec : Prop :=
  ∀ n, P8398281046845519076.a n = A372205 n

theorem P8398281046845519076.correct : P8398281046845519076.Spec := by
  intro n
  simp only [A372205]

end A372205

/-! ## A372205.P6296659423193432013

`A037906(A281525(n+1))`
-/

namespace A372205.P6296659423193432013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037906 (A281525 (n + 1)).toNat

end

end A372205.P6296659423193432013

namespace A372205

/-- `A037906(A281525(n+1))` -/
def P6296659423193432013.Spec : Prop :=
  ∀ n, P6296659423193432013.a n = A372205 n

end A372205

/-! ## A372205.P15251689115644945845

`A001222(A186757(2*n)+ceil(xor(1, n)/6))`
-/

namespace A372205.P15251689115644945845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A186757 (2 * n) + ⌈(Nat.xor 1 n : ℚ) / 6⌉).toNat

end

end A372205.P15251689115644945845

namespace A372205

/-- `A001222(A186757(2*n)+ceil(xor(1, n)/6))` -/
def P15251689115644945845.Spec : Prop :=
  ∀ n, P15251689115644945845.a n = A372205 n

end A372205

/-! ## A372205.P4916483250691035516

`gcd(A038021(n), A254011(A296295(n)))`
-/

namespace A372205.P4916483250691035516
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A038021 n) (A254011 (A296295 n).toNat)

end

end A372205.P4916483250691035516

namespace A372205

/-- `gcd(A038021(n), A254011(A296295(n)))` -/
def P4916483250691035516.Spec : Prop :=
  ∀ n, (P4916483250691035516.a n : ℤ) = A372205 n

end A372205

/-! ## A372205.P3854425800661288046

`A124769(A391629(n+1)-A240855(n))`
-/

namespace A372205.P3854425800661288046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124769 (A391629 (n + 1) - A240855 n).toNat

end

end A372205.P3854425800661288046

namespace A372205

/-- `A124769(A391629(n+1)-A240855(n))` -/
def P3854425800661288046.Spec : Prop :=
  ∀ n, P3854425800661288046.a n = A372205 n

end A372205

/-!
# A372209: Primes p_1 where products m of k = 3 consecutive primes p_1..p_k are such that only p_1 < m^(1/k).

The programs for A372209, the canonical program `A372209.P616246694490321131` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372209 has offset 1).

The definition of A372209 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5198 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A372209.P11475051197490986517

`∪[A122535(n+1), A147812(n+1)]`
-/

namespace A372209.P11475051197490986517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122535 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147812 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A372209.P11475051197490986517

namespace A372209

/-- `∪[A122535(n+1), A147812(n+1)]` -/
def P11475051197490986517.Spec : Prop :=
  ∀ n, (P11475051197490986517.a n : ℤ) = A372209 (n + 1)

end A372209

/-! ## A372209.P616246694490321131

`A008578(A046868(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A372209

/-- `A008578(A046868(n+1))` -/
def P616246694490321131.Spec : Prop :=
  ∀ n, P616246694490321131.a n = A372209 (n + 1)

theorem P616246694490321131.correct : P616246694490321131.Spec := by
  intro n
  simp only [A372209, Nat.add_sub_cancel]

end A372209

/-! ## A372209.P12663575956387701172

`A000040(A333231(1+n))`
-/

namespace A372209.P12663575956387701172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A333231 (1 + n)).toNat

end

end A372209.P12663575956387701172

namespace A372209

/-- `A000040(A333231(1+n))` -/
def P12663575956387701172.Spec : Prop :=
  ∀ n, P12663575956387701172.a n = A372209 (n + 1)

end A372209

/-! ## A372209.P6699495491946006449

`A158611(A046868(n+1)+1)`
-/

namespace A372209.P6699495491946006449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A046868 (n + 1) + 1).toNat

end

end A372209.P6699495491946006449

namespace A372209

/-- `A158611(A046868(n+1)+1)` -/
def P6699495491946006449.Spec : Prop :=
  ∀ n, P6699495491946006449.a n = A372209 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6699495491946006449.correct : P6699495491946006449.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A372209] [A372209.P6699495491946006449.a, A372209.P616246694490321131.a] [A008578, A008578.P3639467937083264764.a, A046868, A046868.P3478574669204923049.f1, A046868.P3478574669204923049.f2, A046868.P3478574669204923049.a, A158611, A158611.P9275629407611603775.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A036263, A036263.P14888342997651084870.a, A001223, A001223.P5034056745985311719.a]

end A372209

/-! ## A372209.P14728680101877661009

`A006093(A333231(n+1))+1`
-/

namespace A372209.P14728680101877661009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (A333231 (n + 1)).toNat + 1

end

end A372209.P14728680101877661009

namespace A372209

/-- `A006093(A333231(n+1))+1` -/
def P14728680101877661009.Spec : Prop :=
  ∀ n, P14728680101877661009.a n = A372209 (n + 1)

end A372209

/-! ## A372209.P1644025002071924160

`A006005(A046868(n+1)-1)`
-/

namespace A372209.P1644025002071924160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (A046868 (n + 1) - 1).toNat

end

end A372209.P1644025002071924160

namespace A372209

/-- `A006005(A046868(n+1)-1)` -/
def P1644025002071924160.Spec : Prop :=
  ∀ n, P1644025002071924160.a n = A372209 (n + 1)

end A372209

/-! ## A372209.P3452040136564594349

`A065091(lt[A001223(n+2), A076368(n+2)])`
-/

namespace A372209.P3452040136564594349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076368 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A372209.P3452040136564594349

namespace A372209

/-- `A065091(lt[A001223(n+2), A076368(n+2)])` -/
def P3452040136564594349.Spec : Prop :=
  ∀ n, P3452040136564594349.a n = A372209 (n + 1)

end A372209

/-! ## A372209.P16098410885541196070

`A064989(A046869(n+1))`
-/

namespace A372209.P16098410885541196070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (A046869 (n + 1)).toNat

end

end A372209.P16098410885541196070

namespace A372209

/-- `A064989(A046869(n+1))` -/
def P16098410885541196070.Spec : Prop :=
  ∀ n, P16098410885541196070.a n = A372209 (n + 1)

end A372209

/-!
# A372210: Product of n!, n-th Pell number and n-th harmonic number.

The programs for A372210, the canonical program `A372210.P7092640518957855852` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372210 has offset 1).

The definition of A372210 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372210.P7092640518957855852

`(n+1)!*A000129(n+1)*A001008(n+1)/A002805(n+1)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A372210

/-- `(n+1)!*A000129(n+1)*A001008(n+1)/A002805(n+1)` -/
def P7092640518957855852.Spec : Prop :=
  ∀ n, P7092640518957855852.a n = (A372210 (n + 1) : ℚ)

end A372210

/-! ## A372210.P5506507804176146145

`∑[A001333(n)]*Δ[A097422(n)]`
-/

namespace A372210.P5506507804176146145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097422 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (f2 (n + 1) - f2 n)

end

end A372210.P5506507804176146145

namespace A372210

/-- `∑[A001333(n)]*Δ[A097422(n)]` -/
def P5506507804176146145.Spec : Prop :=
  ∀ n, P5506507804176146145.a n = A372210 (n + 1)

end A372210

/-! ## A372210.P31294874208651624

`∑[A001333(n)]*A000254(n+1)`
-/

namespace A372210.P31294874208651624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000254 (n + 1)

end

end A372210.P31294874208651624

namespace A372210

/-- `∑[A001333(n)]*A000254(n+1)` -/
def P31294874208651624.Spec : Prop :=
  ∀ n, P31294874208651624.a n = A372210 (n + 1)

end A372210

/-! ## A372210.P357043935917475845

`record[A054456(n)*A256589(n+1)]`
-/

namespace A372210.P357043935917475845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054456 n * A256589 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A372210.P357043935917475845

namespace A372210

/-- `record[A054456(n)*A256589(n+1)]` -/
def P357043935917475845.Spec : Prop :=
  ∀ n, P357043935917475845.a n = A372210 (n + 1)

end A372210

/-! ## A372210.P15517539447303894858

`A000129(n+1)*A000254(n+1)`
-/

namespace A372210.P15517539447303894858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (n + 1) * A000254 (n + 1)

end

end A372210.P15517539447303894858

namespace A372210

/-- `A000129(n+1)*A000254(n+1)` -/
def P15517539447303894858.Spec : Prop :=
  ∀ n, P15517539447303894858.a n = A372210 (n + 1)

end A372210

/-! ## A372210.P14133984707994244128

`A163932(A000124(n))*A247311(3*n+4)`
-/

namespace A372210.P14133984707994244128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163932 (A000124 n).toNat * A247311 (3 * n + 4)

end

end A372210.P14133984707994244128

namespace A372210

/-- `A163932(A000124(n))*A247311(3*n+4)` -/
def P14133984707994244128.Spec : Prop :=
  ∀ n, P14133984707994244128.a n = A372210 (n + 1)

end A372210

/-!
# A372211: a(n) = [x^n] f(x)^n, where f(x) = (1 - x^5)^5/((1 - x^2)^2 * (1 - x^3)^3).

The programs for A372211, there is no canonical definition to state claims against.
-/

/-! ## A372211.P16000462388413778981

`A321391(A349081(n+1))`
-/

namespace A372211.P16000462388413778981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321391 (A349081 (n + 1)).toNat

end

end A372211.P16000462388413778981

/-! ## A372211.P15652366767066044029

`∑{d}[n, #%#²]^A001221(A001827(n))`
-/

namespace A372211.P15652366767066044029
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d % d ^ 2 : ℕ) : ℚ) ^ (A001221 (A001827 n).toNat : ℤ)

end

end A372211.P15652366767066044029

/-!
# A372216: Product of n-th Pell number and n-th Catalan number: a(n) = A000129(n)*A000108(n).

The programs for A372216, the canonical program `A372216.P15635570917463932897` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372216 has offset 1).

The definition of A372216 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000129(n+1)*A000108(n+1)` (program `A372216.P15635570917463932897`, by `A372216.P15635570917463932897.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A372216.P15635570917463932897

`A000129(n+1)*A000108(n+1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A372216

/-- `A000129(n+1)*A000108(n+1)` -/
def P15635570917463932897.Spec : Prop :=
  ∀ n, P15635570917463932897.a n = A372216 (n + 1)

theorem P15635570917463932897.correct : P15635570917463932897.Spec := by
  intro n
  simp only [A372216, Nat.add_sub_cancel]

end A372216

/-! ## A372216.P14421346659649533734

`record[C(n+1, lcm(2, n+2)/2)/(n+1)]*A000129(n+1)`
-/

namespace A372216.P14421346659649533734
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 1) (SequenceMachineLib.roundAway ((Nat.lcm 2 (n + 2) : ℚ) / 2)).toNat : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * (A000129 (n + 1) : ℚ)

end

end A372216.P14421346659649533734

namespace A372216

/-- `record[C(n+1, lcm(2, n+2)/2)/(n+1)]*A000129(n+1)` -/
def P14421346659649533734.Spec : Prop :=
  ∀ n, P14421346659649533734.a n = (A372216 (n + 1) : ℚ)

end A372216

/-! ## A372216.P12317389536692167458

`ratio[A000108(n)]*A098616(n)`
-/

namespace A372216.P12317389536692167458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ) * (A098616 n : ℚ)

end

end A372216.P12317389536692167458

namespace A372216

/-- `ratio[A000108(n)]*A098616(n)` -/
def P12317389536692167458.Spec : Prop :=
  ∀ n, P12317389536692167458.a n = (A372216 (n + 1) : ℚ)

end A372216

/-! ## A372216.P8089668768918193984

`∑[A001333(n)]*A000108(n+1)`
-/

namespace A372216.P8089668768918193984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000108 (n + 1)

end

end A372216.P8089668768918193984

namespace A372216

/-- `∑[A001333(n)]*A000108(n+1)` -/
def P8089668768918193984.Spec : Prop :=
  ∀ n, P8089668768918193984.a n = A372216 (n + 1)

end A372216

/-! ## A372216.P9740504805728129804

`Δ[A014137(n)]*A000129(n+1)`
-/

namespace A372216.P9740504805728129804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014137 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000129 (n + 1)

end

end A372216.P9740504805728129804

namespace A372216

/-- `Δ[A014137(n)]*A000129(n+1)` -/
def P9740504805728129804.Spec : Prop :=
  ∀ n, P9740504805728129804.a n = A372216 (n + 1)

end A372216

/-! ## A372216.P9388567807317893097

`A000108(n+1)*A215928(n+1)`
-/

namespace A372216.P9388567807317893097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (n + 1) * A215928 (n + 1)

end

end A372216.P9388567807317893097

namespace A372216

/-- `A000108(n+1)*A215928(n+1)` -/
def P9388567807317893097.Spec : Prop :=
  ∀ n, P9388567807317893097.a n = A372216 (n + 1)

end A372216

/-! ## A372216.P2176421469112022863

`A000129(n+1)*A120588(n+2)`
-/

namespace A372216.P2176421469112022863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (n + 1) * A120588 (n + 2)

end

end A372216.P2176421469112022863

namespace A372216

/-- `A000129(n+1)*A120588(n+2)` -/
def P2176421469112022863.Spec : Prop :=
  ∀ n, P2176421469112022863.a n = A372216 (n + 1)

end A372216

/-! ## A372216.P6792380775891680055

`Δ[A171842(n+1)]*A000108(n+1)`
-/

namespace A372216.P6792380775891680055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171842 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000108 (n + 1)

end

end A372216.P6792380775891680055

namespace A372216

/-- `Δ[A171842(n+1)]*A000108(n+1)` -/
def P6792380775891680055.Spec : Prop :=
  ∀ n, P6792380775891680055.a n = A372216 (n + 1)

end A372216

/-! ## A372216.P5185837667633696708

`A000108(n+1)/A000108(n)*A098616(n)`
-/

namespace A372216.P5185837667633696708
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000108 (n + 1) : ℚ) / (A000108 n : ℚ) * (A098616 n : ℚ)

end

end A372216.P5185837667633696708

namespace A372216

/-- `A000108(n+1)/A000108(n)*A098616(n)` -/
def P5185837667633696708.Spec : Prop :=
  ∀ n, P5185837667633696708.a n = (A372216 (n + 1) : ℚ)

end A372216

/-! ## A372216.P14419616793180401508

`(A014138(n+1)-A014138(n))*A000129(n+1)`
-/

namespace A372216.P14419616793180401508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014138 (n + 1) - A014138 n) * A000129 (n + 1)

end

end A372216.P14419616793180401508

namespace A372216

/-- `(A014138(n+1)-A014138(n))*A000129(n+1)` -/
def P14419616793180401508.Spec : Prop :=
  ∀ n, P14419616793180401508.a n = A372216 (n + 1)

end A372216

/-!
# A372218: a(n) is the number of ways to select three distinct points of an n X n grid forming a triangle whose sides do not pass through a grid point.

The programs for A372218, there is no canonical definition to state claims against.
-/

/-! ## A372218.P15161938838941647963

`A215812(A194627(2*n+1))-1`
-/

namespace A372218.P15161938838941647963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215812 (A194627 (2 * n + 1)).toNat - 1

end

end A372218.P15161938838941647963

/-!
# A372225: a(n) = Fibonacci(n+1)*Fibonacci(2n).

The programs for A372225, the canonical program `A372225.P17692099479850758134` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372225 has offset 1).

The definition of A372225 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(n+2)*A000045(2*(n+1))` (program `A372225.P17692099479850758134`, by `A372225.P17692099479850758134.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A372225.P3434066185731008260

`ogf((1+3x)/(1-3x-6x^2+3x^3+x^4))`
-/

namespace A372225.P3434066185731008260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3] [1, -3, -6, 3, 1] n

end

end A372225.P3434066185731008260

namespace A372225

/-- `ogf((1+3x)/(1-3x-6x^2+3x^3+x^4))` -/
def P3434066185731008260.Spec : Prop :=
  ∀ n, P3434066185731008260.a n = A372225 (n + 1)

end A372225

/-! ## A372225.P17692099479850758134

`A000045(n+2)*A000045(2*(n+1))`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A372225

/-- `A000045(n+2)*A000045(2*(n+1))` -/
def P17692099479850758134.Spec : Prop :=
  ∀ n, P17692099479850758134.a n = A372225 (n + 1)

theorem P17692099479850758134.correct : P17692099479850758134.Spec := by
  intro n
  simp only [A372225, Nat.add_sub_cancel]

end A372225

/-! ## A372225.P9263412910623084939

`A000045(3*(n+1))-ceil(ϕ*a(n-1))` with `a(0)=1`
-/

namespace A372225.P9263412910623084939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000045 (3 * (n + 1)) - ⌈Real.goldenRatio * (a (n - 1) : ℝ)⌉

end

end A372225.P9263412910623084939

namespace A372225

/-- `A000045(3*(n+1))-ceil(ϕ*a(n-1))` -/
def P9263412910623084939.Spec : Prop :=
  ∀ n, P9263412910623084939.a n = A372225 (n + 1)

end A372225

/-! ## A372225.P13308584050102845573

`A000045(3*n+3)-round(ϕ*a(n-1))` with `a(0)=1`
-/

namespace A372225.P13308584050102845573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000045 (3 * n + 3) - SequenceMachineLib.roundAway (Real.goldenRatio * (a (n - 1) : ℝ))

end

end A372225.P13308584050102845573

namespace A372225

/-- `A000045(3*n+3)-round(ϕ*a(n-1))` -/
def P13308584050102845573.Spec : Prop :=
  ∀ n, P13308584050102845573.a n = A372225 (n + 1)

end A372225

/-! ## A372225.P11576701330158533013

`A212804(3*n+4)-round(ϕ*a(n-1))` with `a(0)=1`
-/

namespace A372225.P11576701330158533013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A212804 (3 * n + 4) - SequenceMachineLib.roundAway (Real.goldenRatio * (a (n - 1) : ℝ))

end

end A372225.P11576701330158533013

namespace A372225

/-- `A212804(3*n+4)-round(ϕ*a(n-1))` -/
def P11576701330158533013.Spec : Prop :=
  ∀ n, P11576701330158533013.a n = A372225 (n + 1)

end A372225

/-! ## A372225.P2818009358052180093

`A001611(3*(n+1))-(round(ϕ*a(n-1))+1)` with `a(0)=1`
-/

namespace A372225.P2818009358052180093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001611 (3 * (n + 1)) - (SequenceMachineLib.roundAway (Real.goldenRatio * (a (n - 1) : ℝ)) + 1)

end

end A372225.P2818009358052180093

namespace A372225

/-- `A001611(3*(n+1))-(round(ϕ*a(n-1))+1)` -/
def P2818009358052180093.Spec : Prop :=
  ∀ n, P2818009358052180093.a n = A372225 (n + 1)

end A372225

/-! ## A372225.P4465398141435396147

`A237268(n+1)*A373566(n)`
-/

namespace A372225.P4465398141435396147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237268 (n + 1) * A373566 n

end

end A372225.P4465398141435396147

namespace A372225

/-- `A237268(n+1)*A373566(n)` -/
def P4465398141435396147.Spec : Prop :=
  ∀ n, P4465398141435396147.a n = A372225 (n + 1)

end A372225

/-! ## A372225.P7707428624386363901

`Δ[A064831(n)]*A000204(n+1)`
-/

namespace A372225.P7707428624386363901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064831 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000204 (n + 1)

end

end A372225.P7707428624386363901

namespace A372225

/-- `Δ[A064831(n)]*A000204(n+1)` -/
def P7707428624386363901.Spec : Prop :=
  ∀ n, P7707428624386363901.a n = A372225 (n + 1)

end A372225

/-! ## A372225.P9832339615898621376

`Δ[A027941(n)]*A212804(n+3)`
-/

namespace A372225.P9832339615898621376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027941 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A212804 (n + 3)

end

end A372225.P9832339615898621376

namespace A372225

/-- `Δ[A027941(n)]*A212804(n+3)` -/
def P9832339615898621376.Spec : Prop :=
  ∀ n, P9832339615898621376.a n = A372225 (n + 1)

end A372225

/-! ## A372225.P9217163156084416187

`record[A079977(n)*A324969(n+1)]`
-/

namespace A372225.P9217163156084416187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079977 n * A324969 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A372225.P9217163156084416187

namespace A372225

/-- `record[A079977(n)*A324969(n+1)]` -/
def P9217163156084416187.Spec : Prop :=
  ∀ n, P9217163156084416187.a n = A372225 (n + 1)

end A372225

/-! ## A372225.P14310858455345929520

`A000032(n+1)*A001654(n+1)`
-/

namespace A372225.P14310858455345929520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 1) * A001654 (n + 1)

end

end A372225.P14310858455345929520

namespace A372225

/-- `A000032(n+1)*A001654(n+1)` -/
def P14310858455345929520.Spec : Prop :=
  ∀ n, P14310858455345929520.a n = A372225 (n + 1)

end A372225

/-! ## A372225.P2050886921798758729

`A000204(n+1)*A001654(n+1)`
-/

namespace A372225.P2050886921798758729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000204 (n + 1) * A001654 (n + 1)

end

end A372225.P2050886921798758729

namespace A372225

/-- `A000204(n+1)*A001654(n+1)` -/
def P2050886921798758729.Spec : Prop :=
  ∀ n, P2050886921798758729.a n = A372225 (n + 1)

end A372225

/-! ## A372225.P3276143806727286518

`A000045(n+2)*A001906(n+1)`
-/

namespace A372225.P3276143806727286518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 2) * A001906 (n + 1)

end

end A372225.P3276143806727286518

namespace A372225

/-- `A000045(n+2)*A001906(n+1)` -/
def P3276143806727286518.Spec : Prop :=
  ∀ n, P3276143806727286518.a n = A372225 (n + 1)

end A372225

/-! ## A372225.P14006902924756028080

`A000045(n+2)*A088305(n+1)`
-/

namespace A372225.P14006902924756028080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 2) * A088305 (n + 1)

end

end A372225.P14006902924756028080

namespace A372225

/-- `A000045(n+2)*A088305(n+1)` -/
def P14006902924756028080.Spec : Prop :=
  ∀ n, P14006902924756028080.a n = A372225 (n + 1)

end A372225

/-! ## A372225.P2730070887915688314

`A000045(n+1)*A128534(n+2)`
-/

namespace A372225.P2730070887915688314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) * A128534 (n + 2)

end

end A372225.P2730070887915688314

namespace A372225

/-- `A000045(n+1)*A128534(n+2)` -/
def P2730070887915688314.Spec : Prop :=
  ∀ n, P2730070887915688314.a n = A372225 (n + 1)

end A372225

/-! ## A372225.P6403570870155287255

`A000032(n+1)*A070550(2*n)`
-/

namespace A372225.P6403570870155287255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 1) * A070550 (2 * n)

end

end A372225.P6403570870155287255

namespace A372225

/-- `A000032(n+1)*A070550(2*n)` -/
def P6403570870155287255.Spec : Prop :=
  ∀ n, P6403570870155287255.a n = A372225 (n + 1)

end A372225

/-! ## A372225.P15675713533206059728

`A001654(n+1)*A090244(2*n)`
-/

namespace A372225.P15675713533206059728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001654 (n + 1) * A090244 (2 * n)

end

end A372225.P15675713533206059728

namespace A372225

/-- `A001654(n+1)*A090244(2*n)` -/
def P15675713533206059728.Spec : Prop :=
  ∀ n, P15675713533206059728.a n = A372225 (n + 1)

end A372225

/-! ## A372225.P16623913693541933403

`A000045(n+2)*A052952(2*n)`
-/

namespace A372225.P16623913693541933403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 2) * A052952 (2 * n)

end

end A372225.P16623913693541933403

namespace A372225

/-- `A000045(n+2)*A052952(2*n)` -/
def P16623913693541933403.Spec : Prop :=
  ∀ n, P16623913693541933403.a n = A372225 (n + 1)

end A372225

/-! ## A372225.P15716333833173598416

`A000045(n+2)*A109794(2*n)`
-/

namespace A372225.P15716333833173598416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 2) * A109794 (2 * n)

end

end A372225.P15716333833173598416

namespace A372225

/-- `A000045(n+2)*A109794(2*n)` -/
def P15716333833173598416.Spec : Prop :=
  ∀ n, P15716333833173598416.a n = A372225 (n + 1)

end A372225

/-!
# A372226: a(n) = Sum_{k=1..n} sigma_2( n/gcd(k,n) ).

The programs for A372226, the canonical program `A372226.P2782764991468170775` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372226 has offset 1).

The definition of A372226 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, A001157((n+1)/gcd(#+1, n+1))]` (program `A372226.P2782764991468170775`, by `A372226.P2782764991468170775.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A372226.P1089137715194633145

`∑{d}[n+1, A000010(#)*A001157(#)]`
-/

namespace A372226.P1089137715194633145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A001157 d

end

end A372226.P1089137715194633145

namespace A372226

/-- `∑{d}[n+1, A000010(#)*A001157(#)]` -/
def P1089137715194633145.Spec : Prop :=
  ∀ n, P1089137715194633145.a n = A372226 (n + 1)

end A372226

/-! ## A372226.P2782764991468170775

`∑{#}[n, A001157((n+1)/gcd(#+1, n+1))]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A372226

/-- `∑{#}[n, A001157((n+1)/gcd(#+1, n+1))]` -/
def P2782764991468170775.Spec : Prop :=
  ∀ n, P2782764991468170775.a n = A372226 (n + 1)

theorem P2782764991468170775.correct : P2782764991468170775.Spec := by
  intro n
  simp only [A372226, Nat.add_sub_cancel]

end A372226

/-!
# A372227: a(n) = Sum_{k=1..n} sigma( (n/gcd(k,n))^2 ).

The programs for A372227, the canonical program `A372227.P1722358545128692507` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372227 has offset 1).

The definition of A372227 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, A000203(((n+1)/gcd(#+1, n+1))²)]` (program `A372227.P1722358545128692507`, by `A372227.P1722358545128692507.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A372227.P1722358545128692507

`∑{#}[n, A000203(((n+1)/gcd(#+1, n+1))²)]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A372227

/-- `∑{#}[n, A000203(((n+1)/gcd(#+1, n+1))²)]` -/
def P1722358545128692507.Spec : Prop :=
  ∀ n, P1722358545128692507.a n = A372227 (n + 1)

theorem P1722358545128692507.correct : P1722358545128692507.Spec := by
  intro n
  simp only [A372227, Nat.add_sub_cancel]

end A372227

/-! ## A372227.P16969801890137033219

`∑{d}[n+1, A000010(#)*A000203(#²)]`
-/

namespace A372227.P16969801890137033219
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A000203 (d ^ 2)

end

end A372227.P16969801890137033219

namespace A372227

/-- `∑{d}[n+1, A000010(#)*A000203(#²)]` -/
def P16969801890137033219.Spec : Prop :=
  ∀ n, P16969801890137033219.a n = A372227 (n + 1)

end A372227

/-! ## A372227.P8732910736177059502

`A125061(A002997(n+1)-2)+(n+1)^3`
-/

namespace A372227.P8732910736177059502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125061 (A002997 (n + 1) - 2).toNat + ((n + 1) ^ 3 : ℤ)

end

end A372227.P8732910736177059502

namespace A372227

/-- `A125061(A002997(n+1)-2)+(n+1)^3` -/
def P8732910736177059502.Spec : Prop :=
  ∀ n, P8732910736177059502.a n = A372227 (n + 1)

end A372227

/-!
# A372228: a(n) is the largest prime factor of n^n + n.

The programs for A372228, the canonical program `A372228.P5998843933586257429` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372228 has offset 1).

The definition of A372228 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372228.P5998843933586257429

`A006530(A066068(n+1))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A372228

/-- `A006530(A066068(n+1))` -/
def P5998843933586257429.Spec : Prop :=
  ∀ n, P5998843933586257429.a n = A372228 (n + 1)

theorem P5998843933586257429.correct : P5998843933586257429.Spec := by
  intro n
  simp only [A372228, Nat.add_sub_cancel]

end A372228

/-! ## A372228.P8758666784782889669

`A240554(A028310(2*(n+1))*A028310(n))`
-/

namespace A372228.P8758666784782889669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240554 (A028310 (2 * (n + 1)) * A028310 n).toNat

end

end A372228.P8758666784782889669

namespace A372228

/-- `A240554(A028310(2*(n+1))*A028310(n))` -/
def P8758666784782889669.Spec : Prop :=
  ∀ n, P8758666784782889669.a n = A372228 (n + 1)

end A372228

/-! ## A372228.P13916534451422882577

`A006530(∏{p}[(n+1)^n+1, #])`
-/

namespace A372228.P13916534451422882577
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A372228.P13916534451422882577

namespace A372228

/-- `A006530(∏{p}[(n+1)^n+1, #])` -/
def P13916534451422882577.Spec : Prop :=
  ∀ n, P13916534451422882577.a n = A372228 (n + 1)

end A372228

/-!
# A372229: a(n) is the largest prime factor of n^n - n.

The programs for A372229, the canonical program `A372229.P6682383042965722877` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372229 has offset 2).

The definition of A372229 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372229.P6682383042965722877

`A006530(A061190(n+2))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A372229

/-- `A006530(A061190(n+2))` -/
def P6682383042965722877.Spec : Prop :=
  ∀ n, P6682383042965722877.a n = A372229 (n + 2)

theorem P6682383042965722877.correct : P6682383042965722877.Spec := by
  intro n
  simp only [A372229, Nat.add_sub_cancel]

end A372229

/-!
# A372230: Triangular array read by rows. T(n,k) is the number of size k circuits in the linear matroid M[A] where A is the n X 2^n-1 matrix whose columns are the nonzero vectors in GF(2)^n, n>=2, 3<=k<=n+1.

The programs for A372230, there is no canonical definition to state claims against.
-/

/-! ## A372230.P6116498564269866283

`A214467(A280451(n)*A303800(n+1))`
-/

namespace A372230.P6116498564269866283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214467 (A280451 n * A303800 (n + 1)).toNat

end

end A372230.P6116498564269866283

/-!
# A372231: Fixed points of A372341.

The programs for A372231, the canonical program `A372231.P16292004406067968796` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372231 has offset 1).

The definition of A372231 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372231.P16292004406067968796

`A000217(n+1)-A005206(n)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A372231

/-- `A000217(n+1)-A005206(n)` -/
def P16292004406067968796.Spec : Prop :=
  ∀ n, P16292004406067968796.a n = A372231 (n + 1)

theorem P16292004406067968796.correct : P16292004406067968796.Spec := by
  intro n
  simp only [A372231, Nat.add_sub_cancel]

end A372231

/-! ## A372231.P6793812321435434655

`ceil(∑[2-ϕ+n])`
-/

namespace A372231.P6793812321435434655
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 - Real.goldenRatio + (n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A372231.P6793812321435434655

namespace A372231

/-- `ceil(∑[2-ϕ+n])` -/
def P6793812321435434655.Spec : Prop :=
  ∀ n, P6793812321435434655.a n = A372231 (n + 1)

end A372231

/-! ## A372231.P10463438021332846590

`∑[n+2-Δ[floor(ϕ*n)]!]`
-/

namespace A372231.P10463438021332846590
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - (Nat.factorial (f2 (n + 1) - f2 n).toNat : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372231.P10463438021332846590

namespace A372231

/-- `∑[n+2-Δ[floor(ϕ*n)]!]` -/
def P10463438021332846590.Spec : Prop :=
  ∀ n, P10463438021332846590.a n = A372231 (n + 1)

end A372231

/-! ## A372231.P4623202386572033696

`∑[and(9, Δ[floor(ϕ*n)]²)+n]`
-/

namespace A372231.P4623202386572033696
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 9 ((f2 (n + 1) - f2 n) ^ 2) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372231.P4623202386572033696

namespace A372231

/-- `∑[and(9, Δ[floor(ϕ*n)]²)+n]` -/
def P4623202386572033696.Spec : Prop :=
  ∀ n, P4623202386572033696.a n = A372231 (n + 1)

end A372231

/-! ## A372231.P14650604496442402479

`∑[n+1-col(Δ[floor(ϕ*n)])]`
-/

namespace A372231.P14650604496442402479
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (SequenceMachineLib.triCol (f2 (n + 1) - f2 n).toNat : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372231.P14650604496442402479

namespace A372231

/-- `∑[n+1-col(Δ[floor(ϕ*n)])]` -/
def P14650604496442402479.Spec : Prop :=
  ∀ n, P14650604496442402479.a n = A372231 (n + 1)

end A372231

/-! ## A372231.P14883678385392823260

`C(n+2, 2)-floor((n+1)/ϕ)`
-/

namespace A372231.P14883678385392823260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 2) 2 : ℤ) - ⌊(n + 1 : ℝ) / Real.goldenRatio⌋

end

end A372231.P14883678385392823260

namespace A372231

/-- `C(n+2, 2)-floor((n+1)/ϕ)` -/
def P14883678385392823260.Spec : Prop :=
  ∀ n, P14883678385392823260.a n = A372231 (n + 1)

end A372231

/-! ## A372231.P17125429644941860210

`floor(C(n+3, 2)-ϕ*(n+1))`
-/

namespace A372231.P17125429644941860210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose (n + 3) 2 : ℝ) - Real.goldenRatio * (n + 1 : ℝ)⌋

end

end A372231.P17125429644941860210

namespace A372231

/-- `floor(C(n+3, 2)-ϕ*(n+1))` -/
def P17125429644941860210.Spec : Prop :=
  ∀ n, P17125429644941860210.a n = A372231 (n + 1)

end A372231

/-! ## A372231.P11087569884254724444

`∑[n+1-val(Δ[floor(ϕ*n)], 2)]`
-/

namespace A372231.P11087569884254724444
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (SequenceMachineLib.valuation (f2 (n + 1) - f2 n).toNat 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372231.P11087569884254724444

namespace A372231

/-- `∑[n+1-val(Δ[floor(ϕ*n)], 2)]` -/
def P11087569884254724444.Spec : Prop :=
  ∀ n, P11087569884254724444.a n = A372231 (n + 1)

end A372231

/-! ## A372231.P564521304945916038

`floor(∑[C(n+2, n+1)-ϕ])+1`
-/

namespace A372231.P564521304945916038
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 2) (n + 1) : ℝ) - Real.goldenRatio

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋ + 1

end

end A372231.P564521304945916038

namespace A372231

/-- `floor(∑[C(n+2, n+1)-ϕ])+1` -/
def P564521304945916038.Spec : Prop :=
  ∀ n, P564521304945916038.a n = A372231 (n + 1)

end A372231

/-! ## A372231.P13027874956980565928

`and(1, 2*n)-floor(∑[ϕ-(n+2)])`
-/

namespace A372231.P13027874956980565928
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.goldenRatio - (n + 2 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.land 1 (2 * n) : ℤ) - ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A372231.P13027874956980565928

namespace A372231

/-- `and(1, 2*n)-floor(∑[ϕ-(n+2)])` -/
def P13027874956980565928.Spec : Prop :=
  ∀ n, P13027874956980565928.a n = A372231 (n + 1)

end A372231

/-! ## A372231.P10750330859264916401

`floor(∑[n+2-ϕ]+gcd(n, n+1))`
-/

namespace A372231.P10750330859264916401
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℝ) - Real.goldenRatio

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j + (Nat.gcd n (n + 1) : ℝ)⌋

end

end A372231.P10750330859264916401

namespace A372231

/-- `floor(∑[n+2-ϕ]+gcd(n, n+1))` -/
def P10750330859264916401.Spec : Prop :=
  ∀ n, P10750330859264916401.a n = A372231 (n + 1)

end A372231

/-! ## A372231.P4012203443741333029

`lcm(n+1, n+2)-floor(∑[n+ϕ])`
-/

namespace A372231.P4012203443741333029
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) + Real.goldenRatio

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (n + 1) (n + 2) : ℤ) - ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A372231.P4012203443741333029

namespace A372231

/-- `lcm(n+1, n+2)-floor(∑[n+ϕ])` -/
def P4012203443741333029.Spec : Prop :=
  ∀ n, P4012203443741333029.a n = A372231 (n + 1)

end A372231

/-! ## A372231.P17378448464905865327

`∑[n+1]-A005206(n)`
-/

namespace A372231.P17378448464905865327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A005206 n

end

end A372231.P17378448464905865327

namespace A372231

/-- `∑[n+1]-A005206(n)` -/
def P17378448464905865327.Spec : Prop :=
  ∀ n, P17378448464905865327.a n = A372231 (n + 1)

end A372231

/-! ## A372231.P1875389018972931847

`∑[n+1-A096270(n)]`
-/

namespace A372231.P1875389018972931847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A096270 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372231.P1875389018972931847

namespace A372231

/-- `∑[n+1-A096270(n)]` -/
def P1875389018972931847.Spec : Prop :=
  ∀ n, P1875389018972931847.a n = A372231 (n + 1)

end A372231

/-! ## A372231.P8788131774519123075

`∑[n+1]-A060143(n+1)`
-/

namespace A372231.P8788131774519123075
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A060143 (n + 1)

end

end A372231.P8788131774519123075

namespace A372231

/-- `∑[n+1]-A060143(n+1)` -/
def P8788131774519123075.Spec : Prop :=
  ∀ n, P8788131774519123075.a n = A372231 (n + 1)

end A372231

/-! ## A372231.P8066310418404943780

`∑[A005206(A004956(n))]+1`
-/

namespace A372231.P8066310418404943780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005206 (A004956 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A372231.P8066310418404943780

namespace A372231

/-- `∑[A005206(A004956(n))]+1` -/
def P8066310418404943780.Spec : Prop :=
  ∀ n, P8066310418404943780.a n = A372231 (n + 1)

end A372231

/-! ## A372231.P6930123998558611319

`A249115(n+1)+A161680(n)`
-/

namespace A372231.P6930123998558611319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249115 (n + 1) + A161680 n

end

end A372231.P6930123998558611319

namespace A372231

/-- `A249115(n+1)+A161680(n)` -/
def P6930123998558611319.Spec : Prop :=
  ∀ n, P6930123998558611319.a n = A372231 (n + 1)

end A372231

/-! ## A372231.P18038861820774373507

`A055999(n)-A057843(n+1)`
-/

namespace A372231.P18038861820774373507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055999 n - A057843 (n + 1)

end

end A372231.P18038861820774373507

namespace A372231

/-- `A055999(n)-A057843(n+1)` -/
def P18038861820774373507.Spec : Prop :=
  ∀ n, P18038861820774373507.a n = A372231 (n + 1)

end A372231

/-! ## A372231.P10084728901269019329

`A283733(n)-A183136(n+1)`
-/

namespace A372231.P10084728901269019329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283733 n - A183136 (n + 1)

end

end A372231.P10084728901269019329

namespace A372231

/-- `A283733(n)-A183136(n+1)` -/
def P10084728901269019329.Spec : Prop :=
  ∀ n, P10084728901269019329.a n = A372231 (n + 1)

end A372231

/-! ## A372231.P2122440491646002972

`A000124(n)+n-A005206(n)`
-/

namespace A372231.P2122440491646002972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n + ((n : ℤ) - A005206 n)

end

end A372231.P2122440491646002972

namespace A372231

/-- `A000124(n)+n-A005206(n)` -/
def P2122440491646002972.Spec : Prop :=
  ∀ n, P2122440491646002972.a n = A372231 (n + 1)

end A372231

/-!
# A372232: E.g.f. A(x) satisfies A(x) = exp( 2 * x * A(x)^(1/2) * (1 + A(x)^(1/2)) ).

The programs for A372232, there is no canonical definition to state claims against.
-/

/-! ## A372232.P18063304236997190144

`2^n*A372177(n)`
-/

namespace A372232.P18063304236997190144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A372177 n

end

end A372232.P18063304236997190144

/-! ## A372232.P16971507742172963935

`A372177(n)*A375125(A000079(n))`
-/

namespace A372232.P16971507742172963935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372177 n * A375125 (A000079 n).toNat

end

end A372232.P16971507742172963935

/-!
# A372233: Coefficient of x^n in the expansion of 1 / ( (1-x) * (1-x-x^2) )^n.

The programs for A372233, there is no canonical definition to state claims against.
-/

/-! ## A372233.P12743179752639847475

`A014085(A385605(n))-1`
-/

namespace A372233.P12743179752639847475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014085 (A385605 n).toNat - 1

end

end A372233.P12743179752639847475

/-!
# A372234: E.g.f. A(x) satisfies A(x) = exp( 2 * x * (1 + x^2 * A(x)^(1/2)) ).

The programs for A372234, the canonical program `A372234.P14605328453717059590` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372234 has offset 0).

The definition of A372234 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372234.P14605328453717059590

`2*n!*∑{#}[floor(n/3), (#+2)^(n-2*#-1)/(#!*(n-3*#)!)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372234

/-- `2*n!*∑{#}[floor(n/3), (#+2)^(n-2*#-1)/(#!*(n-3*#)!)]` -/
def P14605328453717059590.Spec : Prop :=
  ∀ n, P14605328453717059590.a n = (A372234 n : ℚ)

end A372234

/-! ## A372234.P8582686999885634330

`A029923(A074021(n+1))+1`
-/

namespace A372234.P8582686999885634330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029923 (A074021 (n + 1)).toNat + 1

end

end A372234.P8582686999885634330

namespace A372234

/-- `A029923(A074021(n+1))+1` -/
def P8582686999885634330.Spec : Prop :=
  ∀ n, P8582686999885634330.a n = A372234 n

end A372234

/-!
# A372235: E.g.f. A(x) satisfies A(x) = exp( x * (1 + A(x)^(3/2)) ).

The programs for A372235, there is no canonical definition to state claims against.
-/

/-! ## A372235.P10994828951072653663

`A218306(n)/ceil(2^(n-1))`
-/

namespace A372235.P10994828951072653663
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A218306 n : ℚ) / (⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ : ℚ)

end

end A372235.P10994828951072653663

/-! ## A372235.P9615269619903891032

`A007889(n)*A218306(n)/A201595(n)`
-/

namespace A372235.P9615269619903891032
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007889 n * A218306 n : ℚ) / (A201595 n : ℚ)

end

end A372235.P9615269619903891032

/-!
# A372236: E.g.f. A(x) satisfies A(x) = exp( x * (1 + A(x)^(1/2)) ).

The programs for A372236, there is no canonical definition to state claims against.
-/

/-! ## A372236.P16989187448123728368

`A218300(n)/A011782(n)`
-/

namespace A372236.P16989187448123728368
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A218300 n : ℚ) / (A011782 n : ℚ)

end

end A372236.P16989187448123728368

/-! ## A372236.P4661559122768374345

`A218300(n)/A131577(A028310(n))`
-/

namespace A372236.P4661559122768374345
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A218300 n : ℚ) / (A131577 (A028310 n).toNat : ℚ)

end

end A372236.P4661559122768374345

/-! ## A372236.P4509476419920211673

`A218300(n)/A165241(A000217(n))`
-/

namespace A372236.P4509476419920211673
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A218300 n : ℚ) / (A165241 (A000217 n).toNat : ℚ)

end

end A372236.P4509476419920211673

/-! ## A372236.P7665481656996077952

`A218300(n)/A000010(A000079(n))`
-/

namespace A372236.P7665481656996077952
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A218300 n : ℚ) / (A000010 (A000079 n).toNat : ℚ)

end

end A372236.P7665481656996077952

/-! ## A372236.P5275566287209332493

`A218300(n)/A004526(A000051(n))`
-/

namespace A372236.P5275566287209332493
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A218300 n : ℚ) / (A004526 (A000051 n).toNat : ℚ)

end

end A372236.P5275566287209332493

/-!
# A372237: a(0) = 4; to obtain a(k), write out the base-(2^k) expansion of a(k-1), bump to base 2^(k+1), then subtract 1.

The programs for A372237, there is no canonical definition to state claims against.
-/

/-! ## A372237.P1864897844092990057

`A038699(A343177(2*n+1))-A132263(n+1)`
-/

namespace A372237.P1864897844092990057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038699 (A343177 (2 * n + 1)).toNat - A132263 (n + 1)

end

end A372237.P1864897844092990057

/-!
# A372239: Expansion of (1 + 2*x) / ((1 - 2*x)*sqrt(1 - 4*x)).

The programs for A372239, the canonical program `A372239.P17364523708032955431` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372239 has offset 0).

The definition of A372239 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A028283, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A372239.P17364523708032955431

`2*a(n-1)+A028283(n)` with `a(0)=1`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A372239

/-- `2*a(n-1)+A028283(n)` -/
def P17364523708032955431.Spec : Prop :=
  ∀ n, P17364523708032955431.a n = A372239 n

theorem P17364523708032955431.correct : P17364523708032955431.Spec := by
  intro n
  simp only [A372239]

end A372239

/-! ## A372239.P2697612616076782911

`2*A188622(n)-A126966(n)`
-/

namespace A372239.P2697612616076782911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A188622 n - A126966 n

end

end A372239.P2697612616076782911

namespace A372239

/-- `2*A188622(n)-A126966(n)` -/
def P2697612616076782911.Spec : Prop :=
  ∀ n, P2697612616076782911.a n = A372239 n

end A372239

/-! ## A372239.P4156264192753773991

`5*A000984(n)-4*A029759(n)`
-/

namespace A372239.P4156264192753773991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A000984 n - 4 * A029759 n

end

end A372239.P4156264192753773991

namespace A372239

/-- `5*A000984(n)-4*A029759(n)` -/
def P4156264192753773991.Spec : Prop :=
  ∀ n, P4156264192753773991.a n = A372239 n

end A372239

/-! ## A372239.P13070776821518125688

`2*a(n-1)+2*C(2*n-2, n-1)*(3*n-1)/n` with `a(0)=1`
-/

namespace A372239.P13070776821518125688
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + ((2 * Nat.choose ((2 * n : ℤ) - 2).toNat ((n : ℤ) - 1).toNat : ℤ) * ((3 * n : ℤ) - 1) : ℚ) / (n : ℚ)

end

end A372239.P13070776821518125688

namespace A372239

/-- `2*a(n-1)+2*C(2*n-2, n-1)*(3*n-1)/n` -/
def P13070776821518125688.Spec : Prop :=
  ∀ n, P13070776821518125688.a n = (A372239 n : ℚ)

end A372239

/-! ## A372239.P16613839956107528005

`C(2*n, n)+4*∑{#}[n-1, 2^(n-#-1)*C(2*#, #)]`
-/

namespace A372239.P16613839956107528005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n) n : ℚ) + 4 * (∑ k ∈ Finset.range (f1 n + 1).toNat, (2 : ℚ) ^ ((n : ℤ) - (k : ℤ) - 1 : ℤ) * (Nat.choose (2 * k) k : ℚ))

end

end A372239.P16613839956107528005

namespace A372239

/-- `C(2*n, n)+4*∑{#}[n-1, 2^(n-#-1)*C(2*#, #)]` -/
def P16613839956107528005.Spec : Prop :=
  ∀ n, P16613839956107528005.a n = (A372239 n : ℚ)

end A372239

/-! ## A372239.P6952871666820587646

`2*A082590(n)-A000984(n)`
-/

namespace A372239.P6952871666820587646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A082590 n - A000984 n

end

end A372239.P6952871666820587646

namespace A372239

/-- `2*A082590(n)-A000984(n)` -/
def P6952871666820587646.Spec : Prop :=
  ∀ n, P6952871666820587646.a n = A372239 n

end A372239

/-! ## A372239.P2879116357518441004

`2*A372420(n)-A082590(n)`
-/

namespace A372239.P2879116357518441004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A372420 n - A082590 n

end

end A372239.P2879116357518441004

namespace A372239

/-- `2*A372420(n)-A082590(n)` -/
def P2879116357518441004.Spec : Prop :=
  ∀ n, P2879116357518441004.a n = A372239 n

end A372239

/-! ## A372239.P17736697592749513265

`(A372611(n)+A372420(n))/2`
-/

namespace A372239.P17736697592749513265
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A372611 n + A372420 n : ℚ) / 2

end

end A372239.P17736697592749513265

namespace A372239

/-- `(A372611(n)+A372420(n))/2` -/
def P17736697592749513265.Spec : Prop :=
  ∀ n, P17736697592749513265.a n = (A372239 n : ℚ)

end A372239

/-! ## A372239.P4263299905210350155

`A000984(n)+A082590(n)-A126966(n)`
-/

namespace A372239.P4263299905210350155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n + (A082590 n - A126966 n)

end

end A372239.P4263299905210350155

namespace A372239

/-- `A000984(n)+A082590(n)-A126966(n)` -/
def P4263299905210350155.Spec : Prop :=
  ∀ n, P4263299905210350155.a n = A372239 n

end A372239

/-! ## A372239.P12426780357272379048

`A000984(n)+A372420(n)-A029759(n)`
-/

namespace A372239.P12426780357272379048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n + (A372420 n - A029759 n)

end

end A372239.P12426780357272379048

namespace A372239

/-- `A000984(n)+A372420(n)-A029759(n)` -/
def P12426780357272379048.Spec : Prop :=
  ∀ n, P12426780357272379048.a n = A372239 n

end A372239

/-! ## A372239.P7889625014477524515

`A029759(n)+A372611(n)-A000984(n)`
-/

namespace A372239.P7889625014477524515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029759 n + (A372611 n - A000984 n)

end

end A372239.P7889625014477524515

namespace A372239

/-- `A029759(n)+A372611(n)-A000984(n)` -/
def P7889625014477524515.Spec : Prop :=
  ∀ n, P7889625014477524515.a n = A372239 n

end A372239

/-! ## A372239.P8707153498199910233

`A029759(n)+A372420(n)-A126966(n)`
-/

namespace A372239.P8707153498199910233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029759 n + (A372420 n - A126966 n)

end

end A372239.P8707153498199910233

namespace A372239

/-- `A029759(n)+A372420(n)-A126966(n)` -/
def P8707153498199910233.Spec : Prop :=
  ∀ n, P8707153498199910233.a n = A372239 n

end A372239

/-! ## A372239.P16033475275898014998

`A126966(n)+A372611(n)-A029759(n)`
-/

namespace A372239.P16033475275898014998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126966 n + (A372611 n - A029759 n)

end

end A372239.P16033475275898014998

namespace A372239

/-- `A126966(n)+A372611(n)-A029759(n)` -/
def P16033475275898014998.Spec : Prop :=
  ∀ n, P16033475275898014998.a n = A372239 n

end A372239

/-! ## A372239.P9104649732588907174

`A000984(n)+A372611(n)-A188622(n)`
-/

namespace A372239.P9104649732588907174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n + (A372611 n - A188622 n)

end

end A372239.P9104649732588907174

namespace A372239

/-- `A000984(n)+A372611(n)-A188622(n)` -/
def P9104649732588907174.Spec : Prop :=
  ∀ n, P9104649732588907174.a n = A372239 n

end A372239

/-! ## A372239.P2278914320856999293

`A188622(n)+A372611(n)-A082590(n)`
-/

namespace A372239.P2278914320856999293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188622 n + (A372611 n - A082590 n)

end

end A372239.P2278914320856999293

namespace A372239

/-- `A188622(n)+A372611(n)-A082590(n)` -/
def P2278914320856999293.Spec : Prop :=
  ∀ n, P2278914320856999293.a n = A372239 n

end A372239

/-! ## A372239.P4003833727692605174

`A372611(n)+A082590(n)-A372420(n)`
-/

namespace A372239.P4003833727692605174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372611 n + A082590 n - A372420 n

end

end A372239.P4003833727692605174

namespace A372239

/-- `A372611(n)+A082590(n)-A372420(n)` -/
def P4003833727692605174.Spec : Prop :=
  ∀ n, P4003833727692605174.a n = A372239 n

end A372239

/-! ## A372239.P381915212168034061

`A000984(n+1)-(A126966(n+1)+A000984(n))`
-/

namespace A372239.P381915212168034061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 (n + 1) - (A126966 (n + 1) + A000984 n)

end

end A372239.P381915212168034061

namespace A372239

/-- `A000984(n+1)-(A126966(n+1)+A000984(n))` -/
def P381915212168034061.Spec : Prop :=
  ∀ n, P381915212168034061.a n = A372239 n

end A372239

/-! ## A372239.P9751317274728726469

`A082590(n+1)-A028270(n+1)`
-/

namespace A372239.P9751317274728726469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082590 (n + 1) - A028270 (n + 1)

end

end A372239.P9751317274728726469

namespace A372239

/-- `A082590(n+1)-A028270(n+1)` -/
def P9751317274728726469.Spec : Prop :=
  ∀ n, P9751317274728726469.a n = A372239 n

end A372239

/-! ## A372239.P17420185045083053168

`A082590(n+1)-(A000984(n+1)+A000984(n))`
-/

namespace A372239.P17420185045083053168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082590 (n + 1) - (A000984 (n + 1) + A000984 n)

end

end A372239.P17420185045083053168

namespace A372239

/-- `A082590(n+1)-(A000984(n+1)+A000984(n))` -/
def P17420185045083053168.Spec : Prop :=
  ∀ n, P17420185045083053168.a n = A372239 n

end A372239

/-! ## A372239.P14804269198837016636

`A372611(n+1)-(A372420(n+1)+A000984(n))`
-/

namespace A372239.P14804269198837016636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372611 (n + 1) - (A372420 (n + 1) + A000984 n)

end

end A372239.P14804269198837016636

namespace A372239

/-- `A372611(n+1)-(A372420(n+1)+A000984(n))` -/
def P14804269198837016636.Spec : Prop :=
  ∀ n, P14804269198837016636.a n = A372239 n

end A372239

/-!
# A372240: a(n) = Product_{j=1..n} j^(floor(sqrt(j))).

The programs for A372240, there is no canonical definition to state claims against.
-/

/-! ## A372240.P17588824734941924598

`∏[n^floor(sqrt(n))]`
-/

namespace A372240.P17588824734941924598
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ Nat.sqrt n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A372240.P17588824734941924598

/-! ## A372240.P5007849544725908673

`n^floor(sqrt(n))*a(n-1)` with `a(0)=1`
-/

namespace A372240.P5007849544725908673
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  n ^ Nat.sqrt n * a (n - 1)

end

end A372240.P5007849544725908673

/-! ## A372240.P3536336405149963077

`a(n-1)*A117926(n)` with `a(0)=1`
-/

namespace A372240.P3536336405149963077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A117926 n

end

end A372240.P3536336405149963077

/-! ## A372240.P14188731749882634660

`floor(n^A000196(n)*a(n-1))` with `a(0)=1`
-/

namespace A372240.P14188731749882634660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(n : ℚ) ^ (A000196 n : ℤ) * (a (n - 1) : ℚ)⌋

end

end A372240.P14188731749882634660

/-!
# A372241: a(n) = Product_{j=1..n} j^(ceiling(sqrt(j))).

The programs for A372241, there is no canonical definition to state claims against.
-/

/-! ## A372241.P14629889761068580130

`∏[n^ceil(sqrt(n))]`
-/

namespace A372241.P14629889761068580130
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) ^ (⌈Real.sqrt (n : ℝ)⌉ : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A372241.P14629889761068580130

/-! ## A372241.P15263353809725568608

`n^ceil(sqrt(n))*a(n-1)` with `a(0)=1`
-/

namespace A372241.P15263353809725568608
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℚ) ^ (⌈Real.sqrt (n : ℝ)⌉ : ℤ) * a (n - 1)

end

end A372241.P15263353809725568608

/-!
# A372242: a(n) = 10*Fibonacci(n) + (-1)^n.

The programs for A372242, the canonical program `A372242.P8379858384881024964` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372242 has offset 0).

The definition of A372242 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10*A000045(n)+(-1)^n` (program `A372242.P8379858384881024964`, by `A372242.P8379858384881024964.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A372242.P437692201073212381

`ogf((1+9x+9x^2)/(1-2x^2-x^3))`
-/

namespace A372242.P437692201073212381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 9, 9] [1, 0, -2, -1] n

end

end A372242.P437692201073212381

namespace A372242

/-- `ogf((1+9x+9x^2)/(1-2x^2-x^3))` -/
def P437692201073212381.Spec : Prop :=
  ∀ n, P437692201073212381.a n = A372242 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P437692201073212381.correct : P437692201073212381.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A372242] [A372242.P437692201073212381.a, A372242.P8379858384881024964.a] [A000045, A000045.P11838749114346432762.a]

end A372242

/-! ## A372242.P5502421371705567030

`1+A153382(n)`
-/

namespace A372242.P5502421371705567030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A153382 n

end

end A372242.P5502421371705567030

namespace A372242

/-- `1+A153382(n)` -/
def P5502421371705567030.Spec : Prop :=
  ∀ n, P5502421371705567030.a n = A372242 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5502421371705567030.correct : P5502421371705567030.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A372242] [A372242.P5502421371705567030.a, A372242.P8379858384881024964.a] [A000045, A000045.P11838749114346432762.a, A153382, A153382.P11114607905525718614.a]

end A372242

/-! ## A372242.P15442766663085666838

`A022093(n)+(-1)^n`
-/

namespace A372242.P15442766663085666838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022093 n + (-1) ^ n

end

end A372242.P15442766663085666838

namespace A372242

/-- `A022093(n)+(-1)^n` -/
def P15442766663085666838.Spec : Prop :=
  ∀ n, P15442766663085666838.a n = A372242 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P15442766663085666838.correct : P15442766663085666838.Spec := by
  sequence_tactic Tactics.offset_window_closers [A372242] [A372242.P15442766663085666838.a, A372242.P8379858384881024964.a] []

end A372242

/-! ## A372242.P6721623281738083776

`2*A371843(n)-(-1)^n`
-/

namespace A372242.P6721623281738083776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A371843 n - (-1) ^ n

end

end A372242.P6721623281738083776

namespace A372242

/-- `2*A371843(n)-(-1)^n` -/
def P6721623281738083776.Spec : Prop :=
  ∀ n, P6721623281738083776.a n = A372242 n

/-- Found by the tactic `unfold_references`. -/
theorem P6721623281738083776.correct : P6721623281738083776.Spec := by
  intro n
  simp only [A372242, Nat.add_sub_cancel, A372242.P6721623281738083776.a, A372242.P8379858384881024964.a, A000045, A000045.P11838749114346432762.a, A371843, A371843.P2262643794716352472.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A372242

/-! ## A372242.P8379858384881024964

`10*A000045(n)+(-1)^n`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A372242

/-- `10*A000045(n)+(-1)^n` -/
def P8379858384881024964.Spec : Prop :=
  ∀ n, P8379858384881024964.a n = A372242 n

theorem P8379858384881024964.correct : P8379858384881024964.Spec := by
  intro n
  simp only [A372242]

end A372242

/-! ## A372242.P897443957806248753

`a(n-4)+2*A280154(n-2)` with `a(0)=1, a(1)=9, a(2)=11, a(3)=19`
-/

namespace A372242.P897443957806248753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 9, 11, 19] fun n a =>
  a (n - 4) + 2 * A280154 (n - 2)

end

end A372242.P897443957806248753

namespace A372242

/-- `a(n-4)+2*A280154(n-2)` -/
def P897443957806248753.Spec : Prop :=
  ∀ n, P897443957806248753.a n = A372242 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P897443957806248753.correct : P897443957806248753.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A372242] [A372242.P897443957806248753.a, A372242.P8379858384881024964.a] [A000045, A000045.P11838749114346432762.a, A280154, A280154.P2275525319764460113.a, A000032, A000032.P8352177345629330861.a]

end A372242

/-! ## A372242.P4725312302433487195

`A022092(n)+A008346(n)`
-/

namespace A372242.P4725312302433487195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022092 n + A008346 n

end

end A372242.P4725312302433487195

namespace A372242

/-- `A022092(n)+A008346(n)` -/
def P4725312302433487195.Spec : Prop :=
  ∀ n, P4725312302433487195.a n = A372242 n

/-- Found by the tactic `unfold_references`. -/
theorem P4725312302433487195.correct : P4725312302433487195.Spec := by
  intro n
  simp only [A372242, Nat.add_sub_cancel, A372242.P4725312302433487195.a, A372242.P8379858384881024964.a, A000045, A000045.P11838749114346432762.a, A008346, A008346.P8004040718753913505.a, A022092, A022092.P12154545116690058814.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A372242

/-! ## A372242.P5979138594061467157

`A033999(n)+A022093(n)`
-/

namespace A372242.P5979138594061467157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n + A022093 n

end

end A372242.P5979138594061467157

namespace A372242

/-- `A033999(n)+A022093(n)` -/
def P5979138594061467157.Spec : Prop :=
  ∀ n, P5979138594061467157.a n = A372242 n

/-- Found by the tactic `unfold_references`. -/
theorem P5979138594061467157.correct : P5979138594061467157.Spec := by
  intro n
  simp only [A372242, Nat.add_sub_cancel, A372242.P5979138594061467157.a, A372242.P8379858384881024964.a, A000045, A000045.P11838749114346432762.a, A022093, A022093.P316154037428549231.a, A033999, A033999.P17703899380244199787.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A372242

/-! ## A372242.P725283896596149291

`A097133(n)+A022090(n)`
-/

namespace A372242.P725283896596149291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097133 n + A022090 n

end

end A372242.P725283896596149291

namespace A372242

/-- `A097133(n)+A022090(n)` -/
def P725283896596149291.Spec : Prop :=
  ∀ n, P725283896596149291.a n = A372242 n

/-- Found by the tactic `unfold_references`. -/
theorem P725283896596149291.correct : P725283896596149291.Spec := by
  intro n
  simp only [A372242, Nat.add_sub_cancel, A372242.P725283896596149291.a, A372242.P8379858384881024964.a, A000045, A000045.P11838749114346432762.a, A022090, A022090.P11598192138682998904.a, A097133, A097133.P8765087411326853720.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A372242

/-! ## A372242.P9961113499464226242

`A181716(n)+A022098(n)`
-/

namespace A372242.P9961113499464226242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181716 n + A022098 n

end

end A372242.P9961113499464226242

namespace A372242

/-- `A181716(n)+A022098(n)` -/
def P9961113499464226242.Spec : Prop :=
  ∀ n, P9961113499464226242.a n = A372242 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9961113499464226242.correct : P9961113499464226242.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A372242] [A372242.P9961113499464226242.a, A372242.P8379858384881024964.a] [A000045, A000045.P11838749114346432762.a, A022098, A022098.P1510917254586767225.a, A181716, A181716.P17974223439602299086.a]

end A372242

/-! ## A372242.P12145575080650929351

`A371843(n)+A022088(n)`
-/

namespace A372242.P12145575080650929351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371843 n + A022088 n

end

end A372242.P12145575080650929351

namespace A372242

/-- `A371843(n)+A022088(n)` -/
def P12145575080650929351.Spec : Prop :=
  ∀ n, P12145575080650929351.a n = A372242 n

/-- Found by the tactic `unfold_references`. -/
theorem P12145575080650929351.correct : P12145575080650929351.Spec := by
  intro n
  simp only [A372242, Nat.add_sub_cancel, A372242.P12145575080650929351.a, A372242.P8379858384881024964.a, A000045, A000045.P11838749114346432762.a, A022088, A022088.P13238787405379109622.a, A371843, A371843.P2262643794716352472.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A372242

/-! ## A372242.P1636518447455542522

`A022312(n)+A181716(n)+1`
-/

namespace A372242.P1636518447455542522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022312 n + (A181716 n + 1)

end

end A372242.P1636518447455542522

namespace A372242

/-- `A022312(n)+A181716(n)+1` -/
def P1636518447455542522.Spec : Prop :=
  ∀ n, P1636518447455542522.a n = A372242 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1636518447455542522.correct : P1636518447455542522.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A372242] [A372242.P1636518447455542522.a, A372242.P8379858384881024964.a] [A000045, A000045.P11838749114346432762.a, A022312, A022312.P1500921371825493792.a, A181716, A181716.P17974223439602299086.a]

end A372242

/-! ## A372242.P6258530974008296772

`A022367(n)-A066983(n+1)`
-/

namespace A372242.P6258530974008296772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022367 n - A066983 (n + 1)

end

end A372242.P6258530974008296772

namespace A372242

/-- `A022367(n)-A066983(n+1)` -/
def P6258530974008296772.Spec : Prop :=
  ∀ n, P6258530974008296772.a n = A372242 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6258530974008296772.correct : P6258530974008296772.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A372242] [A372242.P6258530974008296772.a, A372242.P8379858384881024964.a] [A000045, A000045.P11838749114346432762.a, A022367, A022367.P15141266762109396165.a, A066983, A066983.P9158293881669286122.a, A022095, A022095.P17672997871501638119.a]

end A372242

/-! ## A372242.P8617574365969997507

`A033999(n)+2*A022088(n)`
-/

namespace A372242.P8617574365969997507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n + 2 * A022088 n

end

end A372242.P8617574365969997507

namespace A372242

/-- `A033999(n)+2*A022088(n)` -/
def P8617574365969997507.Spec : Prop :=
  ∀ n, P8617574365969997507.a n = A372242 n

/-- Found by the tactic `unfold_references`. -/
theorem P8617574365969997507.correct : P8617574365969997507.Spec := by
  intro n
  simp only [A372242, Nat.add_sub_cancel, A372242.P8617574365969997507.a, A372242.P8379858384881024964.a, A000045, A000045.P11838749114346432762.a, A022088, A022088.P13238787405379109622.a, A033999, A033999.P17703899380244199787.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A372242

/-! ## A372242.P2369031024596235937

`A022323(n)+1-A066983(n+1)`
-/

namespace A372242.P2369031024596235937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022323 n + (1 - A066983 (n + 1))

end

end A372242.P2369031024596235937

namespace A372242

/-- `A022323(n)+1-A066983(n+1)` -/
def P2369031024596235937.Spec : Prop :=
  ∀ n, P2369031024596235937.a n = A372242 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2369031024596235937.correct : P2369031024596235937.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A372242] [A372242.P2369031024596235937.a, A372242.P8379858384881024964.a] [A000045, A000045.P11838749114346432762.a, A022323, A022323.P3020774008995765008.a, A066983, A066983.P9158293881669286122.a]

end A372242

/-! ## A372242.P6666656738648247873

`A033999(n+1)+2*A371843(n)`
-/

namespace A372242.P6666656738648247873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (n + 1) + 2 * A371843 n

end

end A372242.P6666656738648247873

namespace A372242

/-- `A033999(n+1)+2*A371843(n)` -/
def P6666656738648247873.Spec : Prop :=
  ∀ n, P6666656738648247873.a n = A372242 n

/-- Found by the tactic `unfold_references`. -/
theorem P6666656738648247873.correct : P6666656738648247873.Spec := by
  intro n
  simp only [A372242, Nat.add_sub_cancel, A372242.P6666656738648247873.a, A372242.P8379858384881024964.a, A000045, A000045.P11838749114346432762.a, A033999, A033999.P17703899380244199787.a, A371843, A371843.P2262643794716352472.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A372242

/-! ## A372242.P8594175140025696595

`A022112(n)+A371843(n)-A000032(n)`
-/

namespace A372242.P8594175140025696595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022112 n + (A371843 n - A000032 n)

end

end A372242.P8594175140025696595

namespace A372242

/-- `A022112(n)+A371843(n)-A000032(n)` -/
def P8594175140025696595.Spec : Prop :=
  ∀ n, P8594175140025696595.a n = A372242 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8594175140025696595.correct : P8594175140025696595.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A372242] [A372242.P8594175140025696595.a, A372242.P8379858384881024964.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022112, A022112.P1023022218861032666.a, A371843, A371843.P2262643794716352472.a]

end A372242

/-! ## A372242.P7421012357026954417

`A371843(n)+A371843(n)-A033999(n)`
-/

namespace A372242.P7421012357026954417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371843 n + (A371843 n - A033999 n)

end

end A372242.P7421012357026954417

namespace A372242

/-- `A371843(n)+A371843(n)-A033999(n)` -/
def P7421012357026954417.Spec : Prop :=
  ∀ n, P7421012357026954417.a n = A372242 n

/-- Found by the tactic `unfold_references`. -/
theorem P7421012357026954417.correct : P7421012357026954417.Spec := by
  intro n
  simp only [A372242, Nat.add_sub_cancel, A372242.P7421012357026954417.a, A372242.P8379858384881024964.a, A000045, A000045.P11838749114346432762.a, A033999, A033999.P17703899380244199787.a, A371843, A371843.P2262643794716352472.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A372242

/-! ## A372242.P5070544916854001795

`A022122(n)+A097133(n)-A097135(n+1)`
-/

namespace A372242.P5070544916854001795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022122 n + (A097133 n - A097135 (n + 1))

end

end A372242.P5070544916854001795

namespace A372242

/-- `A022122(n)+A097133(n)-A097135(n+1)` -/
def P5070544916854001795.Spec : Prop :=
  ∀ n, P5070544916854001795.a n = A372242 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5070544916854001795.correct : P5070544916854001795.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A372242] [A372242.P5070544916854001795.a, A372242.P8379858384881024964.a] [A000045, A000045.P11838749114346432762.a, A022122, A022122.P15218543973315576389.a, A097133, A097133.P8765087411326853720.a, A097135, A097135.P5878186799918296249.a]

end A372242

/-! ## A372242.P1484258854849729677

`A022324(n)-A001350(n)`
-/

namespace A372242.P1484258854849729677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022324 n - A001350 n

end

end A372242.P1484258854849729677

namespace A372242

/-- `A022324(n)-A001350(n)` -/
def P1484258854849729677.Spec : Prop :=
  ∀ n, P1484258854849729677.a n = A372242 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1484258854849729677.correct : P1484258854849729677.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A372242] [A372242.P1484258854849729677.a, A372242.P8379858384881024964.a] [A000045, A000045.P11838749114346432762.a, A001350, A001350.P9806914175357381787.a, A022324, A022324.P639653739763280728.a]

end A372242

/-!
# A372243: Number of maverick graphs on n vertices.

The programs for A372243, there is no canonical definition to state claims against.
-/

/-! ## A372243.P8771482488460353762

`A098093(A375406(n))-1`
-/

namespace A372243.P8771482488460353762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098093 (A375406 n).toNat - 1

end

end A372243.P8771482488460353762

/-! ## A372243.P5154440630144820664

`floor(A390291(n+1)/A111176(n+1))`
-/

namespace A372243.P5154440630144820664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A390291 (n + 1) : ℚ) / (A111176 (n + 1) : ℚ)⌋

end

end A372243.P5154440630144820664

/-! ## A372243.P2343575359910303238

`A002216(A324231(n+1))*A240079(n)`
-/

namespace A372243.P2343575359910303238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002216 (A324231 (n + 1)).toNat * A240079 n

end

end A372243.P2343575359910303238

/-! ## A372243.P18164864080203570830

`A279329(A250120(2*(n+2))+A006390(n))`
-/

namespace A372243.P18164864080203570830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279329 (A250120 (2 * (n + 2)) + A006390 n).toNat

end

end A372243.P18164864080203570830

/-! ## A372243.P5637339044928049808

`A268394(A147322(n+1)²)-A147158(n+1)`
-/

namespace A372243.P5637339044928049808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268394 (A147322 (n + 1) ^ 2).toNat - A147158 (n + 1)

end

end A372243.P5637339044928049808

/-!
# A372246: E.g.f. A(x) satisfies A(x) = exp( x * A(x) * (1 + A(x)^(1/2)) ).

The programs for A372246, there is no canonical definition to state claims against.
-/

/-! ## A372246.P559822924801372478

`A258872(n)+A174615(∑[abs(1-n)!]-1)`
-/

namespace A372246.P559822924801372478
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258872 n + A174615 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A372246.P559822924801372478

/-!
# A372247: Lowest prime p in a ladder of 4 consecutive primes p, p+2, p+6, p+14.

The programs for A372247, there is no canonical definition to state claims against.
-/

/-! ## A372247.P15307018757856868619

`∩[A007529(n+1), A354284(n+1)]`
-/

namespace A372247.P15307018757856868619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007529 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354284 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372247.P15307018757856868619

/-! ## A372247.P15300735767784464043

`∩[A153417(n+1), A210361(n+1)]`
-/

namespace A372247.P15300735767784464043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153417 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210361 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372247.P15300735767784464043

/-! ## A372247.P16118967144437978589

`∩[A022004(n+1), A354284(n+1)]`
-/

namespace A372247.P16118967144437978589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022004 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354284 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372247.P16118967144437978589

/-! ## A372247.P17861225789279304320

`∩[A181605(n+1), A354284(n+1)]`
-/

namespace A372247.P17861225789279304320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181605 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354284 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372247.P17861225789279304320

/-! ## A372247.P6862025278905967401

`∩[A210361(n+1), A354284(n+1)]`
-/

namespace A372247.P6862025278905967401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210361 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354284 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372247.P6862025278905967401

/-!
# A372248: Lowest prime p in a ladder of 5 consecutive primes p, p+2, p+6, p+14, p+30.

The programs for A372248, there is no canonical definition to state claims against.
-/

/-! ## A372248.P1608531680183096276

`∩[A022004(n+1), A354284(n+1)-2]`
-/

namespace A372248.P1608531680183096276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022004 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354284 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372248.P1608531680183096276

/-! ## A372248.P1667371504164730305

`∩[A210361(n+1), A354284(n+1)-2]`
-/

namespace A372248.P1667371504164730305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210361 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354284 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372248.P1667371504164730305

/-! ## A372248.P7861699628933933191

`∩[A341357(n+1), A354284(n+1)-2]`
-/

namespace A372248.P7861699628933933191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341357 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354284 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372248.P7861699628933933191

/-! ## A372248.P17014776442878874999

`A000040(A257892(1+n))`
-/

namespace A372248.P17014776442878874999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A257892 (1 + n)).toNat

end

end A372248.P17014776442878874999

/-!
# A372250: E.g.f. A(x) satisfies A(x) = exp( x * A(x) * (1 + x^2 * A(x)) ).

The programs for A372250, the canonical program `A372250.P566681705989948588` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372250 has offset 0).

The definition of A372250 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372250.P566681705989948588

`n!*∑{#}[floor(n/3), (n-#+1)^(n-2*#-1)/(#!*(n-3*#)!)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372250

/-- `n!*∑{#}[floor(n/3), (n-#+1)^(n-2*#-1)/(#!*(n-3*#)!)]` -/
def P566681705989948588.Spec : Prop :=
  ∀ n, P566681705989948588.a n = (A372250 n : ℚ)

end A372250

/-! ## A372250.P17223593288141213155

`A286999(A204042(n))`
-/

namespace A372250.P17223593288141213155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286999 (A204042 n).toNat

end

end A372250.P17223593288141213155

namespace A372250

/-- `A286999(A204042(n))` -/
def P17223593288141213155.Spec : Prop :=
  ∀ n, P17223593288141213155.a n = A372250 n

end A372250

/-!
# A372251: E.g.f. A(x) satisfies A(x) = exp( x * A(x)^2 * (1 + A(x))/2 ).

The programs for A372251, the canonical program `A372251.P6935497429701189646` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372251 has offset 0).

The definition of A372251 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372251.P6935497429701189646

`1/2*∑{#}[n, (n+#/2+1/2)^(n-1)*C(n, #)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372251

/-- `1/2*∑{#}[n, (n+#/2+1/2)^(n-1)*C(n, #)]` -/
def P6935497429701189646.Spec : Prop :=
  ∀ n, P6935497429701189646.a n = (A372251 n : ℚ)

end A372251

/-! ## A372251.P4886783234372698366

`A380043(n)+A189078(A003046(n))`
-/

namespace A372251.P4886783234372698366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380043 n + A189078 (A003046 n).toNat

end

end A372251.P4886783234372698366

namespace A372251

/-- `A380043(n)+A189078(A003046(n))` -/
def P4886783234372698366.Spec : Prop :=
  ∀ n, P4886783234372698366.a n = A372251 n

end A372251

/-!
# A372252: a(n) = A000045(n+1)*A000292(n) (product of a Fibonacci number and a tetrahedral number).

The programs for A372252, the canonical program `A372252.P9407473101100021253` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372252 has offset 0).

The definition of A372252 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(n+1)*A000292(n)` (program `A372252.P9407473101100021253`, by `A372252.P9407473101100021253.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A372252.P9407473101100021253

`A000045(n+1)*A000292(n)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A372252

/-- `A000045(n+1)*A000292(n)` -/
def P9407473101100021253.Spec : Prop :=
  ∀ n, P9407473101100021253.a n = A372252 n

theorem P9407473101100021253.correct : P9407473101100021253.Spec := by
  intro n
  simp only [A372252]

end A372252

/-! ## A372252.P8582371055814644920

`ogf((x+4x^2+4x^4-x^5)/(1-4x+2x^2+8x^3-5x^4-8x^5+2x^6+4x^7+x^8))`
-/

namespace A372252.P8582371055814644920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 4, 0, 4, -1] [1, -4, 2, 8, -5, -8, 2, 4, 1] n

end

end A372252.P8582371055814644920

namespace A372252

/-- `ogf((x+4x^2+4x^4-x^5)/(1-4x+2x^2+8x^3-5x^4-8x^5+2x^6+4x^7+x^8))` -/
def P8582371055814644920.Spec : Prop :=
  ∀ n, P8582371055814644920.a n = A372252 n

end A372252

/-! ## A372252.P9709174692741658700

`∑[a(n-1)+a(n-2)]*∑[∑[n]]` with `a(0)=1, a(1)=0`
-/

namespace A372252.P9709174692741658700
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  f1 (n - 1) + f1 (n - 2)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A372252.P9709174692741658700

namespace A372252

/-- `∑[a(n-1)+a(n-2)]*∑[∑[n]]` -/
def P9709174692741658700.Spec : Prop :=
  ∀ n, (P9709174692741658700.a n : ℤ) = A372252 n

end A372252

/-! ## A372252.P540671889390600703

`∑[∑[n]]*∑[A212804(n)]`
-/

namespace A372252.P540671889390600703
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * (∑ j ∈ Finset.range (n + 1), f3 j)

end

end A372252.P540671889390600703

namespace A372252

/-- `∑[∑[n]]*∑[A212804(n)]` -/
def P540671889390600703.Spec : Prop :=
  ∀ n, P540671889390600703.a n = A372252 n

end A372252

/-! ## A372252.P10283819042583192048

`n/3*A390525(n+1)`
-/

namespace A372252.P10283819042583192048
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 3 * (A390525 (n + 1) : ℚ)

end

end A372252.P10283819042583192048

namespace A372252

/-- `n/3*A390525(n+1)` -/
def P10283819042583192048.Spec : Prop :=
  ∀ n, P10283819042583192048.a n = (A372252 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10283819042583192048.correct : P10283819042583192048.Spec := by
  intro n
  simp only [A372252, Nat.add_sub_cancel, A372252.P10283819042583192048.a, A372252.P9407473101100021253.a, A000045, A000045.P11838749114346432762.a, A000292, A000292.P18322089543142633594.a, A390525, A390525.P327141548468234781.a, A000217, A000217.P10269402890581615239.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A372252

/-! ## A372252.P11790941481280039349

`C(n+2, 3)*A000045(n+1)`
-/

namespace A372252.P11790941481280039349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 2) 3 : ℤ) * A000045 (n + 1)

end

end A372252.P11790941481280039349

namespace A372252

/-- `C(n+2, 3)*A000045(n+1)` -/
def P11790941481280039349.Spec : Prop :=
  ∀ n, P11790941481280039349.a n = A372252 n

/-- Found by the tactic `unfold_references`. -/
theorem P11790941481280039349.correct : P11790941481280039349.Spec := by
  intro n
  simp only [A372252, Nat.add_sub_cancel, A372252.P11790941481280039349.a, A372252.P9407473101100021253.a, A000045, A000045.P11838749114346432762.a, A000292, A000292.P18322089543142633594.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A372252

/-! ## A372252.P18233801936588021662

`∑[∑[n]]*A327035(3*n+1)`
-/

namespace A372252.P18233801936588021662
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A327035 (3 * n + 1)

end

end A372252.P18233801936588021662

namespace A372252

/-- `∑[∑[n]]*A327035(3*n+1)` -/
def P18233801936588021662.Spec : Prop :=
  ∀ n, P18233801936588021662.a n = A372252 n

end A372252

/-! ## A372252.P17084199070090046995

`A000292(n)*A079977(2*n)`
-/

namespace A372252.P17084199070090046995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 n * A079977 (2 * n)

end

end A372252.P17084199070090046995

namespace A372252

/-- `A000292(n)*A079977(2*n)` -/
def P17084199070090046995.Spec : Prop :=
  ∀ n, P17084199070090046995.a n = A372252 n

end A372252

/-! ## A372252.P7734190612080295655

`Δ[A157725(n+2)]*A000292(n)`
-/

namespace A372252.P7734190612080295655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157725 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000292 n

end

end A372252.P7734190612080295655

namespace A372252

/-- `Δ[A157725(n+2)]*A000292(n)` -/
def P7734190612080295655.Spec : Prop :=
  ∀ n, P7734190612080295655.a n = A372252 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7734190612080295655.correct : P7734190612080295655.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A372252] [A372252.P7734190612080295655.f1, A372252.P7734190612080295655.a, A372252.P9407473101100021253.a] [A000045, A000045.P11838749114346432762.a, A000292, A000292.P18322089543142633594.a, A157725, A157725.P13486500630838488650.a]

end A372252

/-! ## A372252.P13086684032263590128

`A000292(n)*A103609(A004273(n+2))`
-/

namespace A372252.P13086684032263590128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 n * A103609 (A004273 (n + 2)).toNat

end

end A372252.P13086684032263590128

namespace A372252

/-- `A000292(n)*A103609(A004273(n+2))` -/
def P13086684032263590128.Spec : Prop :=
  ∀ n, P13086684032263590128.a n = A372252 n

end A372252

/-! ## A372252.P1509354536199610236

`(A005581(n+1)-A000217(n))*A000045(n+1)`
-/

namespace A372252.P1509354536199610236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A005581 (n + 1) - A000217 n) * A000045 (n + 1)

end

end A372252.P1509354536199610236

namespace A372252

/-- `(A005581(n+1)-A000217(n))*A000045(n+1)` -/
def P1509354536199610236.Spec : Prop :=
  ∀ n, P1509354536199610236.a n = A372252 n

/-- Found by the tactic `unfold_references`. -/
theorem P1509354536199610236.correct : P1509354536199610236.Spec := by
  intro n
  simp only [A372252, Nat.add_sub_cancel, A372252.P1509354536199610236.a, A372252.P9407473101100021253.a, A000045, A000045.P11838749114346432762.a, A000217, A000217.P10269402890581615239.a, A000292, A000292.P18322089543142633594.a, A005581, A005581.P11014497433873413039.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A372252

/-! ## A372252.P12065687180354104496

`∑[∑[n]]*A054450(∑[n])`
-/

namespace A372252.P12065687180354104496
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A054450 (∑ j ∈ Finset.range (n + 1), f3 j)

end

end A372252.P12065687180354104496

namespace A372252

/-- `∑[∑[n]]*A054450(∑[n])` -/
def P12065687180354104496.Spec : Prop :=
  ∀ n, P12065687180354104496.a n = A372252 n

end A372252

/-! ## A372252.P2109257993568720108

`A000292(n)*A094441(∑[n])`
-/

namespace A372252.P2109257993568720108
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 n * A094441 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A372252.P2109257993568720108

namespace A372252

/-- `A000292(n)*A094441(∑[n])` -/
def P2109257993568720108.Spec : Prop :=
  ∀ n, P2109257993568720108.a n = A372252 n

end A372252

/-!
# A372255: a(1) = 1, a(n) = n*(n-2)! + n - 1.

The programs for A372255, there is no canonical definition to state claims against.
-/

/-! ## A372255.P9870127123597642321

`(1+n)*abs(1-n)!+n`
-/

namespace A372255.P9870127123597642321
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) * Nat.factorial |1 - (n : ℤ)|.toNat + n

end

end A372255.P9870127123597642321

/-! ## A372255.P2148231520380312750

`char[1]+A059171(n+1)+n`
-/

namespace A372255.P2148231520380312750
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (A059171 (n + 1) + (n : ℤ))

end

end A372255.P2148231520380312750

/-! ## A372255.P12019899998934041237

`A397775(C(n, 2))*(n+1)+n`
-/

namespace A372255.P12019899998934041237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397775 (Nat.choose n 2) * (n + 1 : ℤ) + (n : ℤ)

end

end A372255.P12019899998934041237

/-! ## A372255.P8653836313234437555

`A086520(n²)!*(n+1)+n`
-/

namespace A372255.P8653836313234437555
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A086520 (n ^ 2)).toNat * (n + 1) + n

end

end A372255.P8653836313234437555

/-! ## A372255.P9445233660801136099

`log2(A011782(n))!*(n+1)+n`
-/

namespace A372255.P9445233660801136099
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat * (n + 1) + n

end

end A372255.P9445233660801136099

/-! ## A372255.P8896988090421650491

`(A028310(n)-1)!*(n+1)+n`
-/

namespace A372255.P8896988090421650491
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A028310 n - 1).toNat * (n + 1) + n

end

end A372255.P8896988090421650491

/-! ## A372255.P16281664484763635812

`(n+1)*A098361(∑[n]+1)+n`
-/

namespace A372255.P16281664484763635812
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A098361 (∑ j ∈ Finset.range (n + 1), f1 j + 1) + (n : ℤ)

end

end A372255.P16281664484763635812

/-! ## A372255.P1569548881336106950

`record[(row(n)+1)*(A084938(n)+1)-1]`
-/

namespace A372255.P1569548881336106950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n + 1 : ℤ) * (A084938 n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A372255.P1569548881336106950

/-! ## A372255.P22541108011167189

`A076571(A000124(n))+n`
-/

namespace A372255.P22541108011167189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076571 (A000124 n).toNat + (n : ℤ)

end

end A372255.P22541108011167189

/-!
# A372256: a(n) = (n-1)!/2^floor((n-1)/2) + floor((n-1)/2).

The programs for A372256, the canonical program `A372256.P11977261990455443582` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372256 has offset 1).

The definition of A372256 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372256.P11977261990455443582

`n!/2^floor(n/2)+floor(n/2)`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372256

/-- `n!/2^floor(n/2)+floor(n/2)` -/
def P11977261990455443582.Spec : Prop :=
  ∀ n, P11977261990455443582.a n = (A372256 (n + 1) : ℚ)

end A372256

/-! ## A372256.P3054603788942089454

`A090932(n)+floor(n/2)`
-/

namespace A372256.P3054603788942089454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090932 n + ⌊(n : ℚ) / 2⌋

end

end A372256.P3054603788942089454

namespace A372256

/-- `A090932(n)+floor(n/2)` -/
def P3054603788942089454.Spec : Prop :=
  ∀ n, P3054603788942089454.a n = A372256 (n + 1)

end A372256

/-! ## A372256.P10773083903744282379

`A008619(n)+A090932(n)-1`
-/

namespace A372256.P10773083903744282379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n + (A090932 n - 1)

end

end A372256.P10773083903744282379

namespace A372256

/-- `A008619(n)+A090932(n)-1` -/
def P10773083903744282379.Spec : Prop :=
  ∀ n, P10773083903744282379.a n = A372256 (n + 1)

end A372256

/-! ## A372256.P6504877329763975471

`A032766(n)+A090932(n)-n`
-/

namespace A372256.P6504877329763975471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 n + (A090932 n - (n : ℤ))

end

end A372256.P6504877329763975471

namespace A372256

/-- `A032766(n)+A090932(n)-n` -/
def P6504877329763975471.Spec : Prop :=
  ∀ n, P6504877329763975471.a n = A372256 (n + 1)

end A372256

/-!
# A372257: An infinite sequence over {0,1,2,3} without palindromes of length more than 1.

The programs for A372257, the canonical program `A372257.P4449125955602869513` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372257 has offset 0).

The definition of A372257 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A372257.P3085486932144363555

`A372258(n)+and(2, n)`
-/

namespace A372257.P3085486932144363555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372258 n + (Nat.land 2 n : ℤ)

end

end A372257.P3085486932144363555

namespace A372257

/-- `A372258(n)+and(2, n)` -/
def P3085486932144363555.Spec : Prop :=
  ∀ n, P3085486932144363555.a n = A372257 n

end A372257

/-! ## A372257.P4102968948010889760

`A372258(n)+2*A021913(n)`
-/

namespace A372257.P4102968948010889760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372258 n + 2 * A021913 n

end

end A372257.P4102968948010889760

namespace A372257

/-- `A372258(n)+2*A021913(n)` -/
def P4102968948010889760.Spec : Prop :=
  ∀ n, P4102968948010889760.a n = A372257 n

end A372257

/-! ## A372257.P4449125955602869513

`xor(n%4, A038189(A008619(n)))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A372257

/-- `xor(n%4, A038189(A008619(n)))` -/
def P4449125955602869513.Spec : Prop :=
  ∀ n, P4449125955602869513.a n = A372257 n

theorem P4449125955602869513.correct : P4449125955602869513.Spec := by
  intro n
  simp only [A372257]

end A372257

/-! ## A372257.P1950314893029663616

`A014709(A014682(n))-A057077(n)`
-/

namespace A372257.P1950314893029663616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014709 (A014682 n).toNat - A057077 n

end

end A372257.P1950314893029663616

namespace A372257

/-- `A014709(A014682(n))-A057077(n)` -/
def P1950314893029663616.Spec : Prop :=
  ∀ n, P1950314893029663616.a n = A372257 n

end A372257

/-! ## A372257.P4147112081702231460

`A088431(A008620(3*n+4))-A133872(n)`
-/

namespace A372257.P4147112081702231460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088431 (A008620 (3 * n + 4)).toNat - A133872 n

end

end A372257.P4147112081702231460

namespace A372257

/-- `A088431(A008620(3*n+4))-A133872(n)` -/
def P4147112081702231460.Spec : Prop :=
  ∀ n, P4147112081702231460.a n = A372257 n

end A372257

/-! ## A372257.P1478743352419387317

`floor(A122002(A003188(n+1))/2)`
-/

namespace A372257.P1478743352419387317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A122002 (A003188 (n + 1)).toNat : ℚ) / 2⌋

end

end A372257.P1478743352419387317

namespace A372257

/-- `floor(A122002(A003188(n+1))/2)` -/
def P1478743352419387317.Spec : Prop :=
  ∀ n, P1478743352419387317.a n = A372257 n

end A372257

/-!
# A372258: An infinite sequence over {0,1} with no palindromes of length > 12.

The programs for A372258, the canonical program `A372258.P5304101874703348284` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372258 has offset 0).

The definition of A372258 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A372257, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A372258.P5304101874703348284

`A372257(n)%2`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A372258

/-- `A372257(n)%2` -/
def P5304101874703348284.Spec : Prop :=
  ∀ n, P5304101874703348284.a n = A372258 n

theorem P5304101874703348284.correct : P5304101874703348284.Spec := by
  intro n
  simp only [A372258]

end A372258

/-! ## A372258.P2042600679149050072

`(n+A014707(floor(n/2)))%2`
-/

namespace A372258.P2042600679149050072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) + A014707 ⌊(n : ℚ) / 2⌋.toNat) 2

end

end A372258.P2042600679149050072

namespace A372258

/-- `(n+A014707(floor(n/2)))%2` -/
def P2042600679149050072.Spec : Prop :=
  ∀ n, P2042600679149050072.a n = A372258 n

end A372258

/-! ## A372258.P17831761367241638973

`char[A014577(n)+2*n]`
-/

namespace A372258.P17831761367241638973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014577 n + (2 * n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A372258.P17831761367241638973

namespace A372258

/-- `char[A014577(n)+2*n]` -/
def P17831761367241638973.Spec : Prop :=
  ∀ n, (P17831761367241638973.a n : ℤ) = A372258 n

end A372258

/-! ## A372258.P3133096855316137749

`char[Δ[n²]-A014707(n)]`
-/

namespace A372258.P3133096855316137749
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - A014707 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A372258.P3133096855316137749

namespace A372258

/-- `char[Δ[n²]-A014707(n)]` -/
def P3133096855316137749.Spec : Prop :=
  ∀ n, (P3133096855316137749.a n : ℤ) = A372258 n

end A372258

/-! ## A372258.P4370946450264532240

`comp[∑[A007400(n)-1]]%2`
-/

namespace A372258.P4370946450264532240
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007400 n - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n % 2

end

end A372258.P4370946450264532240

namespace A372258

/-- `comp[∑[A007400(n)-1]]%2` -/
def P4370946450264532240.Spec : Prop :=
  ∀ n, (P4370946450264532240.a n : ℤ) = A372258 n

end A372258

/-! ## A372258.P13473561490284089691

`A000217(floor((n+1)/(or(n, n+2)-n)))%2`
-/

namespace A372258.P13473561490284089691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000217 ⌊(n + 1 : ℚ) / ((Nat.lor n (n + 2) : ℤ) - (n : ℤ) : ℚ)⌋.toNat) 2

end

end A372258.P13473561490284089691

namespace A372258

/-- `A000217(floor((n+1)/(or(n, n+2)-n)))%2` -/
def P13473561490284089691.Spec : Prop :=
  ∀ n, P13473561490284089691.a n = A372258 n

end A372258

/-! ## A372258.P10698707606022307095

`A021913(n)-A343173(n)`
-/

namespace A372258.P10698707606022307095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021913 n - A343173 n

end

end A372258.P10698707606022307095

namespace A372258

/-- `A021913(n)-A343173(n)` -/
def P10698707606022307095.Spec : Prop :=
  ∀ n, P10698707606022307095.a n = A372258 n

end A372258

/-! ## A372258.P743975111600714418

`and(A000328(n), A372257(n))`
-/

namespace A372258.P743975111600714418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000328 n) (A372257 n)

end

end A372258.P743975111600714418

namespace A372258

/-- `and(A000328(n), A372257(n))` -/
def P743975111600714418.Spec : Prop :=
  ∀ n, P743975111600714418.a n = A372258 n

end A372258

/-! ## A372258.P17363829747006491833

`and(A001513(n), A372257(n))`
-/

namespace A372258.P17363829747006491833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001513 n) (A372257 n)

end

end A372258.P17363829747006491833

namespace A372258

/-- `and(A001513(n), A372257(n))` -/
def P17363829747006491833.Spec : Prop :=
  ∀ n, P17363829747006491833.a n = A372258 n

end A372258

/-! ## A372258.P12322662302329812505

`and(A001535(n), A372257(n))`
-/

namespace A372258.P12322662302329812505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001535 n) (A372257 n)

end

end A372258.P12322662302329812505

namespace A372258

/-- `and(A001535(n), A372257(n))` -/
def P12322662302329812505.Spec : Prop :=
  ∀ n, P12322662302329812505.a n = A372258 n

end A372258

/-! ## A372258.P18034453038880804715

`and(A001546(n), A372257(n))`
-/

namespace A372258.P18034453038880804715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001546 n) (A372257 n)

end

end A372258.P18034453038880804715

namespace A372258

/-- `and(A001546(n), A372257(n))` -/
def P18034453038880804715.Spec : Prop :=
  ∀ n, P18034453038880804715.a n = A372258 n

end A372258

/-! ## A372258.P12071123909007626247

`and(A001844(n), A372257(n))`
-/

namespace A372258.P12071123909007626247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001844 n) (A372257 n)

end

end A372258.P12071123909007626247

namespace A372258

/-- `and(A001844(n), A372257(n))` -/
def P12071123909007626247.Spec : Prop :=
  ∀ n, P12071123909007626247.a n = A372258 n

end A372258

/-! ## A372258.P4042746116592292017

`and(A001846(n), A372257(n))`
-/

namespace A372258.P4042746116592292017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001846 n) (A372257 n)

end

end A372258.P4042746116592292017

namespace A372258

/-- `and(A001846(n), A372257(n))` -/
def P4042746116592292017.Spec : Prop :=
  ∀ n, P4042746116592292017.a n = A372258 n

end A372258

/-! ## A372258.P166078124618820161

`and(A001848(n), A372257(n))`
-/

namespace A372258.P166078124618820161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001848 n) (A372257 n)

end

end A372258.P166078124618820161

namespace A372258

/-- `and(A001848(n), A372257(n))` -/
def P166078124618820161.Spec : Prop :=
  ∀ n, P166078124618820161.a n = A372258 n

end A372258

/-! ## A372258.P538817119092866943

`and(A003185(n), A372257(n))`
-/

namespace A372258.P538817119092866943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A003185 n) (A372257 n)

end

end A372258.P538817119092866943

namespace A372258

/-- `and(A003185(n), A372257(n))` -/
def P538817119092866943.Spec : Prop :=
  ∀ n, P538817119092866943.a n = A372258 n

end A372258

/-! ## A372258.P9278438550370272250

`and(A004768(n), A372257(n))`
-/

namespace A372258.P9278438550370272250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A004768 n) (A372257 n)

end

end A372258.P9278438550370272250

namespace A372258

/-- `and(A004768(n), A372257(n))` -/
def P9278438550370272250.Spec : Prop :=
  ∀ n, P9278438550370272250.a n = A372258 n

end A372258

/-! ## A372258.P7116059967834144366

`and(A007204(n), A372257(n))`
-/

namespace A372258.P7116059967834144366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007204 n) (A372257 n)

end

end A372258.P7116059967834144366

namespace A372258

/-- `and(A007204(n), A372257(n))` -/
def P7116059967834144366.Spec : Prop :=
  ∀ n, P7116059967834144366.a n = A372258 n

end A372258

/-! ## A372258.P4779379375350728689

`and(A008349(n), A372257(n))`
-/

namespace A372258.P4779379375350728689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008349 n) (A372257 n)

end

end A372258.P4779379375350728689

namespace A372258

/-- `and(A008349(n), A372257(n))` -/
def P4779379375350728689.Spec : Prop :=
  ∀ n, P4779379375350728689.a n = A372258 n

end A372258

/-! ## A372258.P4789141555506683547

`and(A008358(n), A372257(n))`
-/

namespace A372258.P4789141555506683547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008358 n) (A372257 n)

end

end A372258.P4789141555506683547

namespace A372258

/-- `and(A008358(n), A372257(n))` -/
def P4789141555506683547.Spec : Prop :=
  ∀ n, P4789141555506683547.a n = A372258 n

end A372258

/-! ## A372258.P15360449389928536299

`and(A008362(n), A372257(n))`
-/

namespace A372258.P15360449389928536299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008362 n) (A372257 n)

end

end A372258.P15360449389928536299

namespace A372258

/-- `and(A008362(n), A372257(n))` -/
def P15360449389928536299.Spec : Prop :=
  ∀ n, P15360449389928536299.a n = A372258 n

end A372258

/-!
# A372263: Least odd prime factor of the n-th sum of two consecutive primes, A001043(n) = prime(n) + prime(n+1), or 2 if there is no odd prime factor.

The programs for A372263, the canonical program `A372263.P7775255301555679963` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372263 has offset 1).

The definition of A372263 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372263.P7775255301555679963

`A020639(max(A000265(A001043(n+1)), 2))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A372263

/-- `A020639(max(A000265(A001043(n+1)), 2))` -/
def P7775255301555679963.Spec : Prop :=
  ∀ n, P7775255301555679963.a n = A372263 (n + 1)

theorem P7775255301555679963.correct : P7775255301555679963.Spec := by
  intro n
  simp only [A372263, Nat.add_sub_cancel]

end A372263

/-! ## A372263.P3842650117800861343

`max(A078701(A001043(n+1)), 2)`
-/

namespace A372263.P3842650117800861343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A078701 (A001043 (n + 1)).toNat) (2 : ℤ)

end

end A372263.P3842650117800861343

namespace A372263

/-- `max(A078701(A001043(n+1)), 2)` -/
def P3842650117800861343.Spec : Prop :=
  ∀ n, P3842650117800861343.a n = A372263 (n + 1)

end A372263

/-!
# A372264: a(n) = n! - n^2 + 2n - 1.

The programs for A372264, the canonical program `A372264.P15307679363742007622` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372264 has offset 1).

The definition of A372264 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)!-(n+1)²+2*(n+1)-1` (program `A372264.P15307679363742007622`, by `A372264.P15307679363742007622.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A372264.P15307679363742007622

`(n+1)!-(n+1)²+2*(n+1)-1`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372264

/-- `(n+1)!-(n+1)²+2*(n+1)-1` -/
def P15307679363742007622.Spec : Prop :=
  ∀ n, P15307679363742007622.a n = A372264 (n + 1)

theorem P15307679363742007622.correct : P15307679363742007622.Spec := by
  intro n
  simp only [A372264, Nat.add_sub_cancel]

end A372264

/-! ## A372264.P16377225112323705751

`(1+n)!-n²`
-/

namespace A372264.P16377225112323705751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (1 + n) : ℤ) - (n ^ 2 : ℤ)

end

end A372264.P16377225112323705751

namespace A372264

/-- `(1+n)!-n²` -/
def P16377225112323705751.Spec : Prop :=
  ∀ n, P16377225112323705751.a n = A372264 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P16377225112323705751.correct : P16377225112323705751.Spec := by
  intro n
  simp only [A372264, Nat.add_sub_cancel, A372264.P16377225112323705751.a, A372264.P15307679363742007622.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A372264

/-! ## A372264.P4527914128382395138

`record[col(n)!]-n²`
-/

namespace A372264.P4527914128382395138
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.triCol n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) - (n ^ 2 : ℤ)

end

end A372264.P4527914128382395138

namespace A372264

/-- `record[col(n)!]-n²` -/
def P4527914128382395138.Spec : Prop :=
  ∀ n, P4527914128382395138.a n = A372264 (n + 1)

end A372264

/-! ## A372264.P13237304022598633988

`abs(∏[1+n]-n²)`
-/

namespace A372264.P13237304022598633988
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n ^ 2 : ℤ)|

end

end A372264.P13237304022598633988

namespace A372264

/-- `abs(∏[1+n]-n²)` -/
def P13237304022598633988.Spec : Prop :=
  ∀ n, P13237304022598633988.a n = A372264 (n + 1)

end A372264

/-! ## A372264.P2209170220927308274

`∑[1+(n!-2)*n]`
-/

namespace A372264.P2209170220927308274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ((Nat.factorial n : ℤ) - 2) * (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372264.P2209170220927308274

namespace A372264

/-- `∑[1+(n!-2)*n]` -/
def P2209170220927308274.Spec : Prop :=
  ∀ n, P2209170220927308274.a n = A372264 (n + 1)

end A372264

/-! ## A372264.P1935249743618016393

`∑[1-(2*n-Δ[n!])]`
-/

namespace A372264.P1935249743618016393
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((2 * n : ℤ) - ((f2 (n + 1) : ℤ) - (f2 n : ℤ)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372264.P1935249743618016393

namespace A372264

/-- `∑[1-(2*n-Δ[n!])]` -/
def P1935249743618016393.Spec : Prop :=
  ∀ n, P1935249743618016393.a n = A372264 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1935249743618016393.correct : P1935249743618016393.Spec := by
  sequence_tactic Tactics.keepers_merged [A372264] [A372264.P1935249743618016393.f2, A372264.P1935249743618016393.f1, A372264.P1935249743618016393.a, A372264.P15307679363742007622.a] []

end A372264

/-! ## A372264.P5771172393102448341

`(n+1)!+1-fp[sqrt(n)]`
-/

namespace A372264.P5771172393102448341
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) + 1 : ℤ) - (SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0 : ℤ)

end

end A372264.P5771172393102448341

namespace A372264

/-- `(n+1)!+1-fp[sqrt(n)]` -/
def P5771172393102448341.Spec : Prop :=
  ∀ n, P5771172393102448341.a n = A372264 (n + 1)

end A372264

/-! ## A372264.P14027457410005071152

`(n+1)*(n!-n)+n`
-/

namespace A372264.P14027457410005071152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * ((Nat.factorial n : ℤ) - (n : ℤ)) + (n : ℤ)

end

end A372264.P14027457410005071152

namespace A372264

/-- `(n+1)*(n!-n)+n` -/
def P14027457410005071152.Spec : Prop :=
  ∀ n, P14027457410005071152.a n = A372264 (n + 1)

/-- Found by the tactic `unfold_norm_num`. -/
theorem P14027457410005071152.correct : P14027457410005071152.Spec := by
  intro n
  simp only [A372264, Nat.add_sub_cancel, A372264.P14027457410005071152.a, A372264.P15307679363742007622.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A372264

/-! ## A372264.P10754957863431282334

`record[lcm(n-1, n!)]-n²`
-/

namespace A372264.P10754957863431282334
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((n : ℤ) - 1) (Nat.factorial n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) - (n ^ 2 : ℤ)

end

end A372264.P10754957863431282334

namespace A372264

/-- `record[lcm(n-1, n!)]-n²` -/
def P10754957863431282334.Spec : Prop :=
  ∀ n, P10754957863431282334.a n = A372264 (n + 1)

end A372264

/-! ## A372264.P13322575590322816993

`∑[Δ[n!]-(n-1+n)]`
-/

namespace A372264.P13322575590322816993
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - ((n : ℤ) - 1 + (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372264.P13322575590322816993

namespace A372264

/-- `∑[Δ[n!]-(n-1+n)]` -/
def P13322575590322816993.Spec : Prop :=
  ∀ n, P13322575590322816993.a n = A372264 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13322575590322816993.correct : P13322575590322816993.Spec := by
  sequence_tactic Tactics.keepers_merged [A372264] [A372264.P13322575590322816993.f2, A372264.P13322575590322816993.f1, A372264.P13322575590322816993.a, A372264.P15307679363742007622.a] []

end A372264

/-!
# A372265: a(n) = floor((2*n - 3 + sqrt(1 + 4*n!))/2).

The programs for A372265, the canonical program `A372265.P13202998235885134476` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372265 has offset 1).

The definition of A372265 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor((2*(n+1)-3+sqrt(1+4*(n+1)!))/2)` (program `A372265.P13202998235885134476`, by `A372265.P13202998235885134476.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A372265.P13202998235885134476

`floor((2*(n+1)-3+sqrt(1+4*(n+1)!))/2)`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372265

/-- `floor((2*(n+1)-3+sqrt(1+4*(n+1)!))/2)` -/
def P13202998235885134476.Spec : Prop :=
  ∀ n, P13202998235885134476.a n = A372265 (n + 1)

theorem P13202998235885134476.correct : P13202998235885134476.Spec := by
  intro n
  simp only [A372265, Nat.add_sub_cancel]

end A372265

/-! ## A372265.P7285400576859111842

`floor(A078160(n+1)/2)+n`
-/

namespace A372265.P7285400576859111842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A078160 (n + 1) : ℚ) / 2⌋ + (n : ℤ)

end

end A372265.P7285400576859111842

namespace A372265

/-- `floor(A078160(n+1)/2)+n` -/
def P7285400576859111842.Spec : Prop :=
  ∀ n, P7285400576859111842.a n = A372265 (n + 1)

end A372265

/-! ## A372265.P11846265828825484401

`row(floor((n+1)!/2))+n`
-/

namespace A372265.P11846265828825484401
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow ⌊(Nat.factorial (n + 1) : ℚ) / 2⌋.toNat + n

end

end A372265.P11846265828825484401

namespace A372265

/-- `row(floor((n+1)!/2))+n` -/
def P11846265828825484401.Spec : Prop :=
  ∀ n, (P11846265828825484401.a n : ℤ) = A372265 (n + 1)

end A372265

/-! ## A372265.P853671964603078258

`round(sqrt((n+1)!+1)+n-1)`
-/

namespace A372265.P853671964603078258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (Nat.factorial (n + 1) + 1 : ℝ) + ((n : ℤ) - 1 : ℝ))

end

end A372265.P853671964603078258

namespace A372265

/-- `round(sqrt((n+1)!+1)+n-1)` -/
def P853671964603078258.Spec : Prop :=
  ∀ n, P853671964603078258.a n = A372265 (n + 1)

end A372265

/-! ## A372265.P13226711549516765483

`round(sqrt(∏[n+1]+1))-1+n`
-/

namespace A372265.P13226711549516765483
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt ((∏ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℝ)) - 1 + (n : ℤ)

end

end A372265.P13226711549516765483

namespace A372265

/-- `round(sqrt(∏[n+1]+1))-1+n` -/
def P13226711549516765483.Spec : Prop :=
  ∀ n, P13226711549516765483.a n = A372265 (n + 1)

end A372265

/-!
# A372266: a(n) = floor((2*n - 3 + sqrt(1 + 8*(n - 2)!))/2).

The programs for A372266, the canonical program `A372266.P9855767510344662118` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372266 has offset 2).

The definition of A372266 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor((2*(n+2)-3+sqrt(1+8*n!))/2)` (program `A372266.P9855767510344662118`, by `A372266.P9855767510344662118.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A372266.P9855767510344662118

`floor((2*(n+2)-3+sqrt(1+8*n!))/2)`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372266

/-- `floor((2*(n+2)-3+sqrt(1+8*n!))/2)` -/
def P9855767510344662118.Spec : Prop :=
  ∀ n, P9855767510344662118.a n = A372266 (n + 2)

theorem P9855767510344662118.correct : P9855767510344662118.Spec := by
  intro n
  simp only [A372266, Nat.add_sub_cancel]

end A372266

/-! ## A372266.P477211469871383460

`n+row(n!)+1`
-/

namespace A372266.P477211469871383460
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + SequenceMachineLib.triRow (Nat.factorial n) + 1

end

end A372266.P477211469871383460

namespace A372266

/-- `n+row(n!)+1` -/
def P477211469871383460.Spec : Prop :=
  ∀ n, (P477211469871383460.a n : ℤ) = A372266 (n + 2)

end A372266

/-! ## A372266.P17649629774020915430

`round(sqrt(2*(n!+1)))+n`
-/

namespace A372266.P17649629774020915430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (2 * (Nat.factorial n + 1) : ℝ)) + (n : ℤ)

end

end A372266.P17649629774020915430

namespace A372266

/-- `round(sqrt(2*(n!+1)))+n` -/
def P17649629774020915430.Spec : Prop :=
  ∀ n, P17649629774020915430.a n = A372266 (n + 2)

end A372266

/-! ## A372266.P12448586021129139365

`round(sqrt(n!/log2(sqrt(2))+1))+n`
-/

namespace A372266.P12448586021129139365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt ((Nat.factorial n : ℝ) / Real.logb 2 (Real.sqrt (2 : ℝ)) + 1)) + (n : ℤ)

end

end A372266.P12448586021129139365

namespace A372266

/-- `round(sqrt(n!/log2(sqrt(2))+1))+n` -/
def P12448586021129139365.Spec : Prop :=
  ∀ n, P12448586021129139365.a n = A372266 (n + 2)

end A372266

/-! ## A372266.P1978670229326479088

`row(A000142(n))+1+n`
-/

namespace A372266.P1978670229326479088
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A000142 n).toNat + 1 + n

end

end A372266.P1978670229326479088

namespace A372266

/-- `row(A000142(n))+1+n` -/
def P1978670229326479088.Spec : Prop :=
  ∀ n, (P1978670229326479088.a n : ℤ) = A372266 (n + 2)

end A372266

/-!
# A372278: E.g.f. A(x) satisfies A(x) = exp( x * (1 + A(x)^(5/2)) ).

The programs for A372278, there is no canonical definition to state claims against.
-/

/-! ## A372278.P10861568271069406703

`A328781(A275829(n+1))+A225294(n)`
-/

namespace A372278.P10861568271069406703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328781 (A275829 (n + 1)).toNat + A225294 n

end

end A372278.P10861568271069406703

/-!
# A372279: E.g.f. A(x) satisfies A(x) = exp( x * ( exp(x) * A(x) )^(5/2) ).

The programs for A372279, there is no canonical definition to state claims against.
-/

/-! ## A372279.P1280803747175878989

`A362656(n)+A025480(A362656(n))`
-/

namespace A372279.P1280803747175878989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362656 n + A025480 (A362656 n).toNat

end

end A372279.P1280803747175878989

/-!
# A372280: Composite numbers k such that the digits of k are in nondecreasing order while the digits of the concatenation of k's ascending order prime factors, with repetition, are in nonincreasing order.

The programs for A372280, there is no canonical definition to state claims against.
-/

/-! ## A372280.P12700475790623249689

`∩[A163122(n+1), A335650(n+1)]`
-/

namespace A372280.P12700475790623249689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163122 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335650 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372280.P12700475790623249689

/-! ## A372280.P2151553257288550091

`A322437(A005425(n))+A100657(n+1)`
-/

namespace A372280.P2151553257288550091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322437 (A005425 n).toNat + A100657 (n + 1)

end

end A372280.P2151553257288550091

/-! ## A372280.P4939573839617442408

`A100657(n+1)+A083919(A051300(n+1))`
-/

namespace A372280.P4939573839617442408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100657 (n + 1) + A083919 (A051300 (n + 1)).toNat

end

end A372280.P4939573839617442408

/-! ## A372280.P16615213998676525888

`A100657(n+1)+A083919(A295461(n+1))`
-/

namespace A372280.P16615213998676525888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100657 (n + 1) + A083919 (A295461 (n + 1)).toNat

end

end A372280.P16615213998676525888

/-!
# A372281: Numbers written in base of triangular numbers where the trailing digits are made as high as possible.

The programs for A372281, there is no canonical definition to state claims against.
-/

/-! ## A372281.P15785740439895377833

`lt[A179016(n-∏{digits}[n, #]), ∑{digits}[n, #]+n]`
-/

namespace A372281.P15785740439895377833
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179016 (n - ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x).prod)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f4 n)).map fun (x : ℕ) => x).sum + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A372281.P15785740439895377833

/-! ## A372281.P14441504302599743465

`lt[n, A001967(A061762(n))]`
-/

namespace A372281.P14441504302599743465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001967 (A061762 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A372281.P14441504302599743465

/-! ## A372281.P9660414487011453475

`lt[A053392(n+3), A007953(n)]`
-/

namespace A372281.P9660414487011453475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053392 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A372281.P9660414487011453475

/-! ## A372281.P7528243263920769168

`lt[A018805(n+1), A061762(n)²]`
-/

namespace A372281.P7528243263920769168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018805 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061762 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A372281.P7528243263920769168

/-!
# A372284: Primes in the order in which they appear in A124652.

The programs for A372284, there is no canonical definition to state claims against.
-/

/-! ## A372284.P1507687400893630095

`A124652(A372009(n+1))`
-/

namespace A372284.P1507687400893630095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124652 (A372009 (n + 1)).toNat

end

end A372284.P1507687400893630095

/-! ## A372284.P13812226307324162369

`p?[A124652(n+1)]`
-/

namespace A372284.P13812226307324162369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124652 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A372284.P13812226307324162369

/-! ## A372284.P8607359011469085569

`p?[Δ[A372111(n+1)]]`
-/

namespace A372284.P8607359011469085569
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372111 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A372284.P8607359011469085569

/-! ## A372284.P5052383519253043565

`filter[A124652(n+1), A001222(#)]`
-/

namespace A372284.P5052383519253043565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124652 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001222 (f1 j).toNat = 1) n)

end

end A372284.P5052383519253043565

/-! ## A372284.P10516001760561032841

`filter[A124652(n+1), A010051(#)]`
-/

namespace A372284.P10516001760561032841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124652 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A372284.P10516001760561032841

/-! ## A372284.P11696373918440676705

`filter[A124652(n+2), A080339(#)]`
-/

namespace A372284.P11696373918440676705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124652 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A372284.P11696373918440676705

/-!
# A372285: Array read by upward antidiagonals: A(n,k) is the number of terms of A086893 in the interval [b(n, k), b(n+1, k)], n,k >= 1, where b = A372282.

The programs for A372285, there is no canonical definition to state claims against.
-/

/-! ## A372285.P9094319299099090237

`xor(A002487(2^(n+1)), A372355(n+1))`
-/

namespace A372285.P9094319299099090237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A002487 (2 ^ (n + 1))) (A372355 (n + 1))

end

end A372285.P9094319299099090237

/-! ## A372285.P18071544130618230275

`xor(A291448(A185064(n+1)), A372355(n+1))`
-/

namespace A372285.P18071544130618230275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A291448 (A185064 (n + 1)).toNat) (A372355 (n + 1))

end

end A372285.P18071544130618230275

/-! ## A372285.P12630920085822144647

`xor(1, A372356(n+1)+A036580(A172132(n+1)))`
-/

namespace A372285.P12630920085822144647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A372356 (n + 1) + A036580 (A172132 (n + 1)).toNat)

end

end A372285.P12630920085822144647

/-!
# A372287: Array read by upward antidiagonals: A(n, k) = A371092(A372283(n, k)), n,k >= 1.

The programs for A372287, there is no canonical definition to state claims against.
-/

/-! ## A372287.P11460556400858482675

`A371092(A372283(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A372287.P11460556400858482675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371092 (A372283 (n + 1)).toNat

end

end A372287.P11460556400858482675

/-! ## A372287.P11957541667465596183

`A371092(A372283(C(col(n)+1+row(n)-col(n)+1-1, 2)+col(n)+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A372287.P11957541667465596183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371092 (A372283 (Nat.choose ((SequenceMachineLib.triCol n + 1 : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) - 1).toNat 2 + (SequenceMachineLib.triCol n + 1))).toNat

end

end A372287.P11957541667465596183

/-! ## A372287.P8153933200203538034

`A371092(A372283(C(row(n)-col(n)+1+col(n)+1-1, 2)+col(n)+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A372287.P8153933200203538034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371092 (A372283 (Nat.choose ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1 + (SequenceMachineLib.triCol n + 1 : ℤ) - 1).toNat 2 + (SequenceMachineLib.triCol n + 1))).toNat

end

end A372287.P8153933200203538034

/-! ## A372287.P13926228956997404022

`A103748(A046534(n+4)*A343088(n))`
-/

namespace A372287.P13926228956997404022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103748 (A046534 (n + 4) * A343088 n).toNat

end

end A372287.P13926228956997404022

/-! ## A372287.P49510981199395235

`gcd(A171871(n)!, A276862(n+1))`
-/

namespace A372287.P49510981199395235
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Nat.factorial (A171871 n).toNat : ℤ) (A276862 (n + 1))

end

end A372287.P49510981199395235

/-!
# A372288: Array read by upward antidiagonals: A(n, k) = A265745(A372282(n, k)), n,k >= 1, where A265745(n) is the sum of digits in "Jacobsthal greedy base".

The programs for A372288, there is no canonical definition to state claims against.
-/

/-! ## A372288.P6647948205863716594

`A023152(A340811(n))%4`
-/

namespace A372288.P6647948205863716594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A023152 (A340811 n).toNat) 4

end

end A372288.P6647948205863716594

/-! ## A372288.P3836841604347942672

`gcd(A176588(n+1), A233543(n))`
-/

namespace A372288.P3836841604347942672
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A176588 (n + 1)) (A233543 n)

end

end A372288.P3836841604347942672

/-!
# A372290: Numbers that occur in the odd bisection of A371094.

The programs for A372290, there is no canonical definition to state claims against.
-/

/-! ## A372290.P11013359264453125757

`∪[A372291(1+n), A372292(n+1)]`
-/

namespace A372290.P11013359264453125757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372291 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372292 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A372290.P11013359264453125757

/-!
# A372291: Numbers that occur exactly once in the odd bisection of A371094.

The programs for A372291, there is no canonical definition to state claims against.
-/

/-! ## A372291.P11502838508833531557

`A372351(A047407(n+2))`
-/

namespace A372291.P11502838508833531557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372351 (A047407 (n + 2)).toNat

end

end A372291.P11502838508833531557

/-! ## A372291.P6967675205044456678

`filter[A372351(2*(n+1)), A169672(#)]`
-/

namespace A372291.P6967675205044456678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372351 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A169672 (f1 j).toNat = 1) n)

end

end A372291.P6967675205044456678

/-! ## A372291.P15947779420966620253

`filter[A371094(2*n+1), A169672(#)]`
-/

namespace A372291.P15947779420966620253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371094 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A169672 (f1 j).toNat = 1) n)

end

end A372291.P15947779420966620253

/-! ## A372291.P6828282879502246262

`eq[2, dr(A372289(A016777(n)))]`
-/

namespace A372291.P6828282879502246262
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A372289 (A016777 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A372291.P6828282879502246262

/-!
# A372292: Numbers that occur more than once in the odd bisection of A371094.

The programs for A372292, there is no canonical definition to state claims against.
-/

/-! ## A372292.P2603637418266799644

`∑[A220287(A389265(2*(n+2)))]-10`
-/

namespace A372292.P2603637418266799644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220287 (A389265 (2 * (n + 2))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 10

end

end A372292.P2603637418266799644

/-!
# A372293: Odd numbers that do not occur in the odd bisection of A371094.

The programs for A372293, the canonical program `A372293.P3034165680497081893` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372293 has offset 1).

The definition of A372293 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A372293.P85492090735613595

`lt[A010155(n), A260385(A308551(n+1))]`
-/

namespace A372293.P85492090735613595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010155 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260385 (A308551 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A372293.P85492090735613595

namespace A372293

/-- `lt[A010155(n), A260385(A308551(n+1))]` -/
def P85492090735613595.Spec : Prop :=
  ∀ n, (P85492090735613595.a n : ℤ) = A372293 (n + 1)

end A372293

/-! ## A372293.P13432571520065601054

`∑[C(A001511(A044338(n+1)), 2)]+n`
-/

namespace A372293.P13432571520065601054
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A001511 (A044338 (n + 1)).toNat).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A372293.P13432571520065601054

namespace A372293

/-- `∑[C(A001511(A044338(n+1)), 2)]+n` -/
def P13432571520065601054.Spec : Prop :=
  ∀ n, (P13432571520065601054.a n : ℤ) = A372293 (n + 1)

end A372293

/-! ## A372293.P3034165680497081893

`∑[A053610(11^val(n+1, 11)+n²)]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A372293

/-- `∑[A053610(11^val(n+1, 11)+n²)]` -/
def P3034165680497081893.Spec : Prop :=
  ∀ n, P3034165680497081893.a n = A372293 (n + 1)

theorem P3034165680497081893.correct : P3034165680497081893.Spec := by
  intro n
  simp only [A372293, Nat.add_sub_cancel]

end A372293

/-! ## A372293.P13947089668508194253

`A071797(∑[A043284(n+1)]²)`
-/

namespace A372293.P13947089668508194253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043284 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071797 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2).toNat

end

end A372293.P13947089668508194253

namespace A372293

/-- `A071797(∑[A043284(n+1)]²)` -/
def P13947089668508194253.Spec : Prop :=
  ∀ n, P13947089668508194253.a n = A372293 (n + 1)

end A372293

/-! ## A372293.P3094857263612145797

`∑[2^A083888(A068795(n+1))]-1`
-/

namespace A372293.P3094857263612145797
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A083888 (A068795 (n + 1)).toNat : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A372293.P3094857263612145797

namespace A372293

/-- `∑[2^A083888(A068795(n+1))]-1` -/
def P3094857263612145797.Spec : Prop :=
  ∀ n, P3094857263612145797.a n = (A372293 (n + 1) : ℚ)

end A372293

/-! ## A372293.P8206765494314853442

`A317439(lt[A347464(n+1), A051037(n+1)])`
-/

namespace A372293.P8206765494314853442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347464 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051037 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317439 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A372293.P8206765494314853442

namespace A372293

/-- `A317439(lt[A347464(n+1), A051037(n+1)])` -/
def P8206765494314853442.Spec : Prop :=
  ∀ n, P8206765494314853442.a n = A372293 (n + 1)

end A372293

/-! ## A372293.P9009930925698121520

`lt[A040904(A118002(n)), 2^val(n+1, 2)]`
-/

namespace A372293.P9009930925698121520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040904 (A118002 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.valuation (n + 1) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A372293.P9009930925698121520

namespace A372293

/-- `lt[A040904(A118002(n)), 2^val(n+1, 2)]` -/
def P9009930925698121520.Spec : Prop :=
  ∀ n, (P9009930925698121520.a n : ℤ) = A372293 (n + 1)

end A372293

/-! ## A372293.P11885801493484029677

`lt[A010155(A000290(n)), A308551(n+1)]`
-/

namespace A372293.P11885801493484029677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010155 (A000290 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308551 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A372293.P11885801493484029677

namespace A372293

/-- `lt[A010155(A000290(n)), A308551(n+1)]` -/
def P11885801493484029677.Spec : Prop :=
  ∀ n, (P11885801493484029677.a n : ℤ) = A372293 (n + 1)

end A372293

/-! ## A372293.P51100292364385064

`lt[A059126(n), A030446(A059126(3*n))]`
-/

namespace A372293.P51100292364385064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059126 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030446 (A059126 (3 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A372293.P51100292364385064

namespace A372293

/-- `lt[A059126(n), A030446(A059126(3*n))]` -/
def P51100292364385064.Spec : Prop :=
  ∀ n, (P51100292364385064.a n : ℤ) = A372293 (n + 1)

end A372293

/-!
# A372294: The smallest number k which, when written in base n, has a factorization k = f_1*f_2*...*f_r where f_i >= 1 and the digits of {k, f_1, f_2, ..., f_r} together contain the digits 0,1,...,(n-1) exactly once. Set a(n) = -1 if no such k exists.

The programs for A372294, there is no canonical definition to state claims against.
-/

/-! ## A372294.P678399890530037864

`A321964(A011782(n))-A322025(n+1)`
-/

namespace A372294.P678399890530037864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321964 (A011782 n).toNat - A322025 (n + 1)

end

end A372294.P678399890530037864

/-!
# A372295: Composite numbers k such that k's prime factors are distinct, the digits of k are in nonincreasing order while the digits of the concatenation of k's ascending order prime factors are in nondecreasing order.

The programs for A372295, there is no canonical definition to state claims against.
-/

/-! ## A372295.P14692068613714179442

`filter[A372308(n+1), A000190(#)]`
-/

namespace A372295.P14692068613714179442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372308 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000190 (f1 j).toNat = 1) n)

end

end A372295.P14692068613714179442

/-! ## A372295.P6999536731345930608

`filter[A372308(n+1), A008966(#)]`
-/

namespace A372295.P6999536731345930608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372308 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A372295.P6999536731345930608

/-! ## A372295.P13942855781993055051

`filter[A372308(n+1), A323154(#)]`
-/

namespace A372295.P13942855781993055051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372308 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323154 (f1 j).toNat = 1) n)

end

end A372295.P13942855781993055051

/-! ## A372295.P7763662444595418130

`filter[A372308(n+1), A354819(#)]`
-/

namespace A372295.P7763662444595418130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372308 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354819 (f1 j).toNat = 1) n)

end

end A372295.P7763662444595418130

/-! ## A372295.P10644220880921720585

`∩[A000469(n+1), A372308(n+1)]`
-/

namespace A372295.P10644220880921720585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000469 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372308 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372295.P10644220880921720585

/-!
# A372298: Primitive infinitary abundant numbers (definition 1): infinitary abundant numbers (A129656) whose all proper infinitary divisors are infinitary deficient numbers.

The programs for A372298, there is no canonical definition to state claims against.
-/

/-! ## A372298.P708349092913016170

`∩[A129656(n+1), A092214(n)]`
-/

namespace A372298.P708349092913016170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129656 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092214 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372298.P708349092913016170

/-! ## A372298.P14843095784160236689

`A043421(A331561(n+1)+A007092(n+4))`
-/

namespace A372298.P14843095784160236689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043421 (A331561 (n + 1) + A007092 (n + 4)).toNat

end

end A372298.P14843095784160236689

/-!
# A372299: Primitive infinitary abundant numbers (definition 2): infinitary abundant numbers (A129656) having no proper infinitary divisors that are infinitary abundant numbers.

The programs for A372299, there is no canonical definition to state claims against.
-/

/-! ## A372299.P8182726881460353966

`A129656(A044827(n+1)%A096818(n+5))`
-/

namespace A372299.P8182726881460353966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129656 (Int.tmod (A044827 (n + 1)) (A096818 (n + 5))).toNat

end

end A372299.P8182726881460353966

