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
import Seq.B000.C031
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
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
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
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
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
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
# A088901: Numbers n such that n*k(n) is an integer, where k(n) is sum of successive remainders when computing the Euclidean algorithm for (1, 1/sqrt(n)) as defined in A086378 (MuPAD program is given there).

The programs for A088901, there is no canonical definition to state claims against.
-/

/-! ## A088901.P1762434701897456048

`A086378(lt[A132269(n), A318848(3*n+4)])`
-/

namespace A088901.P1762434701897456048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132269 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318848 (3 * n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086378 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A088901.P1762434701897456048

/-! ## A088901.P8740478133271606861

`A088900(A008620(4*A062399(n)))`
-/

namespace A088901.P8740478133271606861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088900 (A008620 (4 * A062399 n).toNat).toNat

end

end A088901.P8740478133271606861

/-! ## A088901.P8607219284346337882

`A000005(A026532(comp[4*n]))`
-/

namespace A088901.P8607219284346337882
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A026532 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)).toNat

end

end A088901.P8607219284346337882

/-! ## A088901.P9508373548597504816

`floor(((A043543(A096322(n+1))+n+1)/2)²)`
-/

namespace A088901.P9508373548597504816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((A043543 (A096322 (n + 1)).toNat + (n + 1 : ℤ) : ℚ) / 2) ^ 2⌋

end

end A088901.P9508373548597504816

/-! ## A088901.P375192053734025997

`eq[A040228(n), A249163(n)]`
-/

namespace A088901.P375192053734025997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040228 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249163 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A088901.P375192053734025997

/-!
# A088902: Numbers n such that n = product (p_k)^(c_k) and set of its (c_k k's)'s is a self-conjugate partition, where p_k is k-th prime and c_k > 0.

The programs for A088902, there is no canonical definition to state claims against.
-/

/-! ## A088902.P16289885347107131453

`filter[A331170(n+1), A331168(#)]`
-/

namespace A088902.P16289885347107131453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331170 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A331168 (f1 j).toNat = 1) n)

end

end A088902.P16289885347107131453

/-! ## A088902.P1121653735960506749

`filter[A352489(n+1), A331168(#)]`
-/

namespace A088902.P1121653735960506749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352489 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A331168 (f1 j).toNat = 1) n)

end

end A088902.P1121653735960506749

/-! ## A088902.P17452570455288221812

`∩[A352488(n+1), A352489(n+1)]`
-/

namespace A088902.P17452570455288221812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352488 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352489 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088902.P17452570455288221812

/-! ## A088902.P18265081031601832269

`record[A280491(n+1)]`
-/

namespace A088902.P18265081031601832269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280491 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088902.P18265081031601832269

/-! ## A088902.P9274540873801771129

`lt[A280490(n+1), 2]+1`
-/

namespace A088902.P9274540873801771129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280490 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A088902.P9274540873801771129

/-!
# A088903: Primes P such that P and P+2 are twin primes and P = p(n)# + p(m) with p(n) < p(m) < p(n+1)^2, or 0 if no such prime P for n, p(n)# = n-th primorial, p(m)= m-th prime ( p(m), p(m+1) twin primes ).

The programs for A088903, there is no canonical definition to state claims against.
-/

/-! ## A088903.P94520910848311626

`A001359(lt[A329429(n+2), A029903(n)])`
-/

namespace A088903.P94520910848311626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329429 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029903 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A088903.P94520910848311626

/-! ## A088903.P7443922346401614253

`record[A242060(A205451(n+1)+1)]`
-/

namespace A088903.P7443922346401614253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242060 (A205451 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088903.P7443922346401614253

/-!
# A088904: Number of ways to write n = x^i + x^j with 1<x<=n and 0<=i<=j.

The programs for A088904, there is no canonical definition to state claims against.
-/

/-! ## A088904.P12829770229153770331

`A089309(A072856(n)%A045623(n))`
-/

namespace A088904.P12829770229153770331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089309 (Int.tmod (A072856 n) (A045623 n)).toNat

end

end A088904.P12829770229153770331

/-! ## A088904.P8596319034689914748

`A086010(A234590(n))+A001222(n+1)`
-/

namespace A088904.P8596319034689914748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086010 (A234590 n).toNat + A001222 (n + 1)

end

end A088904.P8596319034689914748

/-! ## A088904.P11015071396417192184

`A188014(A214831(n))+A091222(n+1)`
-/

namespace A088904.P11015071396417192184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188014 (A214831 n).toNat + A091222 (n + 1)

end

end A088904.P11015071396417192184

/-! ## A088904.P12540856551891567601

`A353351(n+1)+A131533(A242882(n+2))`
-/

namespace A088904.P12540856551891567601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353351 (n + 1) + A131533 (A242882 (n + 2)).toNat

end

end A088904.P12540856551891567601

/-! ## A088904.P18018674402106000249

`A083890(A022171(n+3))+A069157(n+1)`
-/

namespace A088904.P18018674402106000249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083890 (A022171 (n + 3)).toNat + A069157 (n + 1)

end

end A088904.P18018674402106000249

/-!
# A088905: Numbers m having exactly one representation m = x^i + x^j with 1<x<=m and 0<=i<=j.

The programs for A088905, the canonical program `A088905.P6975458775948714409` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A088905 has offset 1).

The definition of A088905 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9915 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A088905.P6975458775948714409

`record[A052410(A004277(n))+1]`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A088905

/-- `record[A052410(A004277(n))+1]` -/
def P6975458775948714409.Spec : Prop :=
  ∀ n, P6975458775948714409.a n = A088905 (n + 1)

theorem P6975458775948714409.correct : P6975458775948714409.Spec := by
  intro n
  simp only [A088905, Nat.add_sub_cancel]

end A088905

/-! ## A088905.P8009502158742662672

`record[A052410(A103517(n))+1]`
-/

namespace A088905.P8009502158742662672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052410 (A103517 n).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088905.P8009502158742662672

namespace A088905

/-- `record[A052410(A103517(n))+1]` -/
def P8009502158742662672.Spec : Prop :=
  ∀ n, P8009502158742662672.a n = A088905 (n + 1)

end A088905

/-! ## A088905.P5132912747396503086

`eq[1, A088904(1+n)]+1`
-/

namespace A088905.P5132912747396503086
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088904 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A088905.P5132912747396503086

namespace A088905

/-- `eq[1, A088904(1+n)]+1` -/
def P5132912747396503086.Spec : Prop :=
  ∀ n, (P5132912747396503086.a n : ℤ) = A088905 (n + 1)

end A088905

/-! ## A088905.P10935398871278127370

`record[(n+2)/A088904(n+2)]`
-/

namespace A088905.P10935398871278127370
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (A088904 (n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088905.P10935398871278127370

namespace A088905

/-- `record[(n+2)/A088904(n+2)]` -/
def P10935398871278127370.Spec : Prop :=
  ∀ n, P10935398871278127370.a n = (A088905 (n + 1) : ℚ)

end A088905

/-! ## A088905.P10431878212704059699

`record[and(A316782(1+n)%2, -n)%3*n+2]`
-/

namespace A088905.P10431878212704059699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.land (Int.tmod (A316782 (1 + n)) 2) (-(n : ℤ))) 3 * (n : ℤ) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088905.P10431878212704059699

namespace A088905

/-- `record[and(A316782(1+n)%2, -n)%3*n+2]` -/
def P10431878212704059699.Spec : Prop :=
  ∀ n, P10431878212704059699.a n = A088905 (n + 1)

end A088905

/-! ## A088905.P6032035982366027938

`record[A098178(n)+A052410(n+1)]`
-/

namespace A088905.P6032035982366027938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098178 n + A052410 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088905.P6032035982366027938

namespace A088905

/-- `record[A098178(n)+A052410(n+1)]` -/
def P6032035982366027938.Spec : Prop :=
  ∀ n, P6032035982366027938.a n = A088905 (n + 1)

end A088905

/-! ## A088905.P2326051837029255563

`eq[A000035(n), A052409(n+1)]+2`
-/

namespace A088905.P2326051837029255563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052409 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A088905.P2326051837029255563

namespace A088905

/-- `eq[A000035(n), A052409(n+1)]+2` -/
def P2326051837029255563.Spec : Prop :=
  ∀ n, (P2326051837029255563.a n : ℤ) = A088905 (n + 1)

end A088905

/-! ## A088905.P5420845566249230924

`record[A327501(2*(n+1))-A057428(n)]`
-/

namespace A088905.P5420845566249230924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327501 (2 * (n + 1)) - A057428 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088905.P5420845566249230924

namespace A088905

/-- `record[A327501(2*(n+1))-A057428(n)]` -/
def P5420845566249230924.Spec : Prop :=
  ∀ n, P5420845566249230924.a n = A088905 (n + 1)

end A088905

/-! ## A088905.P15754726756698600799

`eq[n+1, A052410(A022998(n)+1)]+2`
-/

namespace A088905.P15754726756698600799
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052410 (A022998 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A088905.P15754726756698600799

namespace A088905

/-- `eq[n+1, A052410(A022998(n)+1)]+2` -/
def P15754726756698600799.Spec : Prop :=
  ∀ n, (P15754726756698600799.a n : ℤ) = A088905 (n + 1)

end A088905

/-! ## A088905.P6353133143529389460

`eq[A065033(A052410(n+1)), A065033(n)]+2`
-/

namespace A088905.P6353133143529389460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A052410 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A088905.P6353133143529389460

namespace A088905

/-- `eq[A065033(A052410(n+1)), A065033(n)]+2` -/
def P6353133143529389460.Spec : Prop :=
  ∀ n, (P6353133143529389460.a n : ℤ) = A088905 (n + 1)

end A088905

/-! ## A088905.P9883465380217512486

`record[A263449(A052410(2*(n+1))+A036987(2*n))]`
-/

namespace A088905.P9883465380217512486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263449 (A052410 (2 * (n + 1)) + A036987 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088905.P9883465380217512486

namespace A088905

/-- `record[A263449(A052410(2*(n+1))+A036987(2*n))]` -/
def P9883465380217512486.Spec : Prop :=
  ∀ n, P9883465380217512486.a n = A088905 (n + 1)

end A088905

/-! ## A088905.P4098637343399932656

`eq[A081676(n+1), A081676(A261671(n))]+2`
-/

namespace A088905.P4098637343399932656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081676 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081676 (A261671 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A088905.P4098637343399932656

namespace A088905

/-- `eq[A081676(n+1), A081676(A261671(n))]+2` -/
def P4098637343399932656.Spec : Prop :=
  ∀ n, (P4098637343399932656.a n : ℤ) = A088905 (n + 1)

end A088905

/-! ## A088905.P3158667954151001657

`record[A233583(2*(n+1))/A253641(2*n)]`
-/

namespace A088905.P3158667954151001657
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A233583 (2 * (n + 1)) : ℚ) / (A253641 (2 * n) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088905.P3158667954151001657

namespace A088905

/-- `record[A233583(2*(n+1))/A253641(2*n)]` -/
def P3158667954151001657.Spec : Prop :=
  ∀ n, P3158667954151001657.a n = (A088905 (n + 1) : ℚ)

end A088905

/-!
# A088907: Least k such that mean(1,1/2,...,1/k) <= 1/n.

The programs for A088907, the canonical program `A088907.P9409769122679925002` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A088907 has offset 1).

The definition of A088907 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 133 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A088907.P9409769122679925002

`fp[A226763(n+1)-1]+1`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A088907

/-- `fp[A226763(n+1)-1]+1` -/
def P9409769122679925002.Spec : Prop :=
  ∀ n, (P9409769122679925002.a n : ℤ) = A088907 (n + 1)

theorem P9409769122679925002.correct : P9409769122679925002.Spec := by
  intro n
  simp only [A088907, Nat.add_sub_cancel]

end A088907

/-! ## A088907.P14621117686153841648

`floor(A181625(n+1)+acot(n))`
-/

namespace A088907.P14621117686153841648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A181625 (n + 1) : ℝ) + SequenceMachineLib.acot (n : ℝ)⌋

end

end A088907.P14621117686153841648

namespace A088907

/-- `floor(A181625(n+1)+acot(n))` -/
def P14621117686153841648.Spec : Prop :=
  ∀ n, P14621117686153841648.a n = A088907 (n + 1)

end A088907

/-! ## A088907.P7527558611703915543

`A181625(n%a(n-1)+1)` with `a(0)=2`
-/

namespace A088907.P7527558611703915543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A181625 (Int.tmod (n : ℤ) (a (n - 1)) + 1).toNat

end

end A088907.P7527558611703915543

namespace A088907

/-- `A181625(n%a(n-1)+1)` -/
def P7527558611703915543.Spec : Prop :=
  ∀ n, P7527558611703915543.a n = A088907 (n + 1)

end A088907

/-! ## A088907.P5125834274844725540

`A181440(A181625(1+n))`
-/

namespace A088907.P5125834274844725540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181440 (A181625 (1 + n)).toNat

end

end A088907.P5125834274844725540

namespace A088907

/-- `A181440(A181625(1+n))` -/
def P5125834274844725540.Spec : Prop :=
  ∀ n, P5125834274844725540.a n = A088907 (n + 1)

end A088907

/-! ## A088907.P6744244858283502137

`A233583(1+A181625(n+1))`
-/

namespace A088907.P6744244858283502137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (1 + A181625 (n + 1)).toNat

end

end A088907.P6744244858283502137

namespace A088907

/-- `A233583(1+A181625(n+1))` -/
def P6744244858283502137.Spec : Prop :=
  ∀ n, P6744244858283502137.a n = A088907 (n + 1)

end A088907

/-! ## A088907.P10167728575089647652

`A181625(n+1)+A000007(n)`
-/

namespace A088907.P10167728575089647652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181625 (n + 1) + A000007 n

end

end A088907.P10167728575089647652

namespace A088907

/-- `A181625(n+1)+A000007(n)` -/
def P10167728575089647652.Spec : Prop :=
  ∀ n, P10167728575089647652.a n = A088907 (n + 1)

end A088907

/-! ## A088907.P18198418137217131829

`A181625(n+1)+A088157(n)`
-/

namespace A088907.P18198418137217131829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181625 (n + 1) + A088157 n

end

end A088907.P18198418137217131829

namespace A088907

/-- `A181625(n+1)+A088157(n)` -/
def P18198418137217131829.Spec : Prop :=
  ∀ n, P18198418137217131829.a n = A088907 (n + 1)

end A088907

/-! ## A088907.P9215240641056580864

`A181625(n+1)+A112316(n)`
-/

namespace A088907.P9215240641056580864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181625 (n + 1) + A112316 n

end

end A088907.P9215240641056580864

namespace A088907

/-- `A181625(n+1)+A112316(n)` -/
def P9215240641056580864.Spec : Prop :=
  ∀ n, P9215240641056580864.a n = A088907 (n + 1)

end A088907

/-! ## A088907.P13585218030643938012

`A181625(n+1)+A151810(n)`
-/

namespace A088907.P13585218030643938012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181625 (n + 1) + A151810 n

end

end A088907.P13585218030643938012

namespace A088907

/-- `A181625(n+1)+A151810(n)` -/
def P13585218030643938012.Spec : Prop :=
  ∀ n, P13585218030643938012.a n = A088907 (n + 1)

end A088907

/-! ## A088907.P2263740555441555697

`A181625(n+1)+A151878(n)`
-/

namespace A088907.P2263740555441555697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181625 (n + 1) + A151878 n

end

end A088907.P2263740555441555697

namespace A088907

/-- `A181625(n+1)+A151878(n)` -/
def P2263740555441555697.Spec : Prop :=
  ∀ n, P2263740555441555697.a n = A088907 (n + 1)

end A088907

/-!
# A088908: Numbers expressible as sum or difference of the squares of two distinct primes.

The programs for A088908, there is no canonical definition to state claims against.
-/

/-! ## A088908.P10940007341452757907

`∪[A088909(1+n), A124865(n+1)]`
-/

namespace A088908.P10940007341452757907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088909 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124865 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A088908.P10940007341452757907

/-! ## A088908.P16396918796055180897

`∪[A088909(n+1), record[A168469(n+1)%(11*n+7)]]`
-/

namespace A088908.P16396918796055180897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088909 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A168469 (n + 1)) (11 * n + 7 : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A088908.P16396918796055180897

/-! ## A088908.P17799175926604320864

`eq[2, A088910(n)]`
-/

namespace A088908.P17799175926604320864
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088910 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A088908.P17799175926604320864

/-!
# A088909: Numbers expressible as the sum of squares of two distinct primes.

The programs for A088909, there is no canonical definition to state claims against.
-/

/-! ## A088909.P14033729439981696889

`∩[A045636(n+1), A225102(n+1)]`
-/

namespace A088909.P14033729439981696889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045636 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225102 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088909.P14033729439981696889

/-! ## A088909.P2525977646605259903

`∩[A045636(n+1), A298591(n+1)]`
-/

namespace A088909.P2525977646605259903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045636 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088909.P2525977646605259903

/-! ## A088909.P4184841731004340244

`filter[A088908(n+2), A353491(#)]`
-/

namespace A088909.P4184841731004340244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088908 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353491 (f1 j).toNat = 1) n)

end

end A088909.P4184841731004340244

/-! ## A088909.P15235371245222236818

`filter[A088908(n+2), A359374(#)]`
-/

namespace A088909.P15235371245222236818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088908 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359374 (f1 j).toNat = 1) n)

end

end A088909.P15235371245222236818

/-! ## A088909.P10540685720664996461

`∩[A045636(n+1), A088908(n+1)]`
-/

namespace A088909.P10540685720664996461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045636 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088908 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088909.P10540685720664996461

/-!
# A088911: Period 6: repeat [1, 1, 1, 0, 0, 0].

The programs for A088911, the canonical program `A088911.P5296968836107637035` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A088911 has offset 0).

The definition of A088911 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A088911.P5296968836107637035

`floor((n+3)%6/3)`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A088911

/-- `floor((n+3)%6/3)` -/
def P5296968836107637035.Spec : Prop :=
  ∀ n, P5296968836107637035.a n = A088911 n

theorem P5296968836107637035.correct : P5296968836107637035.Spec := by
  intro n
  simp only [A088911]

end A088911

/-!
# A088912: a(n) = smallest m such that sigma(m) = (n+1/2)*m.

The programs for A088912, there is no canonical definition to state claims against.
-/

/-! ## A088912.P15620784379136225145

`A317681(2*n+3)`
-/

namespace A088912.P15620784379136225145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317681 (2 * n + 3)

end

end A088912.P15620784379136225145

/-!
# A088913: a(n) = (Lucas(2n) + Lucas(2n+1)*phi)/kappa(phi/Fibonacci(4n)) where kappa(x) is the sum of successive remainders in computing the Euclidean algorithm for (1,x).

The programs for A088913, there is no canonical definition to state claims against.
-/

/-! ## A088913.P6624697030066056431

`A000032(6*(n+1))-A000032(2*(n+1))`
-/

namespace A088913.P6624697030066056431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (6 * (n + 1)) - A000032 (2 * (n + 1))

end

end A088913.P6624697030066056431

/-! ## A088913.P9122293385517419971

`3*A273622(2*(n+1))`
-/

namespace A088913.P9122293385517419971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A273622 (2 * (n + 1))

end

end A088913.P9122293385517419971

/-! ## A088913.P16105264354759264726

`∑[A106729(n)]*A033888(n+1)`
-/

namespace A088913.P16105264354759264726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106729 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A033888 (n + 1)

end

end A088913.P16105264354759264726

/-! ## A088913.P2150720311245223972

`A087215(n+1)-A005248(n+1)`
-/

namespace A088913.P2150720311245223972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087215 (n + 1) - A005248 (n + 1)

end

end A088913.P2150720311245223972

/-! ## A088913.P6760576879818683972

`A200408(3*n+2)-A200408(n)`
-/

namespace A088913.P6760576879818683972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200408 (3 * n + 2) - A200408 n

end

end A088913.P6760576879818683972

/-!
# A088914: a(n) = (Fibonacci(2n+1) + Fibonacci(2n+2)*phi)/kappa(phi/Fibonacci(4n+2)) where kappa(x) is the sum of successive remainders by computing the Euclidean algorithm for (1,x).

The programs for A088914, there is no canonical definition to state claims against.
-/

/-! ## A088914.P13429349081081090117

`A273623(Δ[n²])`
-/

namespace A088914.P13429349081081090117
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273623 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A088914.P13429349081081090117

/-! ## A088914.P5040075468897717827

`record[A273623((n+1)/2^val(n+1, 2))]`
-/

namespace A088914.P5040075468897717827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273623 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088914.P5040075468897717827

/-! ## A088914.P6630200863657729076

`A193922(A033573(n))`
-/

namespace A088914.P6630200863657729076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193922 (A033573 n).toNat

end

end A088914.P6630200863657729076

/-! ## A088914.P8967233850802840728

`A205371(A064225(n))`
-/

namespace A088914.P8967233850802840728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205371 (A064225 n).toNat

end

end A088914.P8967233850802840728

/-! ## A088914.P13875711032483323371

`A076684(n)-A027941(n)`
-/

namespace A088914.P13875711032483323371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076684 n - A027941 n

end

end A088914.P13875711032483323371

/-!
# A088915: Nonnegative numbers of the form mn(m+n) with integers m,n.

The programs for A088915, there is no canonical definition to state claims against.
-/

/-! ## A088915.P1369147763558027712

`∪[A255265(n+1), A002378(n)]`
-/

namespace A088915.P1369147763558027712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255265 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A088915.P1369147763558027712

/-! ## A088915.P12939716052695593077

`record[char[A121741(n+1)]*A004277(n)]`
-/

namespace A088915.P12939716052695593077
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121741 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A004277 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088915.P12939716052695593077

/-! ## A088915.P7305927977410716646

`record[char[A121741(n+1)]*A005843(n)]`
-/

namespace A088915.P7305927977410716646
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121741 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A005843 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088915.P7305927977410716646

/-! ## A088915.P15281990114647050217

`record[n*(char[A107985(n)]+1)]`
-/

namespace A088915.P15281990114647050217
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107985 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * ((if ∃ j, f2 j = (n : ℤ) then 1 else 0) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088915.P15281990114647050217

/-! ## A088915.P11027817654564519067

`record[char[A107985(n)]*A004277(n)]`
-/

namespace A088915.P11027817654564519067
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107985 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A004277 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088915.P11027817654564519067

/-!
# A088917: Central Delannoy numbers (mod 3); Characteristic function for Cantor set.

The programs for A088917, the canonical program `A088917.P10709094076665346594` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A088917 has offset 0).

The definition of A088917 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A088917.P13656046924811949414

`1-A316829(n)`
-/

namespace A088917.P13656046924811949414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A316829 n

end

end A088917.P13656046924811949414

namespace A088917

/-- `1-A316829(n)` -/
def P13656046924811949414.Spec : Prop :=
  ∀ n, P13656046924811949414.a n = A088917 n

/-- Found by the tactic `unfold_references`. -/
theorem P13656046924811949414.correct : P13656046924811949414.Spec := by
  intro n
  simp only [A088917, Nat.add_sub_cancel, A088917.P13656046924811949414.a, A088917.P10709094076665346594.a, A001850, A001850.P16464216364385880455.f1, A001850.P16464216364385880455.a, A316829, A316829.P17960446126874706026.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A088917

/-! ## A088917.P8070165743781106889

`2-A105220(n)`
-/

namespace A088917.P8070165743781106889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A105220 n

end

end A088917.P8070165743781106889

namespace A088917

/-- `2-A105220(n)` -/
def P8070165743781106889.Spec : Prop :=
  ∀ n, P8070165743781106889.a n = A088917 n

/-- Found by the tactic `unfold_references`. -/
theorem P8070165743781106889.correct : P8070165743781106889.Spec := by
  intro n
  simp only [A088917, Nat.add_sub_cancel, A088917.P8070165743781106889.a, A088917.P10709094076665346594.a, A001850, A001850.P16464216364385880455.f1, A001850.P16464216364385880455.a, A105220, A105220.P13322071171121659733.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A088917

/-! ## A088917.P10709094076665346594

`A001850(n)-3*floor(A001850(n)/3)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A088917

/-- `A001850(n)-3*floor(A001850(n)/3)` -/
def P10709094076665346594.Spec : Prop :=
  ∀ n, P10709094076665346594.a n = A088917 n

theorem P10709094076665346594.correct : P10709094076665346594.Spec := by
  intro n
  simp only [A088917]

end A088917

/-! ## A088917.P18337337020809870405

`and(1+n, a(floor(n/3)))` with `a(0)=1`
-/

namespace A088917.P18337337020809870405
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.land (1 + n) (a ⌊(n : ℚ) / 3⌋.toNat)

end

end A088917.P18337337020809870405

namespace A088917

/-- `and(1+n, a(floor(n/3)))` -/
def P18337337020809870405.Spec : Prop :=
  ∀ n, (P18337337020809870405.a n : ℤ) = A088917 n

end A088917

/-! ## A088917.P12316729804410106164

`and(a(floor(n/3)), n-1)` with `a(0)=1`
-/

namespace A088917.P12316729804410106164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.land (a ⌊(n : ℚ) / 3⌋.toNat) ((n : ℤ) - 1)

end

end A088917.P12316729804410106164

namespace A088917

/-- `and(a(floor(n/3)), n-1)` -/
def P12316729804410106164.Spec : Prop :=
  ∀ n, P12316729804410106164.a n = A088917 n

end A088917

/-! ## A088917.P6269494791241042921

`a(floor(n/3))%gcd(2, n)` with `a(0)=1`
-/

namespace A088917.P6269494791241042921
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a ⌊(n : ℚ) / 3⌋.toNat % Nat.gcd 2 n

end

end A088917.P6269494791241042921

namespace A088917

/-- `a(floor(n/3))%gcd(2, n)` -/
def P6269494791241042921.Spec : Prop :=
  ∀ n, (P6269494791241042921.a n : ℤ) = A088917 n

end A088917

/-! ## A088917.P8384047786365132660

`or(n, a(floor(n/3)))-n` with `a(0)=1`
-/

namespace A088917.P8384047786365132660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (n : ℤ) (a ⌊(n : ℚ) / 3⌋.toNat) - (n : ℤ)

end

end A088917.P8384047786365132660

namespace A088917

/-- `or(n, a(floor(n/3)))-n` -/
def P8384047786365132660.Spec : Prop :=
  ∀ n, P8384047786365132660.a n = A088917 n

end A088917

/-! ## A088917.P9057006622325463401

`(n-1)%(a(floor(n/3))+1)` with `a(0)=1`
-/

namespace A088917.P9057006622325463401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.tmod ((n : ℤ) - 1) (a ⌊(n : ℚ) / 3⌋.toNat + 1)

end

end A088917.P9057006622325463401

namespace A088917

/-- `(n-1)%(a(floor(n/3))+1)` -/
def P9057006622325463401.Spec : Prop :=
  ∀ n, P9057006622325463401.a n = A088917 n

end A088917

/-! ## A088917.P13078089846730398354

`((n+1)*a(floor(n/3)))%2` with `a(0)=1`
-/

namespace A088917.P13078089846730398354
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1) * a ⌊(n : ℚ) / 3⌋.toNat % 2

end

end A088917.P13078089846730398354

namespace A088917

/-- `((n+1)*a(floor(n/3)))%2` -/
def P13078089846730398354.Spec : Prop :=
  ∀ n, (P13078089846730398354.a n : ℤ) = A088917 n

end A088917

/-! ## A088917.P3675572469177054964

`a(floor(n/(3-a(n-1))))` with `a(0)=1, a(1)=0`
-/

namespace A088917.P3675572469177054964
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n a =>
  a ⌊(n : ℚ) / (3 - (a (n - 1) : ℤ) : ℚ)⌋.toNat

end

end A088917.P3675572469177054964

namespace A088917

/-- `a(floor(n/(3-a(n-1))))` -/
def P3675572469177054964.Spec : Prop :=
  ∀ n, (P3675572469177054964.a n : ℤ) = A088917 n

end A088917

/-! ## A088917.P6384564778134810979

`val(lcm(4, n+1)/4, a(floor(n/3))+n)` with `a(0)=1`
-/

namespace A088917.P6384564778134810979
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.valuation (SequenceMachineLib.roundAway ((Nat.lcm 4 (n + 1) : ℚ) / 4)).toNat (a ⌊(n : ℚ) / 3⌋.toNat + n)

end

end A088917.P6384564778134810979

namespace A088917

/-- `val(lcm(4, n+1)/4, a(floor(n/3))+n)` -/
def P6384564778134810979.Spec : Prop :=
  ∀ n, (P6384564778134810979.a n : ℤ) = A088917 n

end A088917

/-! ## A088917.P6261103215343258867

`val((n+1)/2^val(n+1, 2), a(floor(n/3))+n)` with `a(0)=1`
-/

namespace A088917.P6261103215343258867
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.valuation (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))).toNat (a ⌊(n : ℚ) / 3⌋.toNat + n)

end

end A088917.P6261103215343258867

namespace A088917

/-- `val((n+1)/2^val(n+1, 2), a(floor(n/3))+n)` -/
def P6261103215343258867.Spec : Prop :=
  ∀ n, (P6261103215343258867.a n : ℤ) = A088917 n

end A088917

/-! ## A088917.P1917210030514998833

`char[A167878(n)]`
-/

namespace A088917.P1917210030514998833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167878 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A088917.P1917210030514998833

namespace A088917

/-- `char[A167878(n)]` -/
def P1917210030514998833.Spec : Prop :=
  ∀ n, (P1917210030514998833.a n : ℤ) = A088917 n

end A088917

/-! ## A088917.P2472237972070071170

`char[A300222(n)]`
-/

namespace A088917.P2472237972070071170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300222 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A088917.P2472237972070071170

namespace A088917

/-- `char[A300222(n)]` -/
def P2472237972070071170.Spec : Prop :=
  ∀ n, (P2472237972070071170.a n : ℤ) = A088917 n

end A088917

/-! ## A088917.P17856700722669004152

`A006047(n)%2`
-/

namespace A088917.P17856700722669004152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006047 n) 2

end

end A088917.P17856700722669004152

namespace A088917

/-- `A006047(n)%2` -/
def P17856700722669004152.Spec : Prop :=
  ∀ n, P17856700722669004152.a n = A088917 n

end A088917

/-! ## A088917.P8159404418538902511

`A117980(n)%2`
-/

namespace A088917.P8159404418538902511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A117980 n) 2

end

end A088917.P8159404418538902511

namespace A088917

/-- `A117980(n)%2` -/
def P8159404418538902511.Spec : Prop :=
  ∀ n, P8159404418538902511.a n = A088917 n

end A088917

/-! ## A088917.P7675348115780927319

`A120880(n)%2`
-/

namespace A088917.P7675348115780927319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A120880 n) 2

end

end A088917.P7675348115780927319

namespace A088917

/-- `A120880(n)%2` -/
def P7675348115780927319.Spec : Prop :=
  ∀ n, P7675348115780927319.a n = A088917 n

end A088917

/-! ## A088917.P14931130885243015392

`A290091(n)%2`
-/

namespace A088917.P14931130885243015392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A290091 n) 2

end

end A088917.P14931130885243015392

namespace A088917

/-- `A290091(n)%2` -/
def P14931130885243015392.Spec : Prop :=
  ∀ n, P14931130885243015392.a n = A088917 n

end A088917

/-! ## A088917.P15822871999382204730

`A382724(n)%2`
-/

namespace A088917.P15822871999382204730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A382724 n) 2

end

end A088917.P15822871999382204730

namespace A088917

/-- `A382724(n)%2` -/
def P15822871999382204730.Spec : Prop :=
  ∀ n, P15822871999382204730.a n = A088917 n

end A088917

/-!
# A088918: Number of representations of n as sum of two squares of distinct primes.

The programs for A088918, the canonical program `A088918.P13892330051359016113` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A088918 has offset 1).

The definition of A088918 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 102 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A088918.P13892330051359016113

`C(A279372(1+n), 2)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A088918

/-- `C(A279372(1+n), 2)` -/
def P13892330051359016113.Spec : Prop :=
  ∀ n, (P13892330051359016113.a n : ℤ) = A088918 (n + 1)

theorem P13892330051359016113.correct : P13892330051359016113.Spec := by
  intro n
  simp only [A088918, Nat.add_sub_cancel]

end A088918

/-! ## A088918.P9236057039534679612

`Δ[fp[A088909(n+1)]]`
-/

namespace A088918.P9236057039534679612
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088909 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A088918.P9236057039534679612

namespace A088918

/-- `Δ[fp[A088909(n+1)]]` -/
def P9236057039534679612.Spec : Prop :=
  ∀ n, P9236057039534679612.a n = A088918 (n + 1)

end A088918

/-! ## A088918.P5969881238960254151

`char[A088909(1+n)-1]`
-/

namespace A088918.P5969881238960254151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088909 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A088918.P5969881238960254151

namespace A088918

/-- `char[A088909(1+n)-1]` -/
def P5969881238960254151.Spec : Prop :=
  ∀ n, (P5969881238960254151.a n : ℤ) = A088918 (n + 1)

end A088918

/-! ## A088918.P7049263576099569584

`A045698(C(∏{p}[1+n, #], n))`
-/

namespace A088918.P7049263576099569584
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045698 (Nat.choose (∏ p ∈ Nat.primeFactors (f1 n), p) n)

end

end A088918.P7049263576099569584

namespace A088918

/-- `A045698(C(∏{p}[1+n, #], n))` -/
def P7049263576099569584.Spec : Prop :=
  ∀ n, P7049263576099569584.a n = A088918 (n + 1)

end A088918

/-! ## A088918.P8893820185750034181

`C(val(A281477(n+1)+2, 2), 2)`
-/

namespace A088918.P8893820185750034181
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.valuation (A281477 (n + 1) + 2).toNat 2) 2

end

end A088918.P8893820185750034181

namespace A088918

/-- `C(val(A281477(n+1)+2, 2), 2)` -/
def P8893820185750034181.Spec : Prop :=
  ∀ n, (P8893820185750034181.a n : ℤ) = A088918 (n + 1)

end A088918

/-! ## A088918.P9358015606655043924

`and(∑[n+1], A045698(∏{p}[n+1, #]))`
-/

namespace A088918.P9358015606655043924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (A045698 (∏ p ∈ Nat.primeFactors (f2 n), p))

end

end A088918.P9358015606655043924

namespace A088918

/-- `and(∑[n+1], A045698(∏{p}[n+1, #]))` -/
def P9358015606655043924.Spec : Prop :=
  ∀ n, P9358015606655043924.a n = A088918 (n + 1)

end A088918

/-! ## A088918.P4966504198984906444

`A281441(A281477(n+1)!)`
-/

namespace A088918.P4966504198984906444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281441 (Nat.factorial (A281477 (n + 1)).toNat)

end

end A088918.P4966504198984906444

namespace A088918

/-- `A281441(A281477(n+1)!)` -/
def P4966504198984906444.Spec : Prop :=
  ∀ n, P4966504198984906444.a n = A088918 (n + 1)

end A088918

/-! ## A088918.P8012490263220413287

`A281442(A281477(n+1)!)`
-/

namespace A088918.P8012490263220413287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281442 (Nat.factorial (A281477 (n + 1)).toNat)

end

end A088918.P8012490263220413287

namespace A088918

/-- `A281442(A281477(n+1)!)` -/
def P8012490263220413287.Spec : Prop :=
  ∀ n, P8012490263220413287.a n = A088918 (n + 1)

end A088918

/-! ## A088918.P14488199988326085542

`A281458(A281477(n+1)!)`
-/

namespace A088918.P14488199988326085542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281458 (Nat.factorial (A281477 (n + 1)).toNat)

end

end A088918.P14488199988326085542

namespace A088918

/-- `A281458(A281477(n+1)!)` -/
def P14488199988326085542.Spec : Prop :=
  ∀ n, P14488199988326085542.a n = A088918 (n + 1)

end A088918

/-! ## A088918.P15465679739892740138

`A056170(A281477(n+1)+2)`
-/

namespace A088918.P15465679739892740138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056170 (A281477 (n + 1) + 2).toNat

end

end A088918.P15465679739892740138

namespace A088918

/-- `A056170(A281477(n+1)+2)` -/
def P15465679739892740138.Spec : Prop :=
  ∀ n, P15465679739892740138.a n = A088918 (n + 1)

end A088918

/-! ## A088918.P8493622763832117006

`A090677(A281477(n+1)+2)`
-/

namespace A088918.P8493622763832117006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090677 (A281477 (n + 1) + 2).toNat

end

end A088918.P8493622763832117006

namespace A088918

/-- `A090677(A281477(n+1)+2)` -/
def P8493622763832117006.Spec : Prop :=
  ∀ n, P8493622763832117006.a n = A088918 (n + 1)

end A088918

/-! ## A088918.P1174180623676814548

`A111900(A281477(n+1)+2)`
-/

namespace A088918.P1174180623676814548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111900 (A281477 (n + 1) + 2).toNat

end

end A088918.P1174180623676814548

namespace A088918

/-- `A111900(A281477(n+1)+2)` -/
def P1174180623676814548.Spec : Prop :=
  ∀ n, P1174180623676814548.a n = A088918 (n + 1)

end A088918

/-! ## A088918.P6283714003122562812

`A280126(A281477(n+1)+2)`
-/

namespace A088918.P6283714003122562812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280126 (A281477 (n + 1) + 2).toNat

end

end A088918.P6283714003122562812

namespace A088918

/-- `A280126(A281477(n+1)+2)` -/
def P6283714003122562812.Spec : Prop :=
  ∀ n, P6283714003122562812.a n = A088918 (n + 1)

end A088918

/-! ## A088918.P7825632481601716641

`A281449(A281477(n+1)+2)`
-/

namespace A088918.P7825632481601716641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281449 (A281477 (n + 1) + 2).toNat

end

end A088918.P7825632481601716641

namespace A088918

/-- `A281449(A281477(n+1)+2)` -/
def P7825632481601716641.Spec : Prop :=
  ∀ n, P7825632481601716641.a n = A088918 (n + 1)

end A088918

/-! ## A088918.P7882877823197623278

`A281477(A281477(n+1)+2)`
-/

namespace A088918.P7882877823197623278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281477 (A281477 (n + 1) + 2).toNat

end

end A088918.P7882877823197623278

namespace A088918

/-- `A281477(A281477(n+1)+2)` -/
def P7882877823197623278.Spec : Prop :=
  ∀ n, P7882877823197623278.a n = A088918 (n + 1)

end A088918

/-! ## A088918.P17107518099602012644

`and(A008683(n+1), A045698(n+1))`
-/

namespace A088918.P17107518099602012644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008683 (n + 1)) (A045698 (n + 1))

end

end A088918.P17107518099602012644

namespace A088918

/-- `and(A008683(n+1), A045698(n+1))` -/
def P17107518099602012644.Spec : Prop :=
  ∀ n, P17107518099602012644.a n = A088918 (n + 1)

end A088918

/-! ## A088918.P6420282027874578319

`A063725(A045698(n+1)*A063725(n+1))`
-/

namespace A088918.P6420282027874578319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063725 (A045698 (n + 1) * A063725 (n + 1)).toNat

end

end A088918.P6420282027874578319

namespace A088918

/-- `A063725(A045698(n+1)*A063725(n+1))` -/
def P6420282027874578319.Spec : Prop :=
  ∀ n, P6420282027874578319.a n = A088918 (n + 1)

end A088918

/-!
# A088920: Solutions k to the Diophantine equation k = 2n^2 = m^2+1.

The programs for A088920, the canonical program `A088920.P16067457234179984497` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A088920 has offset 1).

The definition of A088920 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A088920.P16067457234179984497

`ogf((2-20x+2x^2)/(1-35x+35x^2-x^3))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A088920

/-- `ogf((2-20x+2x^2)/(1-35x+35x^2-x^3))` -/
def P16067457234179984497.Spec : Prop :=
  ∀ n, P16067457234179984497.a n = A088920 (n + 1)

theorem P16067457234179984497.correct : P16067457234179984497.Spec := by
  intro n
  simp only [A088920, Nat.add_sub_cancel]

end A088920

/-! ## A088920.P671955816711622754

`ceil(∑[((sqrt(2)+1)^n)²])²+1`
-/

namespace A088920.P671955816711622754
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((Real.sqrt (2 : ℝ) + 1) ^ n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉ ^ 2 + 1

end

end A088920.P671955816711622754

namespace A088920

/-- `ceil(∑[((sqrt(2)+1)^n)²])²+1` -/
def P671955816711622754.Spec : Prop :=
  ∀ n, P671955816711622754.a n = A088920 (n + 1)

end A088920

/-! ## A088920.P14363177665231526115

`2*record[-floor((sqrt(2)+1)*a(n-1))]²` with `a(0)=1`
-/

namespace A088920.P14363177665231526115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  -⌊(Real.sqrt (2 : ℝ) + 1) * (f1 (n - 1) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2

end

end A088920.P14363177665231526115

namespace A088920

/-- `2*record[-floor((sqrt(2)+1)*a(n-1))]²` -/
def P14363177665231526115.Spec : Prop :=
  ∀ n, P14363177665231526115.a n = A088920 (n + 1)

end A088920

/-! ## A088920.P13315537602536959440

`2*∑{#}[n, 4^#*C(n+#, 2*#)]²`
-/

namespace A088920.P13315537602536959440
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ k ∈ Finset.range (f1 n + 1), 4 ^ k * Nat.choose (n + k) (2 * k)) ^ 2

end

end A088920.P13315537602536959440

namespace A088920

/-- `2*∑{#}[n, 4^#*C(n+#, 2*#)]²` -/
def P13315537602536959440.Spec : Prop :=
  ∀ n, (P13315537602536959440.a n : ℤ) = A088920 (n + 1)

end A088920

/-! ## A088920.P11366038326537548363

`2*∑{#}[n, C(n, #)*3^(n-#)*2^#*2^floor(#/2)]²`
-/

namespace A088920.P11366038326537548363
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℚ) * (3 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (2 ^ k : ℚ) * (2 : ℚ) ^ (⌊(k : ℚ) / 2⌋ : ℤ)) ^ 2

end

end A088920.P11366038326537548363

namespace A088920

/-- `2*∑{#}[n, C(n, #)*3^(n-#)*2^#*2^floor(#/2)]²` -/
def P11366038326537548363.Spec : Prop :=
  ∀ n, P11366038326537548363.a n = (A088920 (n + 1) : ℚ)

end A088920

/-! ## A088920.P17951440973078323652

`xor(3, ∑{#}[n, C(n, #)*3^(n-#)*2^#*2^ceil(#/2)]²)`
-/

namespace A088920.P17951440973078323652
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (SequenceMachineLib.roundAway ((∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℚ) * (3 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (2 ^ k : ℚ) * (2 : ℚ) ^ (⌈(k : ℚ) / 2⌉ : ℤ)) ^ 2))

end

end A088920.P17951440973078323652

namespace A088920

/-- `xor(3, ∑{#}[n, C(n, #)*3^(n-#)*2^#*2^ceil(#/2)]²)` -/
def P17951440973078323652.Spec : Prop :=
  ∀ n, P17951440973078323652.a n = A088920 (n + 1)

end A088920

/-! ## A088920.P9207527823703289927

`2*A008844(n)`
-/

namespace A088920.P9207527823703289927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008844 n

end

end A088920.P9207527823703289927

namespace A088920

/-- `2*A008844(n)` -/
def P9207527823703289927.Spec : Prop :=
  ∀ n, P9207527823703289927.a n = A088920 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9207527823703289927.correct : P9207527823703289927.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A088920] [A088920.P9207527823703289927.a, A088920.P16067457234179984497.a] [A008844, A008844.P17120387419384741438.a]

end A088920

/-! ## A088920.P3642321712310910929

`xor(3, A008843(n))`
-/

namespace A088920.P3642321712310910929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (A008843 n)

end

end A088920.P3642321712310910929

namespace A088920

/-- `xor(3, A008843(n))` -/
def P3642321712310910929.Spec : Prop :=
  ∀ n, P3642321712310910929.a n = A088920 (n + 1)

end A088920

/-! ## A088920.P4407546154827119875

`A114619(Δ[n²])`
-/

namespace A088920.P4407546154827119875
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114619 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A088920.P4407546154827119875

namespace A088920

/-- `A114619(Δ[n²])` -/
def P4407546154827119875.Spec : Prop :=
  ∀ n, P4407546154827119875.a n = A088920 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P4407546154827119875.correct : P4407546154827119875.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A088920] [A088920.P4407546154827119875.f1, A088920.P4407546154827119875.a, A088920.P16067457234179984497.a] [A114619, A114619.P14883267576841951743.a, A079291, A079291.P10024746228279506186.a, A000129, A000129.P3563729298025900801.a]

end A088920

/-! ## A088920.P4163413984937068779

`A115599(Δ[n²])`
-/

namespace A088920.P4163413984937068779
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115599 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A088920.P4163413984937068779

namespace A088920

/-- `A115599(Δ[n²])` -/
def P4163413984937068779.Spec : Prop :=
  ∀ n, P4163413984937068779.a n = A088920 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4163413984937068779.correct : P4163413984937068779.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A088920] [A088920.P4163413984937068779.f1, A088920.P4163413984937068779.a, A088920.P16067457234179984497.a] [A115599, A115599.P4137712146841097180.a]

end A088920

/-!
# A088921: The number of 321- and 2143-avoiding permutations of length n.

The programs for A088921, the canonical program `A088921.P7971465346638360105` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A088921 has offset 1).

The definition of A088921 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A088921.P7971465346638360105

`2^(n+2)-C(n+2, 3)-2*(n+1)-1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A088921

/-- `2^(n+2)-C(n+2, 3)-2*(n+1)-1` -/
def P7971465346638360105.Spec : Prop :=
  ∀ n, P7971465346638360105.a n = A088921 (n + 1)

theorem P7971465346638360105.correct : P7971465346638360105.Spec := by
  intro n
  simp only [A088921, Nat.add_sub_cancel]

end A088921

/-! ## A088921.P2093729319680836576

`ogf((1-4x+7x^2-5x^3+2x^4)/(1-6x+14x^2-16x^3+9x^4-2x^5))`
-/

namespace A088921.P2093729319680836576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 7, -5, 2] [1, -6, 14, -16, 9, -2] n

end

end A088921.P2093729319680836576

namespace A088921

/-- `ogf((1-4x+7x^2-5x^3+2x^4)/(1-6x+14x^2-16x^3+9x^4-2x^5))` -/
def P2093729319680836576.Spec : Prop :=
  ∀ n, P2093729319680836576.a n = A088921 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2093729319680836576.correct : P2093729319680836576.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A088921, Nat.add_sub_cancel, A088921.P2093729319680836576.a, A088921.P7971465346638360105.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A088921

/-! ## A088921.P16065288275914059738

`∑[∑[2^n-n]]-n`
-/

namespace A088921.P16065288275914059738
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A088921.P16065288275914059738

namespace A088921

/-- `∑[∑[2^n-n]]-n` -/
def P16065288275914059738.Spec : Prop :=
  ∀ n, P16065288275914059738.a n = A088921 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16065288275914059738.correct : P16065288275914059738.Spec := by
  sequence_tactic Tactics.keepers_merged [A088921] [A088921.P16065288275914059738.f2, A088921.P16065288275914059738.f1, A088921.P16065288275914059738.a, A088921.P7971465346638360105.a] []

end A088921

/-! ## A088921.P8343034778178673108

`∑[∑[2*a(n-1)]+a(n-1)-n]` with `a(0)=1, a(1)=1`
-/

namespace A088921.P8343034778178673108
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f2 =>
  2 * f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) + (f1 (n - 1) - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088921.P8343034778178673108

namespace A088921

/-- `∑[∑[2*a(n-1)]+a(n-1)-n]` -/
def P8343034778178673108.Spec : Prop :=
  ∀ n, P8343034778178673108.a n = A088921 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P8343034778178673108.correct : P8343034778178673108.Spec := by
  sequence_tactic Tactics.offset_window_closers [A088921] [A088921.P8343034778178673108.f2, A088921.P8343034778178673108.f1, A088921.P8343034778178673108.a, A088921.P7971465346638360105.a] []

end A088921

/-! ## A088921.P2103524055357062002

`∑[∑[2*a(n-1)]-(n-a(n-1))]` with `a(0)=1, a(1)=1`
-/

namespace A088921.P2103524055357062002
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f2 =>
  2 * f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - ((n : ℤ) - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088921.P2103524055357062002

namespace A088921

/-- `∑[∑[2*a(n-1)]-(n-a(n-1))]` -/
def P2103524055357062002.Spec : Prop :=
  ∀ n, P2103524055357062002.a n = A088921 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P2103524055357062002.correct : P2103524055357062002.Spec := by
  sequence_tactic Tactics.offset_window_closers [A088921] [A088921.P2103524055357062002.f2, A088921.P2103524055357062002.f1, A088921.P2103524055357062002.a, A088921.P7971465346638360105.a] []

end A088921

/-! ## A088921.P14892884079100269921

`∑[A095121(n)-∑[n]]`
-/

namespace A088921.P14892884079100269921
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095121 n - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088921.P14892884079100269921

namespace A088921

/-- `∑[A095121(n)-∑[n]]` -/
def P14892884079100269921.Spec : Prop :=
  ∀ n, P14892884079100269921.a n = A088921 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14892884079100269921.correct : P14892884079100269921.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A088921] [A088921.P14892884079100269921.f2, A088921.P14892884079100269921.f1, A088921.P14892884079100269921.a, A088921.P7971465346638360105.a] [A095121, A095121.P4101196610852856255.a]

end A088921

/-! ## A088921.P15628658950961662955

`∑[abs(2-A080522(n+1))]`
-/

namespace A088921.P15628658950961662955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A080522 (n + 1)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088921.P15628658950961662955

namespace A088921

/-- `∑[abs(2-A080522(n+1))]` -/
def P15628658950961662955.Spec : Prop :=
  ∀ n, P15628658950961662955.a n = A088921 (n + 1)

end A088921

/-! ## A088921.P4396827597057351807

`∑[A296965(n+1)-∑[n]]`
-/

namespace A088921.P4396827597057351807
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296965 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088921.P4396827597057351807

namespace A088921

/-- `∑[A296965(n+1)-∑[n]]` -/
def P4396827597057351807.Spec : Prop :=
  ∀ n, P4396827597057351807.a n = A088921 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4396827597057351807.correct : P4396827597057351807.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A088921] [A088921.P4396827597057351807.f2, A088921.P4396827597057351807.f1, A088921.P4396827597057351807.a, A088921.P7971465346638360105.a] [A296965, A296965.P14080696877631728677.a]

end A088921

/-! ## A088921.P16008345541423351677

`∑[∑[A000079(n)-(char[1]+n)]]`
-/

namespace A088921.P16008345541423351677
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n - (((if ∃ j, f3 j = n then 1 else 0) + n : ℕ) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088921.P16008345541423351677

namespace A088921

/-- `∑[∑[A000079(n)-(char[1]+n)]]` -/
def P16008345541423351677.Spec : Prop :=
  ∀ n, P16008345541423351677.a n = A088921 (n + 1)

end A088921

/-! ## A088921.P18106975730209160333

`abs(n-∑[∑[A005803(n)+n]])`
-/

namespace A088921.P18106975730209160333
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005803 n + (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j|

end

end A088921.P18106975730209160333

namespace A088921

/-- `abs(n-∑[∑[A005803(n)+n]])` -/
def P18106975730209160333.Spec : Prop :=
  ∀ n, P18106975730209160333.a n = A088921 (n + 1)

end A088921

/-! ## A088921.P13916336038789843523

`∑[A116713(n+2)-(n+1)²]`
-/

namespace A088921.P13916336038789843523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116713 (n + 2) - ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088921.P13916336038789843523

namespace A088921

/-- `∑[A116713(n+2)-(n+1)²]` -/
def P13916336038789843523.Spec : Prop :=
  ∀ n, P13916336038789843523.a n = A088921 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13916336038789843523.correct : P13916336038789843523.Spec := by
  sequence_tactic Tactics.window7_closers_references [A088921] [A088921.P13916336038789843523.f1, A088921.P13916336038789843523.a, A088921.P7971465346638360105.a] [A116713, A116713.P1068126215312003903.a]

end A088921

/-! ## A088921.P3445649162963066625

`∑[A028310(n)+∑[A000295(n)]]`
-/

namespace A088921.P3445649162963066625
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000295 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088921.P3445649162963066625

namespace A088921

/-- `∑[A028310(n)+∑[A000295(n)]]` -/
def P3445649162963066625.Spec : Prop :=
  ∀ n, P3445649162963066625.a n = A088921 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3445649162963066625.correct : P3445649162963066625.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A088921] [A088921.P3445649162963066625.f2, A088921.P3445649162963066625.f1, A088921.P3445649162963066625.a, A088921.P7971465346638360105.a] [A000295, A000295.P9955939544913215267.a, A028310, A028310.P18130301328277559831.a]

end A088921

/-! ## A088921.P9094938042552264697

`∑[A027383(A004273(n))-∑[n]]`
-/

namespace A088921.P9094938042552264697
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027383 (A004273 n).toNat - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088921.P9094938042552264697

namespace A088921

/-- `∑[A027383(A004273(n))-∑[n]]` -/
def P9094938042552264697.Spec : Prop :=
  ∀ n, P9094938042552264697.a n = A088921 (n + 1)

end A088921

/-! ## A088921.P4702124216891283199

`∑[A000079(n+1)-A133263(n)]`
-/

namespace A088921.P4702124216891283199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) - A133263 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088921.P4702124216891283199

namespace A088921

/-- `∑[A000079(n+1)-A133263(n)]` -/
def P4702124216891283199.Spec : Prop :=
  ∀ n, P4702124216891283199.a n = A088921 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4702124216891283199.correct : P4702124216891283199.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A088921] [A088921.P4702124216891283199.f1, A088921.P4702124216891283199.a, A088921.P7971465346638360105.a] [A000079, A000079.P10855139691139572931.a, A133263, A133263.P2239587293626440969.a]

end A088921

/-! ## A088921.P12551729249269614933

`∑[2*A000079(n)-A133263(n)]`
-/

namespace A088921.P12551729249269614933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000079 n - A133263 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088921.P12551729249269614933

namespace A088921

/-- `∑[2*A000079(n)-A133263(n)]` -/
def P12551729249269614933.Spec : Prop :=
  ∀ n, P12551729249269614933.a n = A088921 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12551729249269614933.correct : P12551729249269614933.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A088921] [A088921.P12551729249269614933.f1, A088921.P12551729249269614933.a, A088921.P7971465346638360105.a] [A000079, A000079.P10855139691139572931.a, A133263, A133263.P2239587293626440969.a]

end A088921

/-!
# A088922: Consider the n X n matrix with entries (i*j mod n), where i,j=0..n-1; a(n) = rank of this matrix over the real numbers.

The programs for A088922, the canonical program `A088922.P11172242905826586929` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A088922 has offset 1).

The definition of A088922 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A088922.P11172242905826586929

`A000005(n+1)+A110654(n+1)-2`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A088922

/-- `A000005(n+1)+A110654(n+1)-2` -/
def P11172242905826586929.Spec : Prop :=
  ∀ n, P11172242905826586929.a n = A088922 (n + 1)

theorem P11172242905826586929.correct : P11172242905826586929.Spec := by
  intro n
  simp only [A088922, Nat.add_sub_cancel]

end A088922

/-! ## A088922.P17705404351128641377

`floor(∑{d}[n+1, floor(atan(#))]+n/2)`
-/

namespace A088922.P17705404351128641377
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ d ∈ Nat.divisors (f1 n), ⌊Real.arctan (d : ℝ)⌋ : ℤ) : ℚ) + (n : ℚ) / 2⌋

end

end A088922.P17705404351128641377

namespace A088922

/-- `floor(∑{d}[n+1, floor(atan(#))]+n/2)` -/
def P17705404351128641377.Spec : Prop :=
  ∀ n, P17705404351128641377.a n = A088922 (n + 1)

end A088922

/-! ## A088922.P6729323079563700175

`∑{d}[n+1, floor(n/2)^C(#, #²)]`
-/

namespace A088922.P6729323079563700175
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ⌊(n : ℚ) / 2⌋ ^ Nat.choose d (d ^ 2)

end

end A088922.P6729323079563700175

namespace A088922

/-- `∑{d}[n+1, floor(n/2)^C(#, #²)]` -/
def P6729323079563700175.Spec : Prop :=
  ∀ n, P6729323079563700175.a n = A088922 (n + 1)

end A088922

/-! ## A088922.P12271450712310892665

`∏{e}[1+n, #+1]+floor(n/2)-1`
-/

namespace A088922.P12271450712310892665
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ) + ⌊(n : ℚ) / 2⌋ - 1

end

end A088922.P12271450712310892665

namespace A088922

/-- `∏{e}[1+n, #+1]+floor(n/2)-1` -/
def P12271450712310892665.Spec : Prop :=
  ∀ n, P12271450712310892665.a n = A088922 (n + 1)

end A088922

/-! ## A088922.P11367928611158665496

`∑{d}[n+1, 2%#/2]+ceil(n/2)`
-/

namespace A088922.P11367928611158665496
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ((2 % d : ℕ) : ℚ) / 2 + (⌈(n : ℚ) / 2⌉ : ℚ)

end

end A088922.P11367928611158665496

namespace A088922

/-- `∑{d}[n+1, 2%#/2]+ceil(n/2)` -/
def P11367928611158665496.Spec : Prop :=
  ∀ n, P11367928611158665496.a n = (A088922 (n + 1) : ℚ)

end A088922

/-! ## A088922.P8420011716527797461

`∑{d}[n+1, ceil(#/(n+3-#))]-1`
-/

namespace A088922.P8420011716527797461
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ⌈(d : ℚ) / ((n + 3 : ℤ) - (d : ℤ) : ℚ)⌉ - 1

end

end A088922.P8420011716527797461

namespace A088922

/-- `∑{d}[n+1, ceil(#/(n+3-#))]-1` -/
def P8420011716527797461.Spec : Prop :=
  ∀ n, P8420011716527797461.a n = A088922 (n + 1)

end A088922

/-! ## A088922.P10854187135374266259

`floor(∑{d}[n+1, tanh(log2(#))]+(n+1)/2)`
-/

namespace A088922.P10854187135374266259
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ d ∈ Nat.divisors (f1 n), Real.tanh (Real.logb 2 (d : ℝ)) + ((n + 1 : ℚ) / 2 : ℝ)⌋

end

end A088922.P10854187135374266259

namespace A088922

/-- `floor(∑{d}[n+1, tanh(log2(#))]+(n+1)/2)` -/
def P10854187135374266259.Spec : Prop :=
  ∀ n, P10854187135374266259.a n = A088922 (n + 1)

end A088922

/-! ## A088922.P13979465798592852324

`∑[char[2*n]]+∏{e}[n+1, #+1]-2`
-/

namespace A088922.P13979465798592852324
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (((∏ p ∈ Nat.primeFactors (f3 n), (Nat.factorization (f3 n) p + 1) : ℕ) : ℤ) - 2)

end

end A088922.P13979465798592852324

namespace A088922

/-- `∑[char[2*n]]+∏{e}[n+1, #+1]-2` -/
def P13979465798592852324.Spec : Prop :=
  ∀ n, P13979465798592852324.a n = A088922 (n + 1)

end A088922

/-! ## A088922.P17813596590212904565

`A361003(n+1)-1`
-/

namespace A088922.P17813596590212904565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361003 (n + 1) - 1

end

end A088922.P17813596590212904565

namespace A088922

/-- `A361003(n+1)-1` -/
def P17813596590212904565.Spec : Prop :=
  ∀ n, P17813596590212904565.a n = A088922 (n + 1)

end A088922

/-! ## A088922.P771157650912500347

`n-A003165(n+1)`
-/

namespace A088922.P771157650912500347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A003165 (n + 1)

end

end A088922.P771157650912500347

namespace A088922

/-- `n-A003165(n+1)` -/
def P771157650912500347.Spec : Prop :=
  ∀ n, P771157650912500347.a n = A088922 (n + 1)

end A088922

/-! ## A088922.P3298027248390754205

`floor(n/2+Δ[A006218(n)]-1)`
-/

namespace A088922.P3298027248390754205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2 + (f1 (n + 1) - f1 n - 1 : ℚ)⌋

end

end A088922.P3298027248390754205

namespace A088922

/-- `floor(n/2+Δ[A006218(n)]-1)` -/
def P3298027248390754205.Spec : Prop :=
  ∀ n, P3298027248390754205.a n = A088922 (n + 1)

end A088922

/-! ## A088922.P1539733056963706169

`∑[(n-1)%2]+A000005(n+1)`
-/

namespace A088922.P1539733056963706169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) - 1) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + A000005 (n + 1)

end

end A088922.P1539733056963706169

namespace A088922

/-- `∑[(n-1)%2]+A000005(n+1)` -/
def P1539733056963706169.Spec : Prop :=
  ∀ n, P1539733056963706169.a n = A088922 (n + 1)

end A088922

/-! ## A088922.P9295364639876800065

`∑{d}[n+1, #+1]-A000203(n+1)+floor(n/2)-1`
-/

namespace A088922.P9295364639876800065
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), (d + 1) : ℕ) : ℤ) - A000203 (n + 1) + (⌊(n : ℚ) / 2⌋ - 1)

end

end A088922.P9295364639876800065

namespace A088922

/-- `∑{d}[n+1, #+1]-A000203(n+1)+floor(n/2)-1` -/
def P9295364639876800065.Spec : Prop :=
  ∀ n, P9295364639876800065.a n = A088922 (n + 1)

end A088922

/-! ## A088922.P3860929583812970640

`A032741(n+1)+A004526(n)`
-/

namespace A088922.P3860929583812970640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (n + 1) + A004526 n

end

end A088922.P3860929583812970640

namespace A088922

/-- `A032741(n+1)+A004526(n)` -/
def P3860929583812970640.Spec : Prop :=
  ∀ n, P3860929583812970640.a n = A088922 (n + 1)

end A088922

/-! ## A088922.P8947246317043307332

`A110654(n)+A023645(n+1)`
-/

namespace A088922.P8947246317043307332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 n + A023645 (n + 1)

end

end A088922.P8947246317043307332

namespace A088922

/-- `A110654(n)+A023645(n+1)` -/
def P8947246317043307332.Spec : Prop :=
  ∀ n, P8947246317043307332.a n = A088922 (n + 1)

end A088922

/-! ## A088922.P11294396620469760194

`A373925(n+1)+A052938(n)`
-/

namespace A088922.P11294396620469760194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373925 (n + 1) + A052938 n

end

end A088922.P11294396620469760194

namespace A088922

/-- `A373925(n+1)+A052938(n)` -/
def P11294396620469760194.Spec : Prop :=
  ∀ n, P11294396620469760194.a n = A088922 (n + 1)

end A088922

/-! ## A088922.P7768891027202592903

`A032766(n)-A049820(n+1)`
-/

namespace A088922.P7768891027202592903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 n - A049820 (n + 1)

end

end A088922.P7768891027202592903

namespace A088922

/-- `A032766(n)-A049820(n+1)` -/
def P7768891027202592903.Spec : Prop :=
  ∀ n, P7768891027202592903.a n = A088922 (n + 1)

end A088922

/-! ## A088922.P16465930109328970047

`A134871(n+1)-A065033(n)`
-/

namespace A088922.P16465930109328970047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134871 (n + 1) - A065033 n

end

end A088922.P16465930109328970047

namespace A088922

/-- `A134871(n+1)-A065033(n)` -/
def P16465930109328970047.Spec : Prop :=
  ∀ n, P16465930109328970047.a n = A088922 (n + 1)

end A088922

/-! ## A088922.P15689091227851780468

`A158907(n+1)-A080513(n)`
-/

namespace A088922.P15689091227851780468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158907 (n + 1) - A080513 n

end

end A088922.P15689091227851780468

namespace A088922

/-- `A158907(n+1)-A080513(n)` -/
def P15689091227851780468.Spec : Prop :=
  ∀ n, P15689091227851780468.a n = A088922 (n + 1)

end A088922

/-! ## A088922.P18429903692069221134

`A295220(n+1)-A030451(n)`
-/

namespace A088922.P18429903692069221134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295220 (n + 1) - A030451 n

end

end A088922.P18429903692069221134

namespace A088922

/-- `A295220(n+1)-A030451(n)` -/
def P18429903692069221134.Spec : Prop :=
  ∀ n, P18429903692069221134.a n = A088922 (n + 1)

end A088922

/-!
# A088924: Number of "9ish numbers" with n digits.

The programs for A088924, the canonical program `A088924.P12255029344912140237` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A088924 has offset 1).

The definition of A088924 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A088924.P17521032351785740251

`ogf((1-x)/(1-19x+90x^2))`
-/

namespace A088924.P17521032351785740251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -19, 90] n

end

end A088924.P17521032351785740251

namespace A088924

/-- `ogf((1-x)/(1-19x+90x^2))` -/
def P17521032351785740251.Spec : Prop :=
  ∀ n, P17521032351785740251.a n = A088924 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17521032351785740251.correct : P17521032351785740251.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A088924, Nat.add_sub_cancel, A088924.P17521032351785740251.a, A088924.P12255029344912140237.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A088924

/-! ## A088924.P12255029344912140237

`9*10^n-8*9^n`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A088924

/-- `9*10^n-8*9^n` -/
def P12255029344912140237.Spec : Prop :=
  ∀ n, P12255029344912140237.a n = A088924 (n + 1)

theorem P12255029344912140237.correct : P12255029344912140237.Spec := by
  intro n
  simp only [A088924, Nat.add_sub_cancel]

end A088924

/-! ## A088924.P15342240525378666838

`19*a(n-1)-90*a(n-2)` with `a(0)=1, a(1)=18`
-/

namespace A088924.P15342240525378666838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 18] fun n a =>
  19 * a (n - 1) - 90 * a (n - 2)

end

end A088924.P15342240525378666838

namespace A088924

/-- `19*a(n-1)-90*a(n-2)` -/
def P15342240525378666838.Spec : Prop :=
  ∀ n, P15342240525378666838.a n = A088924 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P15342240525378666838.correct : P15342240525378666838.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A088924, Nat.add_sub_cancel, A088924.P15342240525378666838.a, A088924.P12255029344912140237.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A088924, Nat.add_sub_cancel, A088924.P15342240525378666838.a, A088924.P12255029344912140237.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A088924

/-! ## A088924.P7341537812395284552

`lcm(9, a(n-1)+10^(n-1))` with `a(0)=1`
-/

namespace A088924.P7341537812395284552
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.lcm 9 (SequenceMachineLib.roundAway ((a (n - 1) : ℚ) + (10 : ℚ) ^ ((n : ℤ) - 1 : ℤ)))

end

end A088924.P7341537812395284552

namespace A088924

/-- `lcm(9, a(n-1)+10^(n-1))` -/
def P7341537812395284552.Spec : Prop :=
  ∀ n, (P7341537812395284552.a n : ℤ) = A088924 (n + 1)

end A088924

/-! ## A088924.P15124604388947585003

`Δ[A016189(n)]`
-/

namespace A088924.P15124604388947585003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016189 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A088924.P15124604388947585003

namespace A088924

/-- `Δ[A016189(n)]` -/
def P15124604388947585003.Spec : Prop :=
  ∀ n, P15124604388947585003.a n = A088924 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15124604388947585003.correct : P15124604388947585003.Spec := by
  intro n
  simp only [A088924, Nat.add_sub_cancel, A088924.P15124604388947585003.f1, A088924.P15124604388947585003.a, A088924.P12255029344912140237.a, A016189, A016189.P6022811113108631722.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A088924

/-! ## A088924.P6419818123211781582

`Δ[A155671(n)]`
-/

namespace A088924.P6419818123211781582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155671 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A088924.P6419818123211781582

namespace A088924

/-- `Δ[A155671(n)]` -/
def P6419818123211781582.Spec : Prop :=
  ∀ n, P6419818123211781582.a n = A088924 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6419818123211781582.correct : P6419818123211781582.Spec := by
  intro n
  simp only [A088924, Nat.add_sub_cancel, A088924.P6419818123211781582.f1, A088924.P6419818123211781582.a, A088924.P12255029344912140237.a, A155671, A155671.P822059076343182634.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A088924

/-! ## A088924.P8974306363461453664

`A050686(Δ[n²])`
-/

namespace A088924.P8974306363461453664
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050686 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A088924.P8974306363461453664

namespace A088924

/-- `A050686(Δ[n²])` -/
def P8974306363461453664.Spec : Prop :=
  ∀ n, P8974306363461453664.a n = A088924 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8974306363461453664.correct : P8974306363461453664.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A088924] [A088924.P8974306363461453664.f1, A088924.P8974306363461453664.a, A088924.P12255029344912140237.a] [A050686, A050686.P13686185828913678521.a, A050683, A050683.P14587286261001414143.a, A117855, A117855.P1819085015410306680.a]

end A088924

/-! ## A088924.P1487237421153927706

`record[A050686(A029579(n))]`
-/

namespace A088924.P1487237421153927706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050686 (A029579 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088924.P1487237421153927706

namespace A088924

/-- `record[A050686(A029579(n))]` -/
def P1487237421153927706.Spec : Prop :=
  ∀ n, P1487237421153927706.a n = A088924 (n + 1)

end A088924

/-! ## A088924.P16390986329482938473

`abs(Δ[A155647(n)-A155648(n)])`
-/

namespace A088924.P16390986329482938473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155647 n - A155648 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A088924.P16390986329482938473

namespace A088924

/-- `abs(Δ[A155647(n)-A155648(n)])` -/
def P16390986329482938473.Spec : Prop :=
  ∀ n, P16390986329482938473.a n = A088924 (n + 1)

end A088924

/-!
# A088925: Square table, read by antidiagonals, of coefficients T(n,k) of x^n*y^k in f(x,y) that satisfies f(x,y) = 1/(1-x-y) + xy*f(x,y)^3.

The programs for A088925, there is no canonical definition to state claims against.
-/

/-! ## A088925.P14960550207381340641

`A107105(n)+A102683(A347618(n))`
-/

namespace A088925.P14960550207381340641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107105 n + A102683 (A347618 n).toNat

end

end A088925.P14960550207381340641

/-! ## A088925.P6911247888503420986

`A055641(A196922(2*(n+2)))+A000217(A007318(n))`
-/

namespace A088925.P6911247888503420986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055641 (A196922 (2 * (n + 2))).toNat + A000217 (A007318 n).toNat

end

end A088925.P6911247888503420986

/-!
# A088926: Main diagonal of table A088925, which lists coefficients T(n,k) of x^n*y^k in f(x,y) that satisfies f(x,y) = 1/(1-x-y) + xy*f(x,y)^3.

The programs for A088926, there is no canonical definition to state claims against.
-/

/-! ## A088926.P13612787406246545774

`A088925(∑[4*n])`
-/

namespace A088926.P13612787406246545774
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088925 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A088926.P13612787406246545774

/-! ## A088926.P5915093013752608569

`record[A088925(∑[A071045(n)])]`
-/

namespace A088926.P5915093013752608569
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071045 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088925 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088926.P5915093013752608569

/-!
# A088927: Antidiagonal sums of table A088925, which lists coefficients T(n,k) of x^n*y^k in f(x,y) that satisfies f(x,y) = 1/(1-x-y) + xy*f(x,y)^3.

The programs for A088927, there is no canonical definition to state claims against.
-/

/-! ## A088927.P7569754282073567539

`∑{#}[n, C(n, #)*A049130(#+1)]`
-/

namespace A088927.P7569754282073567539
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A049130 (k + 1)

end

end A088927.P7569754282073567539

/-! ## A088927.P14182817821111206640

`ceil(sqrt(∑{#}[A005566(n), #]))`
-/

namespace A088927.P14182817821111206640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005566 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt ((∑ k ∈ Finset.range (f1 n + 1).toNat, k : ℕ) : ℝ)⌉

end

end A088927.P14182817821111206640

/-! ## A088927.P5053411202594219305

`∑[A226190(∑[A149186(n)])]`
-/

namespace A088927.P5053411202594219305
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A149186 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226190 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088927.P5053411202594219305

/-!
# A088929: Coefficient of x^n in A(x)^n is A087457(n) for n>=1.

The programs for A088929, there is no canonical definition to state claims against.
-/

/-! ## A088929.P17940173780777485046

`A356111(n)-A336525(n)%A139382(n+1)`
-/

namespace A088929.P17940173780777485046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356111 n - Int.tmod (A336525 n) (A139382 (n + 1))

end

end A088929.P17940173780777485046

/-!
# A088930: Sum of first n terms of A(x)^n is A087457(n) for n>=1.

The programs for A088930, there is no canonical definition to state claims against.
-/

/-! ## A088930.P12155967743177822686

`∑[A060384(A370636(n)+A149955(n))]`
-/

namespace A088930.P12155967743177822686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060384 (A370636 n + A149955 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088930.P12155967743177822686

/-! ## A088930.P4544490765327119850

`A181768(A004880(n+1))+A131577(n)`
-/

namespace A088930.P4544490765327119850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181768 (A004880 (n + 1)).toNat + A131577 n

end

end A088930.P4544490765327119850

/-! ## A088930.P1160230484668840549

`∑[A202059(A073788(n))]`
-/

namespace A088930.P1160230484668840549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202059 (A073788 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088930.P1160230484668840549

/-!
# A088931: G.f.: Sum_{n >= 1} ( x^(2^n)/ ((1+x^(2^(n-1)))*Product_{j=0..n-1} (1-x^(2^j)) ) ).

The programs for A088931, there is no canonical definition to state claims against.
-/

/-! ## A088931.P5171112681287343884

`a(n-2)+a(floor(n/2))` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A088931.P5171112681287343884
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  a (n - 2) + a ⌊(n : ℚ) / 2⌋.toNat

end

end A088931.P5171112681287343884

/-! ## A088931.P744085311445264059

`a(floor(n/2))-floor(-a(n-2))` with `a(0)=0, a(1)=0, a(2)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A088931.P744085311445264059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  a ⌊(n : ℚ) / 2⌋.toNat - (-a (n - 2))

end

end A088931.P744085311445264059

/-! ## A088931.P10046523638176146808

`abs(a(n-2)+a(and(n, -2)/2))` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A088931.P10046523638176146808
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  a (n - 2) + a (SequenceMachineLib.roundAway ((Int.land (n : ℤ) (-2) : ℚ) / 2)).toNat

end

end A088931.P10046523638176146808

/-! ## A088931.P10095286926240692475

`ceil(a(n-2)+a(and(n, -2)/2))` with `a(0)=0, a(1)=0, a(2)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A088931.P10095286926240692475
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  a (n - 2) + a (SequenceMachineLib.roundAway ((Int.land (n : ℤ) (-2) : ℚ) / 2)).toNat

end

end A088931.P10095286926240692475

/-! ## A088931.P18072109487133001412

`round(a(ceil((n-1)/2))+a(n-2))` with `a(0)=0, a(1)=0, a(2)=1`

`round` is left out, it is the identity on integers.
-/

namespace A088931.P18072109487133001412
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  a ⌈((n : ℤ) - 1 : ℚ) / 2⌉.toNat + a (n - 2)

end

end A088931.P18072109487133001412

/-! ## A088931.P6558873128586240495

`floor(a(n-2)+a(∑[a(n-2)²]))` with `a(0)=0, a(1)=0, a(2)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A088931.P6558873128586240495
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f1 =>
  f1 (n - 2) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  a (n - 2) + a (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A088931.P6558873128586240495

/-! ## A088931.P8340426687422682736

`floor(a(n-2)+a(∑[floor(a(n-2))]))` with `a(0)=0, a(1)=0, a(2)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A088931.P8340426687422682736
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f1 =>
  f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  a (n - 2) + a (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A088931.P8340426687422682736

/-! ## A088931.P3140705168609087793

`A088980(n)%n!`
-/

namespace A088931.P3140705168609087793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A088980 n) (Nat.factorial n : ℤ)

end

end A088931.P3140705168609087793

/-! ## A088931.P18164793063037831424

`A018819(n)-A088567(n)`
-/

namespace A088931.P18164793063037831424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018819 n - A088567 n

end

end A088931.P18164793063037831424

/-! ## A088931.P5486749422033639941

`A088980(n)*A157928(n)`
-/

namespace A088931.P5486749422033639941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088980 n * A157928 n

end

end A088931.P5486749422033639941

/-!
# A088932: G.f.: 1/((1-x)^2*(1-x^2)*(1-x^4)*(1-x^8)).

The programs for A088932, the canonical program `A088932.P12918642318921764939` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A088932 has offset 0).

The definition of A088932 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A088932.P12918642318921764939

`∑[A008643(n)]`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A088932

/-- `∑[A008643(n)]` -/
def P12918642318921764939.Spec : Prop :=
  ∀ n, P12918642318921764939.a n = A088932 n

theorem P12918642318921764939.correct : P12918642318921764939.Spec := by
  intro n
  simp only [A088932]

end A088932

/-! ## A088932.P4125069349932559404

`∑[A008804(floor(n/2))]`
-/

namespace A088932.P4125069349932559404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008804 ⌊(n : ℚ) / 2⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088932.P4125069349932559404

namespace A088932

/-- `∑[A008804(floor(n/2))]` -/
def P4125069349932559404.Spec : Prop :=
  ∀ n, P4125069349932559404.a n = A088932 n

end A088932

/-! ## A088932.P8469631089408506929

`A008643(char[2]+n)+a(n-1)` with `a(0)=1`
-/

namespace A088932.P8469631089408506929
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A008643 ((if ∃ j, f1 j = n then 1 else 0) + n) + a (n - 1)

end

end A088932.P8469631089408506929

namespace A088932

/-- `A008643(char[2]+n)+a(n-1)` -/
def P8469631089408506929.Spec : Prop :=
  ∀ n, P8469631089408506929.a n = A088932 n

end A088932

/-! ## A088932.P15223573799475941318

`∑[∑[A059841(n)*A092532(n)]]`
-/

namespace A088932.P15223573799475941318
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n * A092532 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088932.P15223573799475941318

namespace A088932

/-- `∑[∑[A059841(n)*A092532(n)]]` -/
def P15223573799475941318.Spec : Prop :=
  ∀ n, P15223573799475941318.a n = A088932 n

end A088932

/-! ## A088932.P2546563408564428674

`A008644(2*n)`
-/

namespace A088932.P2546563408564428674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008644 (2 * n)

end

end A088932.P2546563408564428674

namespace A088932

/-- `A008644(2*n)` -/
def P2546563408564428674.Spec : Prop :=
  ∀ n, P2546563408564428674.a n = A088932 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2546563408564428674.correct : P2546563408564428674.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A088932] [A088932.P2546563408564428674.a, A088932.P12918642318921764939.f1, A088932.P12918642318921764939.a] [A008643, A008643.P18143478198969784695.a, A008644, A008644.P10444612600920938958.a]

end A088932

/-! ## A088932.P12354115451577766412

`A088954(2*n+1)-A088954(2*n)`
-/

namespace A088932.P12354115451577766412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088954 (2 * n + 1) - A088954 (2 * n)

end

end A088932.P12354115451577766412

namespace A088932

/-- `A088954(2*n+1)-A088954(2*n)` -/
def P12354115451577766412.Spec : Prop :=
  ∀ n, P12354115451577766412.a n = A088932 n

end A088932

/-! ## A088932.P10296390926870780562

`record[A008644(n-A008612(n+1))]`
-/

namespace A088932.P10296390926870780562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008644 ((n : ℤ) - A008612 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088932.P10296390926870780562

namespace A088932

/-- `record[A008644(n-A008612(n+1))]` -/
def P10296390926870780562.Spec : Prop :=
  ∀ n, P10296390926870780562.a n = A088932 n

end A088932

/-! ## A088932.P2731690766792146886

`∑[A029300(3*n)]`
-/

namespace A088932.P2731690766792146886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029300 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088932.P2731690766792146886

namespace A088932

/-- `∑[A029300(3*n)]` -/
def P2731690766792146886.Spec : Prop :=
  ∀ n, P2731690766792146886.a n = A088932 n

end A088932

/-! ## A088932.P3812099863756930081

`∑[A029238(A168326(n+1))]`
-/

namespace A088932.P3812099863756930081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029238 (A168326 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088932.P3812099863756930081

namespace A088932

/-- `∑[A029238(A168326(n+1))]` -/
def P3812099863756930081.Spec : Prop :=
  ∀ n, P3812099863756930081.a n = A088932 n

end A088932

/-! ## A088932.P10033504211872284350

`record[Δ[Δ[A008645(n)]]]`
-/

namespace A088932.P10033504211872284350
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008645 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088932.P10033504211872284350

namespace A088932

/-- `record[Δ[Δ[A008645(n)]]]` -/
def P10033504211872284350.Spec : Prop :=
  ∀ n, P10033504211872284350.a n = A088932 n

end A088932

/-! ## A088932.P9302541858450363559

`A008645(4*n+2)-A008645(4*n)`
-/

namespace A088932.P9302541858450363559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008645 (4 * n + 2) - A008645 (4 * n)

end

end A088932.P9302541858450363559

namespace A088932

/-- `A008645(4*n+2)-A008645(4*n)` -/
def P9302541858450363559.Spec : Prop :=
  ∀ n, P9302541858450363559.a n = A088932 n

end A088932

/-! ## A088932.P5258998222249112468

`record[A008644(A008611(n))]`
-/

namespace A088932.P5258998222249112468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008644 (A008611 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088932.P5258998222249112468

namespace A088932

/-- `record[A008644(A008611(n))]` -/
def P5258998222249112468.Spec : Prop :=
  ∀ n, P5258998222249112468.a n = A088932 n

end A088932

/-! ## A088932.P16477891632192162572

`record[A008644(A008624(n))]`
-/

namespace A088932.P16477891632192162572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008644 (A008624 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088932.P16477891632192162572

namespace A088932

/-- `record[A008644(A008624(n))]` -/
def P16477891632192162572.Spec : Prop :=
  ∀ n, P16477891632192162572.a n = A088932 n

end A088932

/-! ## A088932.P11324459332076640471

`record[A008644(A008612(n))]`
-/

namespace A088932.P11324459332076640471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008644 (A008612 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088932.P11324459332076640471

namespace A088932

/-- `record[A008644(A008612(n))]` -/
def P11324459332076640471.Spec : Prop :=
  ∀ n, P11324459332076640471.a n = A088932 n

end A088932

/-! ## A088932.P2326013452683578111

`record[A008644(A008615(n))]`
-/

namespace A088932.P2326013452683578111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008644 (A008615 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088932.P2326013452683578111

namespace A088932

/-- `record[A008644(A008615(n))]` -/
def P2326013452683578111.Spec : Prop :=
  ∀ n, P2326013452683578111.a n = A088932 n

end A088932

/-!
# A088934: Maximum prime required for the representation of n by a signed sum of squares of distinct primes that has the minimal number of terms A088910(n).

The programs for A088934, there is no canonical definition to state claims against.
-/

/-! ## A088934.P9780368027509358633

`A089294(A048766(n^3))`
-/

namespace A088934.P9780368027509358633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089294 (A048766 (n ^ 3)).toNat

end

end A088934.P9780368027509358633

/-! ## A088934.P17484951466034663867

`A089294(n)*A350529(C(n, 2))`
-/

namespace A088934.P17484951466034663867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089294 n * A350529 (Nat.choose n 2)

end

end A088934.P17484951466034663867

/-! ## A088934.P15132915080683588696

`∏{p}[A089294(n)^A104324(Δ[n²]), #]`
-/

namespace A088934.P15132915080683588696
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A089294 n : ℚ) ^ (A104324 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, p

end

end A088934.P15132915080683588696

/-! ## A088934.P149036078753950438

`A089294(n)%A337231(n²+(n+1)²)`
-/

namespace A088934.P149036078753950438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A089294 n) (A337231 (n ^ 2 + (n + 1) ^ 2))

end

end A088934.P149036078753950438

/-!
# A088935: Numbers n such that leading digits of 2^n and 5^n are equal.

The programs for A088935, there is no canonical definition to state claims against.
-/

/-! ## A088935.P17064843389150592162

`eq[A008952(n), A111395(n)]`
-/

namespace A088935.P17064843389150592162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008952 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111395 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A088935.P17064843389150592162

/-!
# A088936: a(1)=1, a(2)=2 then a(A(k))=a(k) where a(1),a(2),...,a(k) are k consecutive defined terms and A(k)=a(1)+a(2)+...+a(k). Fill in any undefined places with max{a(i)+1 : 1<=i<=k}.

The programs for A088936, there is no canonical definition to state claims against.
-/

/-! ## A088936.P1700547339653422730

`Δ[A088937(A028310(n))%(n+1)²]`
-/

namespace A088936.P1700547339653422730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A088937 (A028310 n).toNat) ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A088936.P1700547339653422730

/-! ## A088936.P4889317455685155842

`A028310(Δ[A088937(A028310(n))])`
-/

namespace A088936.P4889317455685155842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088937 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (f1 (n + 1) - f1 n).toNat

end

end A088936.P4889317455685155842

/-! ## A088936.P7266675173004354740

`runs[fp[A088937(n+1)]]`
-/

namespace A088936.P7266675173004354740
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088937 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A088936.P7266675173004354740

/-! ## A088936.P124304794126533226

`A088939(A004277(n))`
-/

namespace A088936.P124304794126533226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088939 (A004277 n).toNat

end

end A088936.P124304794126533226

/-!
# A088937: Partial sums of A088936.

The programs for A088937, there is no canonical definition to state claims against.
-/

/-! ## A088937.P16974627288271488441

`∑[A088936(1+n)]`
-/

namespace A088937.P16974627288271488441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088936 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088937.P16974627288271488441

/-! ## A088937.P1934379636200724875

`A088936(2*n+1-n)+a(n-1)` with `a(0)=1`
-/

namespace A088937.P1934379636200724875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A088936 ((2 * n : ℤ) + (1 - (n : ℤ))).toNat + a (n - 1)

end

end A088937.P1934379636200724875

/-! ## A088937.P262983420413983408

`A088936(n+1)+A028310(a(n-1))` with `a(0)=1`
-/

namespace A088937.P262983420413983408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A088936 (n + 1) + A028310 (a (n - 1)).toNat

end

end A088937.P262983420413983408

/-! ## A088937.P16724796713319937685

`lt[A088936(abs(1-n)+1), A088936(n+1)]`
-/

namespace A088937.P16724796713319937685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088936 (|1 - (n : ℤ)| + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088936 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A088937.P16724796713319937685

/-!
# A088938: Occurrences of 2's in A088936.

The programs for A088938, there is no canonical definition to state claims against.
-/

/-! ## A088938.P6386538892649178069

`(3+∑[∑[n!]])/2`
-/

namespace A088938.P6386538892649178069
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 + ∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2

end

end A088938.P6386538892649178069

/-! ## A088938.P9943752424190625717

`∑[∑[round(n!/2)]]-(n-1)`
-/

namespace A088938.P9943752424190625717
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.factorial n : ℚ) / 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((n : ℤ) - 1)

end

end A088938.P9943752424190625717

/-! ## A088938.P5749253683612799732

`∑[∑[a(n-1)*n]]` with `a(0)=2, a(1)=-1, a(2)=1`
-/

namespace A088938.P5749253683612799732
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, -1, 1] fun n f2 =>
  f2 (n - 1) * (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088938.P5749253683612799732

/-! ## A088938.P657552296271480173

`∑[∑[a(n-1)/n^(-1)]]` with `a(0)=2, a(1)=-1, a(2)=1`
-/

namespace A088938.P657552296271480173
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [2, -1, 1] fun n f2 =>
  f2 (n - 1) / (n : ℚ) ^ (-1 : ℤ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088938.P657552296271480173

/-! ## A088938.P5125652003826420300

`(n+1)*(a(n-1)-a(n-2))+2` with `a(0)=2, a(1)=3`
-/

namespace A088938.P5125652003826420300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  (n + 1 : ℤ) * (a (n - 1) - a (n - 2)) + 2

end

end A088938.P5125652003826420300

/-!
# A088939: Runs are reduced to one term in A088936.

The programs for A088939, there is no canonical definition to state claims against.
-/

/-! ## A088939.P9063412617354097484

`Δ[A088940(A028310(n))+A040000(n)]`
-/

namespace A088939.P9063412617354097484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088940 (A028310 n).toNat + A040000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A088939.P9063412617354097484

/-! ## A088939.P1034142891581724658

`Δ[A088940(A028310(n))%A000079(n)]`
-/

namespace A088939.P1034142891581724658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A088940 (A028310 n).toNat) (A000079 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A088939.P1034142891581724658

/-! ## A088939.P5743033198265229300

`Δ[A088940(A028310(n))+A036453(n+1)]`
-/

namespace A088939.P5743033198265229300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088940 (A028310 n).toNat + A036453 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A088939.P5743033198265229300

/-! ## A088939.P2458778855236310822

`runs[fp[A088940(n+1)]]`
-/

namespace A088939.P2458778855236310822
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088940 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A088939.P2458778855236310822

/-! ## A088939.P17231356062017356384

`A088936(∑[runs[A088936(n+1)]])`
-/

namespace A088939.P17231356062017356384
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088936 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088936 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A088939.P17231356062017356384

/-!
# A088940: Partial sums of A088939.

The programs for A088940, there is no canonical definition to state claims against.
-/

/-! ## A088940.P12370423816484715683

`∑[A088939(1+n)]`
-/

namespace A088940.P12370423816484715683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088939 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088940.P12370423816484715683

/-! ## A088940.P7504761481560688376

`∑[A038568(n)+char[A088372(2*(n+2))]]`
-/

namespace A088940.P7504761481560688376
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088372 (2 * (n + 2))

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038568 n + ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088940.P7504761481560688376

/-! ## A088940.P6934525700660438939

`A034886(3*n+4)-A048669(A098597(n))`
-/

namespace A088940.P6934525700660438939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034886 (3 * n + 4) - A048669 (A098597 n).toNat

end

end A088940.P6934525700660438939

/-! ## A088940.P12470713910026452726

`A111660(A056176(3*n+1)+A053645(n+1))`
-/

namespace A088940.P12470713910026452726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111660 (A056176 (3 * n + 1) + A053645 (n + 1)).toNat

end

end A088940.P12470713910026452726

/-!
# A088941: a(n)=12*sum(1<=i<=j<=k<=n,i*j/k).

The programs for A088941, the canonical program `A088941.P12827694058397934746` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A088941 has offset 0).

The definition of A088941 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A088941.P12827694058397934746

`ogf((12x-6x^2+4x^3-x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A088941

/-- `ogf((12x-6x^2+4x^3-x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P12827694058397934746.Spec : Prop :=
  ∀ n, P12827694058397934746.a n = A088941 n

theorem P12827694058397934746.correct : P12827694058397934746.Spec := by
  intro n
  simp only [A088941]

end A088941

/-! ## A088941.P4255863776560165692

`n/24*(9*n^3+58*n²+123*n+98)`
-/

namespace A088941.P4255863776560165692
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 24 * (9 * n ^ 3 + 58 * n ^ 2 + 123 * n + 98 : ℚ)

end

end A088941.P4255863776560165692

namespace A088941

/-- `n/24*(9*n^3+58*n²+123*n+98)` -/
def P4255863776560165692.Spec : Prop :=
  ∀ n, P4255863776560165692.a n = (A088941 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4255863776560165692.correct : P4255863776560165692.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A088941, Nat.add_sub_cancel, A088941.P4255863776560165692.a, A088941.P12827694058397934746.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A088941

/-! ## A088941.P15464236542885674541

`∑[∑[∑[9+a(n-1)]]]-1` with `a(0)=1`
-/

namespace A088941.P15464236542885674541
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f3 =>
  9 + f3 (n - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A088941.P15464236542885674541

namespace A088941

/-- `∑[∑[∑[9+a(n-1)]]]-1` -/
def P15464236542885674541.Spec : Prop :=
  ∀ n, P15464236542885674541.a n = A088941 n

end A088941

/-! ## A088941.P16544048881470554258

`∑[(3*n+1)*C(n+2, 2)]-1`
-/

namespace A088941.P16544048881470554258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (3 * n + 1) * Nat.choose (n + 2) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A088941.P16544048881470554258

namespace A088941

/-- `∑[(3*n+1)*C(n+2, 2)]-1` -/
def P16544048881470554258.Spec : Prop :=
  ∀ n, P16544048881470554258.a n = A088941 n

/-- Found by the tactic `generating_function`. -/
theorem P16544048881470554258.correct : P16544048881470554258.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A088941, Nat.add_sub_cancel, A088941.P16544048881470554258.f1, A088941.P16544048881470554258.a, A088941.P12827694058397934746.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A088941

/-! ## A088941.P1827548677434093494

`∑[(record[xor(1, n+1)]+n)*∑[n+1]]`
-/

namespace A088941.P1827548677434093494
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) + n) * (∑ j ∈ Finset.range (n + 1), f3 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088941.P1827548677434093494

namespace A088941

/-- `∑[(record[xor(1, n+1)]+n)*∑[n+1]]` -/
def P1827548677434093494.Spec : Prop :=
  ∀ n, (P1827548677434093494.a n : ℤ) = A088941 n

end A088941

/-! ## A088941.P16386293282271532556

`∑[∑[∑[9*n+1]]%(n+1)²²]`
-/

namespace A088941.P16386293282271532556
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 * n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) % ((n + 1) ^ 2) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088941.P16386293282271532556

namespace A088941

/-- `∑[∑[∑[9*n+1]]%(n+1)²²]` -/
def P16386293282271532556.Spec : Prop :=
  ∀ n, (P16386293282271532556.a n : ℤ) = A088941 n

end A088941

/-! ## A088941.P14494518737002950568

`A051798(n)-1`
-/

namespace A088941.P14494518737002950568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051798 n - 1

end

end A088941.P14494518737002950568

namespace A088941

/-- `A051798(n)-1` -/
def P14494518737002950568.Spec : Prop :=
  ∀ n, P14494518737002950568.a n = A088941 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14494518737002950568.correct : P14494518737002950568.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A088941, Nat.add_sub_cancel, A088941.P14494518737002950568.a, A088941.P12827694058397934746.a, A051798, A051798.P2584861954710458875.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 12, -6, 4, -1] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A088941

/-! ## A088941.P844248444097419692

`∑[∑[∑[9*n+1]]*A057427(n)]`
-/

namespace A088941.P844248444097419692
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 * n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) * A057427 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088941.P844248444097419692

namespace A088941

/-- `∑[∑[∑[9*n+1]]*A057427(n)]` -/
def P844248444097419692.Spec : Prop :=
  ∀ n, P844248444097419692.a n = A088941 n

end A088941

/-! ## A088941.P10851307692115470014

`A051799(n)-A145126(n)`
-/

namespace A088941.P10851307692115470014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051799 n - A145126 n

end

end A088941.P10851307692115470014

namespace A088941

/-- `A051799(n)-A145126(n)` -/
def P10851307692115470014.Spec : Prop :=
  ∀ n, P10851307692115470014.a n = A088941 n

end A088941

/-! ## A088941.P8610679360324025940

`A215862(n)+A168566(n+1)`
-/

namespace A088941.P8610679360324025940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215862 n + A168566 (n + 1)

end

end A088941.P8610679360324025940

namespace A088941

/-- `A215862(n)+A168566(n+1)` -/
def P8610679360324025940.Spec : Prop :=
  ∀ n, P8610679360324025940.a n = A088941 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8610679360324025940.correct : P8610679360324025940.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A088941, Nat.add_sub_cancel, A088941.P8610679360324025940.a, A088941.P12827694058397934746.a, A168566, A168566.P16269992860390584502.a, A215862, A215862.P16699599028653009141.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 12, -6, 4, -1] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A088941

/-! ## A088941.P491918393023280162

`∑[A007586(n+1)]-1`
-/

namespace A088941.P491918393023280162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007586 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A088941.P491918393023280162

namespace A088941

/-- `∑[A007586(n+1)]-1` -/
def P491918393023280162.Spec : Prop :=
  ∀ n, P491918393023280162.a n = A088941 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P491918393023280162.correct : P491918393023280162.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A088941] [A088941.P491918393023280162.f1, A088941.P491918393023280162.a, A088941.P12827694058397934746.a] [A007586, A007586.P12384902928216137703.a]

end A088941

/-! ## A088941.P1709273502643824597

`∑[∑[n+1]*A225126(2*n+1)]`
-/

namespace A088941.P1709273502643824597
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) * A225126 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088941.P1709273502643824597

namespace A088941

/-- `∑[∑[n+1]*A225126(2*n+1)]` -/
def P1709273502643824597.Spec : Prop :=
  ∀ n, P1709273502643824597.a n = A088941 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P1709273502643824597.correct : P1709273502643824597.Spec := by
  sequence_tactic Tactics.window7_closers_references [A088941] [A088941.P1709273502643824597.f2, A088941.P1709273502643824597.f1, A088941.P1709273502643824597.a, A088941.P12827694058397934746.a] [A225126, A225126.P2075000236211171073.a]

end A088941

/-! ## A088941.P310013849066092145

`∑[(A056595(A008578(n+1))+3*n)*A000217(n+1)]`
-/

namespace A088941.P310013849066092145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A056595 (A008578 (n + 1)).toNat + (3 * n : ℤ)) * A000217 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088941.P310013849066092145

namespace A088941

/-- `∑[(A056595(A008578(n+1))+3*n)*A000217(n+1)]` -/
def P310013849066092145.Spec : Prop :=
  ∀ n, P310013849066092145.a n = A088941 n

end A088941

/-!
# A088942: a(n)=60*sum(1<=i<=j<=k<=n,i^2*j/k).

The programs for A088942, the canonical program `A088942.P14337248136763090479` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A088942 has offset 0).

The definition of A088942 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A088942.P14337248136763090479

`ogf((60x+30x^2+10x^3-5x^4+x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A088942

/-- `ogf((60x+30x^2+10x^3-5x^4+x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P14337248136763090479.Spec : Prop :=
  ∀ n, P14337248136763090479.a n = A088942 n

theorem P14337248136763090479.correct : P14337248136763090479.Spec := by
  intro n
  simp only [A088942]

end A088942

/-!
# A088943: a(n)=60*sum(1<=i<=j<=k<=n,i*j^2/k).

The programs for A088943, the canonical program `A088943.P1008429117821076912` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A088943 has offset 0).

The definition of A088943 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A088943.P1008429117821076912

`ogf((60x+90x^2-10x^3+5x^4-x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A088943

/-- `ogf((60x+90x^2-10x^3+5x^4-x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P1008429117821076912.Spec : Prop :=
  ∀ n, P1008429117821076912.a n = A088943 n

theorem P1008429117821076912.correct : P1008429117821076912.Spec := by
  intro n
  simp only [A088943]

end A088943

/-!
# A088944: a(n) = least k such that for any m>=0 k*sum(1<=u<=v<=w<=m,u^n*v/w) is an integer.

The programs for A088944, there is no canonical definition to state claims against.
-/

/-! ## A088944.P16066308688863104319

`2*A168426(∑[n])`
-/

namespace A088944.P16066308688863104319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A168426 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A088944.P16066308688863104319

/-!
# A088945: a(n) =60*sum(1<=u<=v<=w<=m,u^2*v^2/w).

The programs for A088945, the canonical program `A088945.P11719697481432190999` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A088945 has offset 0).

The definition of A088945 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A088945.P11719697481432190999

`ogf((60x+270x^2+60x^3+15x^4-6x^5+x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A088945

/-- `ogf((60x+270x^2+60x^3+15x^4-6x^5+x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P11719697481432190999.Spec : Prop :=
  ∀ n, P11719697481432190999.a n = A088945 n

theorem P11719697481432190999.correct : P11719697481432190999.Spec := by
  intro n
  simp only [A088945]

end A088945

/-!
# A088946: Coefficient of x^n of A(x)^n is A005651(n), which is the sum of multinomial coefficients for n.

The programs for A088946, there is no canonical definition to state claims against.
-/

/-! ## A088946.P15391037816948180491

`A132015(A324512(n+1)+1)`
-/

namespace A088946.P15391037816948180491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132015 (A324512 (n + 1) + 1).toNat

end

end A088946.P15391037816948180491

/-! ## A088946.P9622642635216998396

`A106619(A319612(n)+A093578(n))`
-/

namespace A088946.P9622642635216998396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106619 (A319612 n + A093578 n).toNat

end

end A088946.P9622642635216998396

/-! ## A088946.P3893629554206808055

`A360746(A174706(n+1)+A001349(n))`
-/

namespace A088946.P3893629554206808055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360746 (A174706 (n + 1) + A001349 n).toNat

end

end A088946.P3893629554206808055

/-! ## A088946.P1440688987584122393

`A318674(n+1)+A004526(A319612(n))`
-/

namespace A088946.P1440688987584122393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318674 (n + 1) + A004526 (A319612 n).toNat

end

end A088946.P1440688987584122393

/-!
# A088947: Positions of records in A069862.

The programs for A088947, there is no canonical definition to state claims against.
-/

/-! ## A088947.P2980460438487660609

`eq[A007877(n), A357643(A383706(2*n+1))]`
-/

namespace A088947.P2980460438487660609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007877 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357643 (A383706 (2 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A088947.P2980460438487660609

/-! ## A088947.P8307449466867538947

`∑[gcd(12, A006504(A088013(n)))]`
-/

namespace A088947.P8307449466867538947
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 12 (A006504 (A088013 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088947.P8307449466867538947

/-! ## A088947.P2563548790310603969

`A211272(A123638(n+1))+A123643(n)`
-/

namespace A088947.P2563548790310603969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211272 (A123638 (n + 1)).toNat + A123643 n

end

end A088947.P2563548790310603969

/-! ## A088947.P6400713244847981624

`or(A006093(n+1), A007920(A104629(n)))`
-/

namespace A088947.P6400713244847981624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A006093 (n + 1)) (A007920 (A104629 n).toNat)

end

end A088947.P6400713244847981624

/-! ## A088947.P6076722286328887290

`or(A025487(n+1), A033093(A118930(n)))`
-/

namespace A088947.P6076722286328887290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A025487 (n + 1)) (A033093 (A118930 n).toNat)

end

end A088947.P6076722286328887290

/-!
# A088948: Numbers k such that (A006530(k) + A020639(k))/2 is an integer; that is, arithmetic mean of least and largest prime factor is an integer.

The programs for A088948, the canonical program `A088948.P9416875312986327135` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A088948 has offset 1).

The definition of A088948 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A088948.P1082256524137218605

`∪[2*n+3, 2^(n+1)]`
-/

namespace A088948.P1082256524137218605
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = x) n

end

end A088948.P1082256524137218605

namespace A088948

/-- `∪[2*n+3, 2^(n+1)]` -/
def P1082256524137218605.Spec : Prop :=
  ∀ n, (P1082256524137218605.a n : ℤ) = A088948 (n + 1)

end A088948

/-! ## A088948.P3814077914296463075

`record[abs(n-xor(n, n-1))+1]`
-/

namespace A088948.P3814077914296463075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) - Int.xor (n : ℤ) ((n : ℤ) - 1)| + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088948.P3814077914296463075

namespace A088948

/-- `record[abs(n-xor(n, n-1))+1]` -/
def P3814077914296463075.Spec : Prop :=
  ∀ n, P3814077914296463075.a n = A088948 (n + 1)

end A088948

/-! ## A088948.P284091286844978308

`record[gcd(n-1, and(n, n-1))]+1`
-/

namespace A088948.P284091286844978308
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n : ℤ) - 1) (Int.land (n : ℤ) ((n : ℤ) - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1

end

end A088948.P284091286844978308

namespace A088948

/-- `record[gcd(n-1, and(n, n-1))]+1` -/
def P284091286844978308.Spec : Prop :=
  ∀ n, (P284091286844978308.a n : ℤ) = A088948 (n + 1)

end A088948

/-! ## A088948.P17914904292818629462

`lt[n-2, xor(n-2, lcm(2, n))-1]`
-/

namespace A088948.P17914904292818629462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((n : ℤ) - 2) (Nat.lcm 2 n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A088948.P17914904292818629462

namespace A088948

/-- `lt[n-2, xor(n-2, lcm(2, n))-1]` -/
def P17914904292818629462.Spec : Prop :=
  ∀ n, (P17914904292818629462.a n : ℤ) = A088948 (n + 1)

end A088948

/-! ## A088948.P7125682317286201103

`comp[xor(n+2, or(1, n))+1+n]+2`
-/

namespace A088948.P7125682317286201103
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (n + 2) (Nat.lor 1 n) + 1 + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 2

end

end A088948.P7125682317286201103

namespace A088948

/-- `comp[xor(n+2, or(1, n))+1+n]+2` -/
def P7125682317286201103.Spec : Prop :=
  ∀ n, (P7125682317286201103.a n : ℤ) = A088948 (n + 1)

end A088948

/-! ## A088948.P9416875312986327135

`eq[n-2, lcm(1-and(n, n-1), n-2)]`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A088948

/-- `eq[n-2, lcm(1-and(n, n-1), n-2)]` -/
def P9416875312986327135.Spec : Prop :=
  ∀ n, (P9416875312986327135.a n : ℤ) = A088948 (n + 1)

theorem P9416875312986327135.correct : P9416875312986327135.Spec := by
  intro n
  simp only [A088948, Nat.add_sub_cancel]

end A088948

/-! ## A088948.P7322062401392097882

`comp[(2*n+1)%or(2*n+1, n)]+1`
-/

namespace A088948.P7322062401392097882
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) % Nat.lor (2 * n + 1) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1

end

end A088948.P7322062401392097882

namespace A088948

/-- `comp[(2*n+1)%or(2*n+1, n)]+1` -/
def P7322062401392097882.Spec : Prop :=
  ∀ n, (P7322062401392097882.a n : ℤ) = A088948 (n + 1)

end A088948

/-! ## A088948.P16481655866374979850

`lt[or(2-a(n-1), n-1), n]` with `a(0)=1, a(1)=4, a(2)=-5, a(3)=2`
-/

namespace A088948.P16481655866374979850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 4, -5, 2] fun n f1 =>
  Int.lor (2 - f1 (n - 1)) ((n : ℤ) - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A088948.P16481655866374979850

namespace A088948

/-- `lt[or(2-a(n-1), n-1), n]` -/
def P16481655866374979850.Spec : Prop :=
  ∀ n, (P16481655866374979850.a n : ℤ) = A088948 (n + 1)

end A088948

/-! ## A088948.P17462837788696143190

`eq[n+1, gcd(n+1, and(n+1, n+2))]+2`
-/

namespace A088948.P17462837788696143190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (n + 1) (Nat.land (n + 1) (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A088948.P17462837788696143190

namespace A088948

/-- `eq[n+1, gcd(n+1, and(n+1, n+2))]+2` -/
def P17462837788696143190.Spec : Prop :=
  ∀ n, (P17462837788696143190.a n : ℤ) = A088948 (n + 1)

end A088948

/-! ## A088948.P3138084223741396193

`lt[a(floor(n/2))+n%2, (n-1)^(n%2)]` with `a(0)=1, a(1)=0`
-/

namespace A088948.P3138084223741396193
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  f1 ⌊(n : ℚ) / 2⌋.toNat + n % 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ (n % 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A088948.P3138084223741396193

namespace A088948

/-- `lt[a(floor(n/2))+n%2, (n-1)^(n%2)]` -/
def P3138084223741396193.Spec : Prop :=
  ∀ n, (P3138084223741396193.a n : ℤ) = A088948 (n + 1)

end A088948

/-! ## A088948.P13105927037631468581

`eq[0, A128975(n+2)]+2`
-/

namespace A088948.P13105927037631468581
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128975 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A088948.P13105927037631468581

namespace A088948

/-- `eq[0, A128975(n+2)]+2` -/
def P13105927037631468581.Spec : Prop :=
  ∀ n, (P13105927037631468581.a n : ℤ) = A088948 (n + 1)

end A088948

/-! ## A088948.P3894005667207854126

`eq[(n+1)%2, A209229(n)]`
-/

namespace A088948.P3894005667207854126
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209229 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A088948.P3894005667207854126

namespace A088948

/-- `eq[(n+1)%2, A209229(n)]` -/
def P3894005667207854126.Spec : Prop :=
  ∀ n, (P3894005667207854126.a n : ℤ) = A088948 (n + 1)

end A088948

/-! ## A088948.P11759987171149185886

`comp[2*comp[A000225(n)]]+2`
-/

namespace A088948.P11759987171149185886
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 2

end

end A088948.P11759987171149185886

namespace A088948

/-- `comp[2*comp[A000225(n)]]+2` -/
def P11759987171149185886.Spec : Prop :=
  ∀ n, (P11759987171149185886.a n : ℤ) = A088948 (n + 1)

end A088948

/-! ## A088948.P9674604734332284778

`eq[n+1, A245092(n+1)]+2`
-/

namespace A088948.P9674604734332284778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245092 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A088948.P9674604734332284778

namespace A088948

/-- `eq[n+1, A245092(n+1)]+2` -/
def P9674604734332284778.Spec : Prop :=
  ∀ n, (P9674604734332284778.a n : ℤ) = A088948 (n + 1)

end A088948

/-! ## A088948.P15007125668191700743

`comp[A004277(comp[2^n])-1]+1`
-/

namespace A088948.P15007125668191700743
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A088948.P15007125668191700743

namespace A088948

/-- `comp[A004277(comp[2^n])-1]+1` -/
def P15007125668191700743.Spec : Prop :=
  ∀ n, (P15007125668191700743.a n : ℤ) = A088948 (n + 1)

end A088948

/-! ## A088948.P10439301694476594742

`lt[A081729(n), A081729(n)²]`
-/

namespace A088948.P10439301694476594742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081729 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081729 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A088948.P10439301694476594742

namespace A088948

/-- `lt[A081729(n), A081729(n)²]` -/
def P10439301694476594742.Spec : Prop :=
  ∀ n, (P10439301694476594742.a n : ℤ) = A088948 (n + 1)

end A088948

/-! ## A088948.P14176555714603165455

`eq[1, A019426(A081729(n)+n)]`
-/

namespace A088948.P14176555714603165455
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019426 (A081729 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A088948.P14176555714603165455

namespace A088948

/-- `eq[1, A019426(A081729(n)+n)]` -/
def P14176555714603165455.Spec : Prop :=
  ∀ n, (P14176555714603165455.a n : ℤ) = A088948 (n + 1)

end A088948

/-! ## A088948.P15344428953012286438

`eq[1, A019427(A081729(n)+n)]`
-/

namespace A088948.P15344428953012286438
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019427 (A081729 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A088948.P15344428953012286438

namespace A088948

/-- `eq[1, A019427(A081729(n)+n)]` -/
def P15344428953012286438.Spec : Prop :=
  ∀ n, (P15344428953012286438.a n : ℤ) = A088948 (n + 1)

end A088948

/-! ## A088948.P9531392587138903172

`eq[1, A019428(A081729(n)+n)]`
-/

namespace A088948.P9531392587138903172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019428 (A081729 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A088948.P9531392587138903172

namespace A088948

/-- `eq[1, A019428(A081729(n)+n)]` -/
def P9531392587138903172.Spec : Prop :=
  ∀ n, (P9531392587138903172.a n : ℤ) = A088948 (n + 1)

end A088948

/-! ## A088948.P17149060906501281341

`eq[1, A019429(A081729(n)+n)]`
-/

namespace A088948.P17149060906501281341
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019429 (A081729 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A088948.P17149060906501281341

namespace A088948

/-- `eq[1, A019429(A081729(n)+n)]` -/
def P17149060906501281341.Spec : Prop :=
  ∀ n, (P17149060906501281341.a n : ℤ) = A088948 (n + 1)

end A088948

/-!
# A088949: Composite numbers k such that (A006530(k) + A020639(k))/2 is an integer that divides k; special terms of A088948.

The programs for A088949, there is no canonical definition to state claims against.
-/

/-! ## A088949.P328185466972311400

`∪[A088595(n+1), A246547(n+1)]`
-/

namespace A088949.P328185466972311400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088595 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246547 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A088949.P328185466972311400

/-! ## A088949.P11449642765767586351

`∩[A134344(n+1), A327473(n+1)]`
-/

namespace A088949.P11449642765767586351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327473 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088949.P11449642765767586351

/-! ## A088949.P10474580348809669182

`∩[A158804(n+1), A358378(n+1)]`
-/

namespace A088949.P10474580348809669182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158804 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358378 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088949.P10474580348809669182

/-! ## A088949.P10325803766521414362

`∩[A327473(n+1), A336663(n+1)]`
-/

namespace A088949.P10325803766521414362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327473 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336663 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088949.P10325803766521414362

/-! ## A088949.P6792776406404087885

`∩[A358378(n+1), A370354(n+1)]`
-/

namespace A088949.P6792776406404087885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358378 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370354 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088949.P6792776406404087885

/-!
# A088950: Number of square-subwords in ternary representation of n.

The programs for A088950, there is no canonical definition to state claims against.
-/

/-! ## A088950.P1918178214521281630

`A080791(lcm(A034461(n+1)!, A060585(n)))`
-/

namespace A088950.P1918178214521281630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080791 (Int.lcm (Nat.factorial (A034461 (n + 1)).toNat : ℤ) (A060585 n))

end

end A088950.P1918178214521281630

/-! ## A088950.P8035138119733611154

`A106483(A068165(2*n+5))%A043277(A028310(n))`
-/

namespace A088950.P8035138119733611154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A106483 (A068165 (2 * n + 5)).toNat) (A043277 (A028310 n).toNat)

end

end A088950.P8035138119733611154

/-! ## A088950.P15128232700658371592

`and(A001221(A209435(n)), A320663(2*(n+1)))`
-/

namespace A088950.P15128232700658371592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001221 (A209435 n).toNat) (A320663 (2 * (n + 1)))

end

end A088950.P15128232700658371592

/-! ## A088950.P9833905462013128538

`A379157(2*n+5)%A043277(A000038(n)+n)`
-/

namespace A088950.P9833905462013128538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A379157 (2 * n + 5)) (A043277 (A000038 n + (n : ℤ)).toNat)

end

end A088950.P9833905462013128538

/-!
# A088951: Number of distinct square-subwords in ternary representation of n.

The programs for A088951, there is no canonical definition to state claims against.
-/

/-! ## A088951.P11801315189517773953

`A230093(A062028(n)^A088950(n))`
-/

namespace A088951.P11801315189517773953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230093 (SequenceMachineLib.roundAway ((A062028 n : ℚ) ^ (A088950 n : ℤ))).toNat

end

end A088951.P11801315189517773953

/-! ## A088951.P3051210036506063916

`A002851(A023931(n)^A088950(n))`
-/

namespace A088951.P3051210036506063916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002851 (SequenceMachineLib.roundAway ((A023931 n : ℚ) ^ (A088950 n : ℤ))).toNat

end

end A088951.P3051210036506063916

/-! ## A088951.P9177124396146238954

`A023931(A023931(n)^A088950(n))`
-/

namespace A088951.P9177124396146238954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023931 (SequenceMachineLib.roundAway ((A023931 n : ℚ) ^ (A088950 n : ℤ))).toNat

end

end A088951.P9177124396146238954

/-! ## A088951.P13668736521737403398

`A000120(A088950(n)^A112292(n))`
-/

namespace A088951.P13668736521737403398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (SequenceMachineLib.roundAway ((A088950 n : ℚ) ^ (A112292 n : ℤ))).toNat

end

end A088951.P13668736521737403398

/-! ## A088951.P4023104082621410752

`A088950(n*A088950(n)²)`
-/

namespace A088951.P4023104082621410752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088950 ((n : ℤ) * A088950 n ^ 2).toNat

end

end A088951.P4023104082621410752

/-!
# A088952: Numbers that are squarefree words in ternary representation.

The programs for A088952, there is no canonical definition to state claims against.
-/

/-! ## A088952.P16072183567222769352

`eq[0, A088950(n)]`
-/

namespace A088952.P16072183567222769352
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088950 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A088952.P16072183567222769352

/-! ## A088952.P14386235841704412739

`eq[0, A088951(n)]`
-/

namespace A088952.P14386235841704412739
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088951 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A088952.P14386235841704412739

/-! ## A088952.P7171345223121790552

`lt[A088950(round(acot(n)+n)), 1]`
-/

namespace A088952.P7171345223121790552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088950 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A088952.P7171345223121790552

/-! ## A088952.P13909965925340201456

`lt[A088951(round(acot(n)+n)), 1]`
-/

namespace A088952.P13909965925340201456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088951 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A088952.P13909965925340201456

/-! ## A088952.P2132916926546396134

`lt[A088950(A028310(n)), 1]`
-/

namespace A088952.P2132916926546396134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088950 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A088952.P2132916926546396134

/-!
# A088953: Number of numbers that are ternary squarefree words of length n.

The programs for A088953, there is no canonical definition to state claims against.
-/

/-! ## A088953.P17316856514264603928

`A099479(A006156(n))`
-/

namespace A088953.P17316856514264603928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099479 (A006156 n).toNat

end

end A088953.P17316856514264603928

/-! ## A088953.P6313888472378162963

`A096386(A006156(n)+1)`
-/

namespace A088953.P6313888472378162963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096386 (A006156 n + 1).toNat

end

end A088953.P6313888472378162963

/-! ## A088953.P12050968489601355107

`A004396(A006156(n)+char[1])`
-/

namespace A088953.P12050968489601355107
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A006156 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)).toNat

end

end A088953.P12050968489601355107

/-! ## A088953.P6681035438665179118

`A006369(A006156(n)-char[1])`
-/

namespace A088953.P6681035438665179118
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006369 (A006156 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)).toNat

end

end A088953.P6681035438665179118

/-!
# A088954: G.f.: 1/((1-x)^2*(1-x^2)*(1-x^4)*(1-x^8)*(1-x^16)).

The programs for A088954, the canonical program `A088954.P1995228907627646483` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A088954 has offset 0).

The definition of A088954 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A088954.P12966252480639962625

`∑[A008644(n)]`
-/

namespace A088954.P12966252480639962625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008644 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088954.P12966252480639962625

namespace A088954

/-- `∑[A008644(n)]` -/
def P12966252480639962625.Spec : Prop :=
  ∀ n, P12966252480639962625.a n = A088954 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P12966252480639962625.correct : P12966252480639962625.Spec := by
  sequence_tactic Tactics.offset_window_closers [A088954] [A088954.P12966252480639962625.f1, A088954.P12966252480639962625.a, A088954.P1995228907627646483.f1, A088954.P1995228907627646483.a] []

end A088954

/-! ## A088954.P1995228907627646483

`∑[A088932(floor(n/2))]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A088954

/-- `∑[A088932(floor(n/2))]` -/
def P1995228907627646483.Spec : Prop :=
  ∀ n, P1995228907627646483.a n = A088954 n

theorem P1995228907627646483.correct : P1995228907627646483.Spec := by
  intro n
  simp only [A088954]

end A088954

/-! ## A088954.P15921611343851871671

`A008645(2*n)`
-/

namespace A088954.P15921611343851871671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008645 (2 * n)

end

end A088954.P15921611343851871671

namespace A088954

/-- `A008645(2*n)` -/
def P15921611343851871671.Spec : Prop :=
  ∀ n, P15921611343851871671.a n = A088954 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15921611343851871671.correct : P15921611343851871671.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A088954] [A088954.P15921611343851871671.a, A088954.P1995228907627646483.f1, A088954.P1995228907627646483.a] [A008645, A008645.P1092398872060374740.a, A088932, A088932.P12918642318921764939.f1, A088932.P12918642318921764939.a, A008643, A008643.P18143478198969784695.a]

end A088954

/-! ## A088954.P4473656153377783100

`record[xor(a(n-1), A008645(n))]` with `a(0)=1`
-/

namespace A088954.P4473656153377783100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  Int.xor (f1 (n - 1)) (A008645 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088954.P4473656153377783100

namespace A088954

/-- `record[xor(a(n-1), A008645(n))]` -/
def P4473656153377783100.Spec : Prop :=
  ∀ n, P4473656153377783100.a n = A088954 n

end A088954

/-! ## A088954.P9898135797881005099

`record[A008645((n+2)%8+n-1)]`
-/

namespace A088954.P9898135797881005099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008645 ((n + 2) % 8 + n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088954.P9898135797881005099

namespace A088954

/-- `record[A008645((n+2)%8+n-1)]` -/
def P9898135797881005099.Spec : Prop :=
  ∀ n, P9898135797881005099.a n = A088954 n

end A088954

/-! ## A088954.P6252797514230349024

`record[A008645(A093178(n))]`
-/

namespace A088954.P6252797514230349024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008645 (A093178 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088954.P6252797514230349024

namespace A088954

/-- `record[A008645(A093178(n))]` -/
def P6252797514230349024.Spec : Prop :=
  ∀ n, P6252797514230349024.a n = A088954 n

end A088954

/-! ## A088954.P17085017818660428533

`record[A008645(n)-A000035(n)]`
-/

namespace A088954.P17085017818660428533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008645 n - A000035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088954.P17085017818660428533

namespace A088954

/-- `record[A008645(n)-A000035(n)]` -/
def P17085017818660428533.Spec : Prop :=
  ∀ n, P17085017818660428533.a n = A088954 n

end A088954

/-! ## A088954.P5107218430964037133

`record[A008645(n)/A001511(n+1)]`
-/

namespace A088954.P5107218430964037133
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008645 n : ℚ) / (A001511 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088954.P5107218430964037133

namespace A088954

/-- `record[A008645(n)/A001511(n+1)]` -/
def P5107218430964037133.Spec : Prop :=
  ∀ n, P5107218430964037133.a n = (A088954 n : ℚ)

end A088954

/-! ## A088954.P14611312365010052803

`record[A008645(n)/A067513(n+1)]`
-/

namespace A088954.P14611312365010052803
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008645 n : ℚ) / (A067513 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088954.P14611312365010052803

namespace A088954

/-- `record[A008645(n)/A067513(n+1)]` -/
def P14611312365010052803.Spec : Prop :=
  ∀ n, P14611312365010052803.a n = (A088954 n : ℚ)

end A088954

/-! ## A088954.P17833814324153036596

`record[A008645(n)/A073575(n+1)]`
-/

namespace A088954.P17833814324153036596
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008645 n : ℚ) / (A073575 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088954.P17833814324153036596

namespace A088954

/-- `record[A008645(n)/A073575(n+1)]` -/
def P17833814324153036596.Spec : Prop :=
  ∀ n, P17833814324153036596.a n = (A088954 n : ℚ)

end A088954

/-! ## A088954.P16528898473990533485

`record[A008645(A008611(n))]`
-/

namespace A088954.P16528898473990533485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008645 (A008611 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088954.P16528898473990533485

namespace A088954

/-- `record[A008645(A008611(n))]` -/
def P16528898473990533485.Spec : Prop :=
  ∀ n, P16528898473990533485.a n = A088954 n

end A088954

/-!
# A088955: Primes of the form 60*k + 1.

The programs for A088955, the canonical program `A088955.P7262574511799154947` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A088955 has offset 1).

The definition of A088955 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A090605, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A088955.P11896632891549102482

`60*A088958(n+1)+1`
-/

namespace A088955.P11896632891549102482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  60 * A088958 (n + 1) + 1

end

end A088955.P11896632891549102482

namespace A088955

/-- `60*A088958(n+1)+1` -/
def P11896632891549102482.Spec : Prop :=
  ∀ n, P11896632891549102482.a n = A088955 (n + 1)

end A088955

/-! ## A088955.P7262574511799154947

`A000040(A090605(n+1))`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A088955

/-- `A000040(A090605(n+1))` -/
def P7262574511799154947.Spec : Prop :=
  ∀ n, P7262574511799154947.a n = A088955 (n + 1)

theorem P7262574511799154947.correct : P7262574511799154947.Spec := by
  intro n
  simp only [A088955, Nat.add_sub_cancel]

end A088955

/-! ## A088955.P12703619471739334773

`∩[A030430(n+1), A107152(n+1)]`
-/

namespace A088955.P12703619471739334773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107152 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088955.P12703619471739334773

namespace A088955

/-- `∩[A030430(n+1), A107152(n+1)]` -/
def P12703619471739334773.Spec : Prop :=
  ∀ n, (P12703619471739334773.a n : ℤ) = A088955 (n + 1)

end A088955

/-! ## A088955.P8555808366596599554

`∩[A107152(n+1), A141881(n+1)]`
-/

namespace A088955.P8555808366596599554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107152 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141881 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088955.P8555808366596599554

namespace A088955

/-- `∩[A107152(n+1), A141881(n+1)]` -/
def P8555808366596599554.Spec : Prop :=
  ∀ n, (P8555808366596599554.a n : ℤ) = A088955 (n + 1)

end A088955

/-! ## A088955.P840936246801558818

`∩[A107152(n+1), A132230(n+1)]`
-/

namespace A088955.P840936246801558818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107152 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132230 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088955.P840936246801558818

namespace A088955

/-- `∩[A107152(n+1), A132230(n+1)]` -/
def P840936246801558818.Spec : Prop :=
  ∀ n, (P840936246801558818.a n : ℤ) = A088955 (n + 1)

end A088955

/-! ## A088955.P18349975663694490884

`∩[A132230(n+1), A141881(n+1)]`
-/

namespace A088955.P18349975663694490884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132230 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141881 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088955.P18349975663694490884

namespace A088955

/-- `∩[A132230(n+1), A141881(n+1)]` -/
def P18349975663694490884.Spec : Prop :=
  ∀ n, (P18349975663694490884.a n : ℤ) = A088955 (n + 1)

end A088955

/-! ## A088955.P6916602962515868701

`p?[60*n+1]`
-/

namespace A088955.P6916602962515868701
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  60 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A088955.P6916602962515868701

namespace A088955

/-- `p?[60*n+1]` -/
def P6916602962515868701.Spec : Prop :=
  ∀ n, (P6916602962515868701.a n : ℤ) = A088955 (n + 1)

end A088955

/-! ## A088955.P5659789190299479490

`or(1, p?[or(1, 60*n)])`
-/

namespace A088955.P5659789190299479490
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (60 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A088955.P5659789190299479490

namespace A088955

/-- `or(1, p?[or(1, 60*n)])` -/
def P5659789190299479490.Spec : Prop :=
  ∀ n, (P5659789190299479490.a n : ℤ) = A088955 (n + 1)

end A088955

/-! ## A088955.P5036736118129119655

`∩[A030430(n+1), A243188(n+1)]`
-/

namespace A088955.P5036736118129119655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243188 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088955.P5036736118129119655

namespace A088955

/-- `∩[A030430(n+1), A243188(n+1)]` -/
def P5036736118129119655.Spec : Prop :=
  ∀ n, (P5036736118129119655.a n : ℤ) = A088955 (n + 1)

end A088955

/-! ## A088955.P14218296153613670585

`∩[A008846(n+1), A132230(n+1)]`
-/

namespace A088955.P14218296153613670585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008846 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132230 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088955.P14218296153613670585

namespace A088955

/-- `∩[A008846(n+1), A132230(n+1)]` -/
def P14218296153613670585.Spec : Prop :=
  ∀ n, (P14218296153613670585.a n : ℤ) = A088955 (n + 1)

end A088955

/-! ## A088955.P10750357589393976171

`∩[A033212(n+1), A141881(n+1)]`
-/

namespace A088955.P10750357589393976171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033212 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141881 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088955.P10750357589393976171

namespace A088955

/-- `∩[A033212(n+1), A141881(n+1)]` -/
def P10750357589393976171.Spec : Prop :=
  ∀ n, (P10750357589393976171.a n : ℤ) = A088955 (n + 1)

end A088955

/-! ## A088955.P7583294059470457460

`∩[A030430(n+1), A068228(n+1)]`
-/

namespace A088955.P7583294059470457460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068228 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088955.P7583294059470457460

namespace A088955

/-- `∩[A030430(n+1), A068228(n+1)]` -/
def P7583294059470457460.Spec : Prop :=
  ∀ n, (P7583294059470457460.a n : ℤ) = A088955 (n + 1)

end A088955

/-! ## A088955.P18366948080941260525

`∩[A068228(n+1), A132230(n+1)]`
-/

namespace A088955.P18366948080941260525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068228 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132230 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088955.P18366948080941260525

namespace A088955

/-- `∩[A068228(n+1), A132230(n+1)]` -/
def P18366948080941260525.Spec : Prop :=
  ∀ n, (P18366948080941260525.a n : ℤ) = A088955 (n + 1)

end A088955

/-! ## A088955.P6528978874963174059

`∩[A068228(n+1), A141881(n+1)]`
-/

namespace A088955.P6528978874963174059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068228 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141881 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088955.P6528978874963174059

namespace A088955

/-- `∩[A068228(n+1), A141881(n+1)]` -/
def P6528978874963174059.Spec : Prop :=
  ∀ n, (P6528978874963174059.a n : ℤ) = A088955 (n + 1)

end A088955

/-! ## A088955.P8530254102679121121

`∩[A068228(n+1), A179446(n+1)]`
-/

namespace A088955.P8530254102679121121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068228 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179446 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088955.P8530254102679121121

namespace A088955

/-- `∩[A068228(n+1), A179446(n+1)]` -/
def P8530254102679121121.Spec : Prop :=
  ∀ n, (P8530254102679121121.a n : ℤ) = A088955 (n + 1)

end A088955

/-! ## A088955.P16281735982118213587

`∩[A033205(n+1), A132230(n+1)]`
-/

namespace A088955.P16281735982118213587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033205 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132230 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088955.P16281735982118213587

namespace A088955

/-- `∩[A033205(n+1), A132230(n+1)]` -/
def P16281735982118213587.Spec : Prop :=
  ∀ n, (P16281735982118213587.a n : ℤ) = A088955 (n + 1)

end A088955

/-! ## A088955.P16207449881676126357

`∩[A216815(n+1), A132230(n+1)]`
-/

namespace A088955.P16207449881676126357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216815 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132230 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088955.P16207449881676126357

namespace A088955

/-- `∩[A216815(n+1), A132230(n+1)]` -/
def P16207449881676126357.Spec : Prop :=
  ∀ n, (P16207449881676126357.a n : ℤ) = A088955 (n + 1)

end A088955

/-! ## A088955.P15400104017573398606

`∩[A068228(n+1), A132240(n+1)]`
-/

namespace A088955.P15400104017573398606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068228 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132240 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088955.P15400104017573398606

namespace A088955

/-- `∩[A068228(n+1), A132240(n+1)]` -/
def P15400104017573398606.Spec : Prop :=
  ∀ n, (P15400104017573398606.a n : ℤ) = A088955 (n + 1)

end A088955

/-! ## A088955.P16630921470999684739

`∩[A107152(n+1), A132240(n+1)]`
-/

namespace A088955.P16630921470999684739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107152 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132240 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088955.P16630921470999684739

namespace A088955

/-- `∩[A107152(n+1), A132240(n+1)]` -/
def P16630921470999684739.Spec : Prop :=
  ∀ n, (P16630921470999684739.a n : ℤ) = A088955 (n + 1)

end A088955

/-! ## A088955.P17233879216268844741

`∩[A132240(n+1), A141881(n+1)]`
-/

namespace A088955.P17233879216268844741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132240 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141881 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088955.P17233879216268844741

namespace A088955

/-- `∩[A132240(n+1), A141881(n+1)]` -/
def P17233879216268844741.Spec : Prop :=
  ∀ n, (P17233879216268844741.a n : ℤ) = A088955 (n + 1)

end A088955

/-!
# A088956: Triangle, read by rows, of coefficients of the hyperbinomial transform.

The programs for A088956, the canonical program `A088956.P13853035338565321553` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A088956 has offset 0).

The definition of A088956 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A088956.P13853035338565321553

`(row(n)-col(n)+1)^(row(n)-col(n)-1)*C(row(n), col(n))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A088956

/-- `(row(n)-col(n)+1)^(row(n)-col(n)-1)*C(row(n), col(n))` -/
def P13853035338565321553.Spec : Prop :=
  ∀ n, P13853035338565321553.a n = (A088956 n : ℚ)

end A088956

/-! ## A088956.P13256786022138385286

`A095890(C(row(n)+1, 2)+col(n)+1)*A007318(C(row(n)+1, 2)+col(n))/(row(n)-col(n)+1)`
-/

namespace A088956.P13256786022138385286
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A095890 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + (SequenceMachineLib.triCol n + 1)) * A007318 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n) : ℚ) / ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1 : ℚ)

end

end A088956.P13256786022138385286

namespace A088956

/-- `A095890(C(row(n)+1, 2)+col(n)+1)*A007318(C(row(n)+1, 2)+col(n))/(row(n)-col(n)+1)` -/
def P13256786022138385286.Spec : Prop :=
  ∀ n, P13256786022138385286.a n = (A088956 n : ℚ)

end A088956

/-! ## A088956.P3423981790414895056

`A000272(A004736(1+n))*A007318(n)`
-/

namespace A088956.P3423981790414895056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000272 (A004736 (1 + n)).toNat * A007318 n

end

end A088956.P3423981790414895056

namespace A088956

/-- `A000272(A004736(1+n))*A007318(n)` -/
def P3423981790414895056.Spec : Prop :=
  ∀ n, P3423981790414895056.a n = A088956 n

end A088956

/-! ## A088956.P6143613126856997486

`abs(A108086(n))*A000272(A004736(n+1))`
-/

namespace A088956.P6143613126856997486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A108086 n| * A000272 (A004736 (n + 1)).toNat

end

end A088956.P6143613126856997486

namespace A088956

/-- `abs(A108086(n))*A000272(A004736(n+1))` -/
def P6143613126856997486.Spec : Prop :=
  ∀ n, P6143613126856997486.a n = A088956 n

end A088956

/-! ## A088956.P10115760577616634939

`abs(A000272(A004736(n+1))*A130595(n))`
-/

namespace A088956.P10115760577616634939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000272 (A004736 (n + 1)).toNat * A130595 n|

end

end A088956.P10115760577616634939

namespace A088956

/-- `abs(A000272(A004736(n+1))*A130595(n))` -/
def P10115760577616634939.Spec : Prop :=
  ∀ n, P10115760577616634939.a n = A088956 n

end A088956

/-! ## A088956.P7045512085508318585

`sqrt(A008459(n))*A000272(A004736(n+1))`
-/

namespace A088956.P7045512085508318585
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008459 n : ℝ) * (A000272 (A004736 (n + 1)).toNat : ℝ)

end

end A088956.P7045512085508318585

namespace A088956

/-- `sqrt(A008459(n))*A000272(A004736(n+1))` -/
def P7045512085508318585.Spec : Prop :=
  ∀ n, P7045512085508318585.a n = (A088956 n : ℝ)

end A088956

/-! ## A088956.P9654824909935343376

`Δ[A102363(n)]*A000272(A004736(n+1))`
-/

namespace A088956.P9654824909935343376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000272 (A004736 (n + 1)).toNat

end

end A088956.P9654824909935343376

namespace A088956

/-- `Δ[A102363(n)]*A000272(A004736(n+1))` -/
def P9654824909935343376.Spec : Prop :=
  ∀ n, P9654824909935343376.a n = A088956 n

end A088956

/-! ## A088956.P4515565166113063140

`A185390(n)/A000312(A002262(n))`
-/

namespace A088956.P4515565166113063140
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A185390 n : ℚ) / (A000312 (A002262 n).toNat : ℚ)

end

end A088956.P4515565166113063140

namespace A088956

/-- `A185390(n)/A000312(A002262(n))` -/
def P4515565166113063140.Spec : Prop :=
  ∀ n, P4515565166113063140.a n = (A088956 n : ℚ)

end A088956

/-!
# A088957: Hyperbinomial transform of the sequence of 1's.

The programs for A088957, the canonical program `A088957.P15337111441079056964` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A088957 has offset 0).

The definition of A088957 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A088957.P15337111441079056964

`∑{#}[n, (n-#+1)^(n-#-1)*C(n, #)]`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A088957

/-- `∑{#}[n, (n-#+1)^(n-#-1)*C(n, #)]` -/
def P15337111441079056964.Spec : Prop :=
  ∀ n, P15337111441079056964.a n = (A088957 n : ℚ)

end A088957

/-! ## A088957.P542372269899932739

`∑{#}[n, C(n, #)*(#+1)^(#-1)]`
-/

namespace A088957.P542372269899932739
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℚ) * (k + 1 : ℚ) ^ ((k : ℤ) - 1 : ℤ)

end

end A088957.P542372269899932739

namespace A088957

/-- `∑{#}[n, C(n, #)*(#+1)^(#-1)]` -/
def P542372269899932739.Spec : Prop :=
  ∀ n, P542372269899932739.a n = (A088957 n : ℚ)

end A088957

/-! ## A088957.P12027591788983778359

`∑{#}[n, n!/(#!*(n-#)!)*(#+1)^(#-1)]`
-/

namespace A088957.P12027591788983778359
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.factorial n : ℚ) / (Nat.factorial k * Nat.factorial ((n : ℤ) - (k : ℤ)).toNat : ℚ) * (k + 1 : ℚ) ^ ((k : ℤ) - 1 : ℤ)

end

end A088957.P12027591788983778359

namespace A088957

/-- `∑{#}[n, n!/(#!*(n-#)!)*(#+1)^(#-1)]` -/
def P12027591788983778359.Spec : Prop :=
  ∀ n, P12027591788983778359.a n = (A088957 n : ℚ)

end A088957

/-! ## A088957.P13559294681658312200

`Δ[A270593(n)]`
-/

namespace A088957.P13559294681658312200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270593 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A088957.P13559294681658312200

namespace A088957

/-- `Δ[A270593(n)]` -/
def P13559294681658312200.Spec : Prop :=
  ∀ n, P13559294681658312200.a n = A088957 n

end A088957

/-! ## A088957.P3915081722295229076

`A144303(∑[n+2]-1)`
-/

namespace A088957.P3915081722295229076
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144303 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A088957.P3915081722295229076

namespace A088957

/-- `A144303(∑[n+2]-1)` -/
def P3915081722295229076.Spec : Prop :=
  ∀ n, P3915081722295229076.a n = A088957 n

end A088957

/-! ## A088957.P5831785643521633208

`record[A144303(A056847(n)+n)]`
-/

namespace A088957.P5831785643521633208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144303 (A056847 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088957.P5831785643521633208

namespace A088957

/-- `record[A144303(A056847(n)+n)]` -/
def P5831785643521633208.Spec : Prop :=
  ∀ n, P5831785643521633208.a n = A088957 n

end A088957

/-! ## A088957.P17485120496167236230

`record[A144303(A114327(n)+n)]`
-/

namespace A088957.P17485120496167236230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144303 (A114327 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088957.P17485120496167236230

namespace A088957

/-- `record[A144303(A114327(n)+n)]` -/
def P17485120496167236230.Spec : Prop :=
  ∀ n, P17485120496167236230.a n = A088957 n

end A088957

/-! ## A088957.P11777154132870002360

`A270593(n+1)-A270593(n)`
-/

namespace A088957.P11777154132870002360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270593 (n + 1) - A270593 n

end

end A088957.P11777154132870002360

namespace A088957

/-- `A270593(n+1)-A270593(n)` -/
def P11777154132870002360.Spec : Prop :=
  ∀ n, P11777154132870002360.a n = A088957 n

end A088957

/-! ## A088957.P8849183970716956877

`record[A144303(A004489(n+1)+n)]`
-/

namespace A088957.P8849183970716956877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144303 (A004489 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088957.P8849183970716956877

namespace A088957

/-- `record[A144303(A004489(n+1)+n)]` -/
def P8849183970716956877.Spec : Prop :=
  ∀ n, P8849183970716956877.a n = A088957 n

end A088957

/-! ## A088957.P5323448812001897162

`record[A144303(n)/A144303(n+1)]`
-/

namespace A088957.P5323448812001897162
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144303 n : ℚ) / (A144303 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088957.P5323448812001897162

namespace A088957

/-- `record[A144303(n)/A144303(n+1)]` -/
def P5323448812001897162.Spec : Prop :=
  ∀ n, P5323448812001897162.a n = (A088957 n : ℚ)

end A088957

/-!
# A088958: Numbers n such that 60*n+1 is prime.

The programs for A088958, the canonical program `A088958.P13027518788364127214` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A088958 has offset 1).

The definition of A088958 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A088955, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A088958.P13027518788364127214

`(A088955(n+1)-1)/60`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A088958

/-- `(A088955(n+1)-1)/60` -/
def P13027518788364127214.Spec : Prop :=
  ∀ n, P13027518788364127214.a n = (A088958 (n + 1) : ℚ)

end A088958

/-! ## A088958.P3328631186952808806

`(A000040(A090605(n+1))-1)/60`
-/

namespace A088958.P3328631186952808806
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (A090605 (n + 1)).toNat - 1 : ℚ) / 60

end

end A088958.P3328631186952808806

namespace A088958

/-- `(A000040(A090605(n+1))-1)/60` -/
def P3328631186952808806.Spec : Prop :=
  ∀ n, P3328631186952808806.a n = (A088958 (n + 1) : ℚ)

end A088958

/-! ## A088958.P3911071239276445566

`floor(A088955(1+n)/60)`
-/

namespace A088958.P3911071239276445566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A088955 (1 + n) : ℚ) / 60⌋

end

end A088958.P3911071239276445566

namespace A088958

/-- `floor(A088955(1+n)/60)` -/
def P3911071239276445566.Spec : Prop :=
  ∀ n, P3911071239276445566.a n = A088958 (n + 1)

end A088958

/-! ## A088958.P6972243583571473576

`floor(p?[a(n-1)+60]/60)` with `a(0)=1`
-/

namespace A088958.P6972243583571473576
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + 60

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℚ) / 60⌋

end

end A088958.P6972243583571473576

namespace A088958

/-- `floor(p?[a(n-1)+60]/60)` -/
def P6972243583571473576.Spec : Prop :=
  ∀ n, P6972243583571473576.a n = A088958 (n + 1)

end A088958

/-! ## A088958.P6688506323166957904

`eq[1, A237053(A249674(n))]`
-/

namespace A088958.P6688506323166957904
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237053 (A249674 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A088958.P6688506323166957904

namespace A088958

/-- `eq[1, A237053(A249674(n))]` -/
def P6688506323166957904.Spec : Prop :=
  ∀ n, (P6688506323166957904.a n : ℤ) = A088958 (n + 1)

end A088958

/-! ## A088958.P11917279128978193580

`lt[A237053(A249674(n)), A040000(n)]`
-/

namespace A088958.P11917279128978193580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237053 (A249674 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A088958.P11917279128978193580

namespace A088958

/-- `lt[A237053(A249674(n)), A040000(n)]` -/
def P11917279128978193580.Spec : Prop :=
  ∀ n, (P11917279128978193580.a n : ℤ) = A088958 (n + 1)

end A088958

/-! ## A088958.P6524022135633596807

`eq[2, A305973(A249674(n)+1)]`
-/

namespace A088958.P6524022135633596807
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305973 (A249674 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A088958.P6524022135633596807

namespace A088958

/-- `eq[2, A305973(A249674(n)+1)]` -/
def P6524022135633596807.Spec : Prop :=
  ∀ n, (P6524022135633596807.a n : ℤ) = A088958 (n + 1)

end A088958

/-! ## A088958.P18076952670682378971

`eq[2, A305973(A248572(n)+n)]`
-/

namespace A088958.P18076952670682378971
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305973 (A248572 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A088958.P18076952670682378971

namespace A088958

/-- `eq[2, A305973(A248572(n)+n)]` -/
def P18076952670682378971.Spec : Prop :=
  ∀ n, (P18076952670682378971.a n : ℤ) = A088958 (n + 1)

end A088958

/-! ## A088958.P4144534236126268164

`eq[1, A091088(6*n)]`
-/

namespace A088958.P4144534236126268164
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091088 (6 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A088958.P4144534236126268164

namespace A088958

/-- `eq[1, A091088(6*n)]` -/
def P4144534236126268164.Spec : Prop :=
  ∀ n, (P4144534236126268164.a n : ℤ) = A088958 (n + 1)

end A088958

/-! ## A088958.P6407907352454686523

`eq[1, A001222(60*n+1)]`
-/

namespace A088958.P6407907352454686523
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (60 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A088958.P6407907352454686523

namespace A088958

/-- `eq[1, A001222(60*n+1)]` -/
def P6407907352454686523.Spec : Prop :=
  ∀ n, (P6407907352454686523.a n : ℤ) = A088958 (n + 1)

end A088958

/-! ## A088958.P16134836158311984949

`eq[2, A000005(60*n+1)]`
-/

namespace A088958.P16134836158311984949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (60 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A088958.P16134836158311984949

namespace A088958

/-- `eq[2, A000005(60*n+1)]` -/
def P16134836158311984949.Spec : Prop :=
  ∀ n, (P16134836158311984949.a n : ℤ) = A088958 (n + 1)

end A088958

/-! ## A088958.P2434506403661306261

`eq[A057427(n), A068695(A008458(n))]`
-/

namespace A088958.P2434506403661306261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068695 (A008458 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A088958.P2434506403661306261

namespace A088958

/-- `eq[A057427(n), A068695(A008458(n))]` -/
def P2434506403661306261.Spec : Prop :=
  ∀ n, (P2434506403661306261.a n : ℤ) = A088958 (n + 1)

end A088958

/-! ## A088958.P1517014599523603893

`eq[1, A211173(30*n)]`
-/

namespace A088958.P1517014599523603893
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211173 (30 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A088958.P1517014599523603893

namespace A088958

/-- `eq[1, A211173(30*n)]` -/
def P1517014599523603893.Spec : Prop :=
  ∀ n, (P1517014599523603893.a n : ℤ) = A088958 (n + 1)

end A088958

/-!
# A088959: Lowest numbers which are d-Pythagorean decomposable, i.e., square is expressible as sum of two positive squares in more ways than for any smaller number.

The programs for A088959, there is no canonical definition to state claims against.
-/

/-! ## A088959.P13857106903101450704

`A006339(A088111(n+1))`
-/

namespace A088959.P13857106903101450704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006339 (A088111 (n + 1)).toNat

end

end A088959.P13857106903101450704

/-! ## A088959.P13050780262175119730

`A071340(∑[2^n])`
-/

namespace A088959.P13050780262175119730
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071340 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A088959.P13050780262175119730

/-! ## A088959.P14691525699037415086

`filter[A071383(n+1), A144609(#)]`
-/

namespace A088959.P14691525699037415086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071383 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A144609 (f1 j).toNat = 1) n)

end

end A088959.P14691525699037415086

/-!
# A088960: Triangle read by rows: T(n,k) = number of configurations of k non-attacking bishops on the white squares of an n X n chessboard (for n even, 0 <= k < n).

The programs for A088960, there is no canonical definition to state claims against.
-/

/-! ## A088960.P7905153418514359913

`A274106(round(sqrt(n))²+n+1)`
-/

namespace A088960.P7905153418514359913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274106 (SequenceMachineLib.roundAway (Real.sqrt (n : ℝ)) ^ 2 + (n + 1 : ℤ)).toNat

end

end A088960.P7905153418514359913

/-! ## A088960.P8015563870524785093

`A274105(A007607(n+1)+1)`
-/

namespace A088960.P8015563870524785093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274105 (A007607 (n + 1) + 1).toNat

end

end A088960.P8015563870524785093

/-!
# A088962: Values of n that generate Generalized Gaussian-Mersenne primes (see below).

The programs for A088962, there is no canonical definition to state claims against.
-/

/-! ## A088962.P3030133786293683149

`lt[A002260(A210565(3*n+1)), n]`
-/

namespace A088962.P3030133786293683149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (A210565 (3 * n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A088962.P3030133786293683149

/-! ## A088962.P10570801089822354789

`lt[A238086(A302998(3*n)), A000603(n)]`
-/

namespace A088962.P10570801089822354789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238086 (A302998 (3 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000603 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A088962.P10570801089822354789

/-! ## A088962.P8544054146328476842

`lt[A238086(A302998(3*n)), A061819(n+1)]`
-/

namespace A088962.P8544054146328476842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238086 (A302998 (3 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061819 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A088962.P8544054146328476842

/-! ## A088962.P86643614275130280

`lt[A351895(A219924(3*n)), A351897(n+2)]`
-/

namespace A088962.P86643614275130280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351895 (A219924 (3 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351897 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A088962.P86643614275130280

/-! ## A088962.P9919020474661897845

`lt[A126286(A126277(3*(n+1))), A126281(n+1)]`
-/

namespace A088962.P9919020474661897845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126286 (A126277 (3 * (n + 1))).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126281 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A088962.P9919020474661897845

/-!
# A088963: Primes p such that 5p is the hypotenuse belonging to two prime-free primitive Pythagorean triples.

The programs for A088963, there is no canonical definition to state claims against.
-/

/-! ## A088963.P6760975775627329395

`A002313(lt[5, A274709(3*n)])`
-/

namespace A088963.P6760975775627329395
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274709 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A088963.P6760975775627329395

/-! ## A088963.P10891582593878877998

`A002144(lt[A276401(n+3), A062880(2*n+1)])`
-/

namespace A088963.P10891582593878877998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276401 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062880 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002144 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A088963.P10891582593878877998

/-! ## A088963.P2155702617465933694

`∩[A110134(n+1), A164318(n+1)]`
-/

namespace A088963.P2155702617465933694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110134 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164318 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088963.P2155702617465933694

/-! ## A088963.P5526530600586676972

`∩[A088184(n+1), A363750(n+1)]`
-/

namespace A088963.P5526530600586676972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088184 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363750 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088963.P5526530600586676972

/-!
# A088964: Number of solutions to x^2 == 2y^2 (mod n).

The programs for A088964, there is no canonical definition to state claims against.
-/

/-! ## A088964.P16093215807535563375

`2*A331996(n+1)-A062775(n+1)`
-/

namespace A088964.P16093215807535563375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A331996 (n + 1) - A062775 (n + 1)

end

end A088964.P16093215807535563375

/-! ## A088964.P10888360743842186119

`A004277(A331996(n+1))-A062775(n+1)`
-/

namespace A088964.P10888360743842186119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A331996 (n + 1)).toNat - A062775 (n + 1)

end

end A088964.P10888360743842186119

/-! ## A088964.P6111097707797946165

`A004277(A331996(n+1))-A038712(A000188(n+1))*A087687(n+1)`
-/

namespace A088964.P6111097707797946165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A331996 (n + 1)).toNat - A038712 (A000188 (n + 1)).toNat * A087687 (n + 1)

end

end A088964.P6111097707797946165

/-! ## A088964.P8814087479106072279

`A004277(A331996(n+1))-A059905(A038712(n+1))*A087687(n+1)`
-/

namespace A088964.P8814087479106072279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A331996 (n + 1)).toNat - A059905 (A038712 (n + 1)).toNat * A087687 (n + 1)

end

end A088964.P8814087479106072279

/-! ## A088964.P2888783942305496780

`A331996(2*(n+1))%(2*(n+1))`
-/

namespace A088964.P2888783942305496780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A331996 (2 * (n + 1))) (2 * (n + 1) : ℤ)

end

end A088964.P2888783942305496780

/-!
# A088965: Number of solutions to x^2 + 2y^2 == 1 (mod n).

The programs for A088965, there is no canonical definition to state claims against.
-/

/-! ## A088965.P12806110221908278305

`gcd(A086932(A288364(n)), A089002(n+1))`
-/

namespace A088965.P12806110221908278305
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A086932 (A288364 n).toNat) (A089002 (n + 1))

end

end A088965.P12806110221908278305

/-! ## A088965.P18413788215449722757

`A395751(A342447(n+3))*A395769(n+1)`
-/

namespace A088965.P18413788215449722757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395751 (A342447 (n + 3)).toNat * A395769 (n + 1)

end

end A088965.P18413788215449722757

/-!
# A088966: Numbers k such that A007947(k) = A007947(m+1) and A007947(m) = A007947(k+1), where k > m.

The programs for A088966, there is no canonical definition to state claims against.
-/

/-! ## A088966.P8937833889708114997

`A049068(4^n)`
-/

namespace A088966.P8937833889708114997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049068 (4 ^ n)

end

end A088966.P8937833889708114997

/-! ## A088966.P990775126431313970

`A112594(4^n)`
-/

namespace A088966.P990775126431313970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112594 (4 ^ n)

end

end A088966.P990775126431313970

/-!
# A088967: Numbers n such that n+9 is a prime.

The programs for A088967, the canonical program `A088967.P975798610123419620` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A088967 has offset 1).

The definition of A088967 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A088967.P975798610123419620

`p?[2*n+9]-9`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A088967

/-- `p?[2*n+9]-9` -/
def P975798610123419620.Spec : Prop :=
  ∀ n, P975798610123419620.a n = A088967 (n + 1)

theorem P975798610123419620.correct : P975798610123419620.Spec := by
  intro n
  simp only [A088967, Nat.add_sub_cancel]

end A088967

/-! ## A088967.P12574911729775774710

`A172407(1+n)+1`
-/

namespace A088967.P12574911729775774710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172407 (1 + n) + 1

end

end A088967.P12574911729775774710

namespace A088967

/-- `A172407(1+n)+1` -/
def P12574911729775774710.Spec : Prop :=
  ∀ n, P12574911729775774710.a n = A088967 (n + 1)

end A088967

/-! ## A088967.P13638171467895445026

`2*A155722(1+n)`
-/

namespace A088967.P13638171467895445026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A155722 (1 + n)

end

end A088967.P13638171467895445026

namespace A088967

/-- `2*A155722(1+n)` -/
def P13638171467895445026.Spec : Prop :=
  ∀ n, P13638171467895445026.a n = A088967 (n + 1)

end A088967

/-! ## A088967.P7500167221324185565

`A156037(n+5)-8`
-/

namespace A088967.P7500167221324185565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156037 (n + 5) - 8

end

end A088967.P7500167221324185565

namespace A088967

/-- `A156037(n+5)-8` -/
def P7500167221324185565.Spec : Prop :=
  ∀ n, P7500167221324185565.a n = A088967 (n + 1)

end A088967

/-! ## A088967.P5526578205387644051

`∑[A001223(n+4)]-2`
-/

namespace A088967.P5526578205387644051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A088967.P5526578205387644051

namespace A088967

/-- `∑[A001223(n+4)]-2` -/
def P5526578205387644051.Spec : Prop :=
  ∀ n, P5526578205387644051.a n = A088967 (n + 1)

end A088967

/-! ## A088967.P3420231746630572543

`Δ[A007504(n+4)]-9`
-/

namespace A088967.P3420231746630572543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 9

end

end A088967.P3420231746630572543

namespace A088967

/-- `Δ[A007504(n+4)]-9` -/
def P3420231746630572543.Spec : Prop :=
  ∀ n, P3420231746630572543.a n = A088967 (n + 1)

end A088967

/-! ## A088967.P3434982124874868440

`2*(A101448(n+1)+1)`
-/

namespace A088967.P3434982124874868440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A101448 (n + 1) + 1)

end

end A088967.P3434982124874868440

namespace A088967

/-- `2*(A101448(n+1)+1)` -/
def P3434982124874868440.Spec : Prop :=
  ∀ n, P3434982124874868440.a n = A088967 (n + 1)

end A088967

/-! ## A088967.P1566552291529597188

`A155722(n+1)+A155722(n+1)`
-/

namespace A088967.P1566552291529597188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155722 (n + 1) + A155722 (n + 1)

end

end A088967.P1566552291529597188

namespace A088967

/-- `A155722(n+1)+A155722(n+1)` -/
def P1566552291529597188.Spec : Prop :=
  ∀ n, P1566552291529597188.a n = A088967 (n + 1)

end A088967

/-! ## A088967.P2003300039482489491

`A086304(n+2)-3`
-/

namespace A088967.P2003300039482489491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086304 (n + 2) - 3

end

end A088967.P2003300039482489491

namespace A088967

/-- `A086304(n+2)-3` -/
def P2003300039482489491.Spec : Prop :=
  ∀ n, P2003300039482489491.a n = A088967 (n + 1)

end A088967

/-! ## A088967.P6761540249567296566

`A140461(n+2)-9`
-/

namespace A088967.P6761540249567296566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140461 (n + 2) - 9

end

end A088967.P6761540249567296566

namespace A088967

/-- `A140461(n+2)-9` -/
def P6761540249567296566.Spec : Prop :=
  ∀ n, P6761540249567296566.a n = A088967 (n + 1)

end A088967

/-! ## A088967.P12783963464564530192

`2*(A105760(n+2)-1)`
-/

namespace A088967.P12783963464564530192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A105760 (n + 2) - 1)

end

end A088967.P12783963464564530192

namespace A088967

/-- `2*(A105760(n+2)-1)` -/
def P12783963464564530192.Spec : Prop :=
  ∀ n, P12783963464564530192.a n = A088967 (n + 1)

end A088967

/-! ## A088967.P251293715358252110

`A105760(n+2)+A101448(n+1)`
-/

namespace A088967.P251293715358252110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105760 (n + 2) + A101448 (n + 1)

end

end A088967.P251293715358252110

namespace A088967

/-- `A105760(n+2)+A101448(n+1)` -/
def P251293715358252110.Spec : Prop :=
  ∀ n, P251293715358252110.a n = A088967 (n + 1)

end A088967

/-! ## A088967.P5944317729923072233

`A172367(n+3)-5`
-/

namespace A088967.P5944317729923072233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172367 (n + 3) - 5

end

end A088967.P5944317729923072233

namespace A088967

/-- `A172367(n+3)-5` -/
def P5944317729923072233.Spec : Prop :=
  ∀ n, P5944317729923072233.a n = A088967 (n + 1)

end A088967

/-! ## A088967.P16263751916580064958

`A004139(n+3)-9`
-/

namespace A088967.P16263751916580064958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 3) - 9

end

end A088967.P16263751916580064958

namespace A088967

/-- `A004139(n+3)-9` -/
def P16263751916580064958.Spec : Prop :=
  ∀ n, P16263751916580064958.a n = A088967 (n + 1)

end A088967

/-! ## A088967.P16439468791438867575

`A215848(n+3)-9`
-/

namespace A088967.P16439468791438867575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (n + 3) - 9

end

end A088967.P16439468791438867575

namespace A088967

/-- `A215848(n+3)-9` -/
def P16439468791438867575.Spec : Prop :=
  ∀ n, P16439468791438867575.a n = A088967 (n + 1)

end A088967

/-! ## A088967.P7064892818221570393

`2*(A089038(n+3)-2)`
-/

namespace A088967.P7064892818221570393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A089038 (n + 3) - 2)

end

end A088967.P7064892818221570393

namespace A088967

/-- `2*(A089038(n+3)-2)` -/
def P7064892818221570393.Spec : Prop :=
  ∀ n, P7064892818221570393.a n = A088967 (n + 1)

end A088967

/-! ## A088967.P8260769946253175267

`∑[A135732(n+3)]+n-1`
-/

namespace A088967.P8260769946253175267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135732 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ((n : ℤ) - 1)

end

end A088967.P8260769946253175267

namespace A088967

/-- `∑[A135732(n+3)]+n-1` -/
def P8260769946253175267.Spec : Prop :=
  ∀ n, P8260769946253175267.a n = A088967 (n + 1)

end A088967

/-! ## A088967.P13609615508076394350

`A045319(n+4)-9`
-/

namespace A088967.P13609615508076394350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 4) - 9

end

end A088967.P13609615508076394350

namespace A088967

/-- `A045319(n+4)-9` -/
def P13609615508076394350.Spec : Prop :=
  ∀ n, P13609615508076394350.a n = A088967 (n + 1)

end A088967

/-! ## A088967.P5387937087089099826

`2*(A008507(A020705(n))+n)`
-/

namespace A088967.P5387937087089099826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A008507 (A020705 n).toNat + (n : ℤ))

end

end A088967.P5387937087089099826

namespace A088967

/-- `2*(A008507(A020705(n))+n)` -/
def P5387937087089099826.Spec : Prop :=
  ∀ n, P5387937087089099826.a n = A088967 (n + 1)

end A088967

/-! ## A088967.P5847744314298902197

`A000040(n+5)-9`
-/

namespace A088967.P5847744314298902197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 5) - 9

end

end A088967.P5847744314298902197

namespace A088967

/-- `A000040(n+5)-9` -/
def P5847744314298902197.Spec : Prop :=
  ∀ n, P5847744314298902197.a n = A088967 (n + 1)

end A088967

/-!
# A088971: Number of twin prime pairs between consecutive prime-indexed primes of order 3. The bounds are included in the calculation.

The programs for A088971, there is no canonical definition to state claims against.
-/

/-! ## A088971.P12280710091469757136

`Δ[A071538(A290641(A038580(n+1)))]`
-/

namespace A088971.P12280710091469757136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071538 (A290641 (A038580 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A088971.P12280710091469757136

/-!
# A088973: Number of twin prime pairs between consecutive prime-indexed primes of order 4. The bounds are included in the calculation.

The programs for A088973, there is no canonical definition to state claims against.
-/

/-! ## A088973.P6992916695772816200

`Δ[A071538(A049203(n+1)-1)]`
-/

namespace A088973.P6992916695772816200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071538 (A049203 (n + 1) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A088973.P6992916695772816200

/-!
# A088977: Side of primitive equilateral triangle with prime cevian p=A002476(n) cutting an edge into two integral parts.

The programs for A088977, there is no canonical definition to state claims against.
-/

/-! ## A088977.P12090412226724825939

`A088241(n+1)*A088298(A187829(n+1))`
-/

namespace A088977.P12090412226724825939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088241 (n + 1) * A088298 (A187829 (n + 1)).toNat

end

end A088977.P12090412226724825939

/-! ## A088977.P7292853298859857369

`A088298(A187829(n+1))*A205787(p?[3*n+1])`
-/

namespace A088977.P7292853298859857369
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088298 (A187829 (n + 1)).toNat * A205787 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A088977.P7292853298859857369

/-! ## A088977.P15900107243693911981

`A088241(A187829(n+1))*A212285(p?[3*n+1])`
-/

namespace A088977.P15900107243693911981
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088241 (A187829 (n + 1)).toNat * A212285 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A088977.P15900107243693911981

/-! ## A088977.P1570283038200157795

`A088241(A187829(n+1))*A212286(p?[3*n+1])`
-/

namespace A088977.P1570283038200157795
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088241 (A187829 (n + 1)).toNat * A212286 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A088977.P1570283038200157795

/-! ## A088977.P14649269258839856863

`A088241(n+1)%A039687(n+1)*A088298(n+1)`
-/

namespace A088977.P14649269258839856863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A088241 (n + 1)) (A039687 (n + 1)) * A088298 (n + 1)

end

end A088977.P14649269258839856863

/-!
# A088978: Number of Pythagorean triangles having the n-th prime prime(n) as one of their sides.

The programs for A088978, the canonical program `A088978.P17397238697245219106` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A088978 has offset 1).

The definition of A088978 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A088978.P8159386007829455600

`log2(gcd(4, A006093(n+1)))`
-/

namespace A088978.P8159386007829455600
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Int.gcd 4 (A006093 (n + 1)) : ℝ)

end

end A088978.P8159386007829455600

namespace A088978

/-- `log2(gcd(4, A006093(n+1)))` -/
def P8159386007829455600.Spec : Prop :=
  ∀ n, P8159386007829455600.a n = (A088978 (n + 1) : ℝ)

end A088978

/-! ## A088978.P1015069712580510087

`ceil(root(A023506(1+n), 5))`
-/

namespace A088978.P1015069712580510087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A023506 (1 + n) : ℝ) ^ (1 / (5 : ℝ))⌉

end

end A088978.P1015069712580510087

namespace A088978

/-- `ceil(root(A023506(1+n), 5))` -/
def P1015069712580510087.Spec : Prop :=
  ∀ n, P1015069712580510087.a n = A088978 (n + 1)

end A088978

/-! ## A088978.P3536491225738523685

`ceil(sqrt(sqrt(A023579(n+1))))`
-/

namespace A088978.P3536491225738523685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (Real.sqrt (A023579 (n + 1) : ℝ))⌉

end

end A088978.P3536491225738523685

namespace A088978

/-- `ceil(sqrt(sqrt(A023579(n+1))))` -/
def P3536491225738523685.Spec : Prop :=
  ∀ n, P3536491225738523685.a n = A088978 (n + 1)

end A088978

/-! ## A088978.P17397238697245219106

`col(A039702(n+1)+4)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A088978

/-- `col(A039702(n+1)+4)` -/
def P17397238697245219106.Spec : Prop :=
  ∀ n, (P17397238697245219106.a n : ℤ) = A088978 (n + 1)

theorem P17397238697245219106.correct : P17397238697245219106.Spec := by
  intro n
  simp only [A088978, Nat.add_sub_cancel]

end A088978

/-! ## A088978.P3321873266580719877

`row(A040976(n+1)%4)`
-/

namespace A088978.P3321873266580719877
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Int.tmod (A040976 (n + 1)) 4).toNat

end

end A088978.P3321873266580719877

namespace A088978

/-- `row(A040976(n+1)%4)` -/
def P3321873266580719877.Spec : Prop :=
  ∀ n, (P3321873266580719877.a n : ℤ) = A088978 (n + 1)

end A088978

/-! ## A088978.P10231283355653811039

`row(A052147(n+1)%4)`
-/

namespace A088978.P10231283355653811039
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Int.tmod (A052147 (n + 1)) 4).toNat

end

end A088978.P10231283355653811039

namespace A088978

/-- `row(A052147(n+1)%4)` -/
def P10231283355653811039.Spec : Prop :=
  ∀ n, (P10231283355653811039.a n : ℤ) = A088978 (n + 1)

end A088978

/-! ## A088978.P13504278142550405548

`ceil((A000040(n+1)+2)%4/2)`
-/

namespace A088978.P13504278142550405548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Int.tmod (A000040 (n + 1) + 2) 4 : ℚ) / 2⌉

end

end A088978.P13504278142550405548

namespace A088978

/-- `ceil((A000040(n+1)+2)%4/2)` -/
def P13504278142550405548.Spec : Prop :=
  ∀ n, P13504278142550405548.a n = A088978 (n + 1)

end A088978

/-! ## A088978.P6147942157803394308

`A130130(A087963(n+1))`
-/

namespace A088978.P6147942157803394308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130130 (A087963 (n + 1)).toNat

end

end A088978.P6147942157803394308

namespace A088978

/-- `A130130(A087963(n+1))` -/
def P6147942157803394308.Spec : Prop :=
  ∀ n, P6147942157803394308.a n = A088978 (n + 1)

end A088978

/-! ## A088978.P13966462701503572678

`A356678(A039710(n+1))`
-/

namespace A088978.P13966462701503572678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356678 (A039710 (n + 1)).toNat

end

end A088978.P13966462701503572678

namespace A088978

/-- `A356678(A039710(n+1))` -/
def P13966462701503572678.Spec : Prop :=
  ∀ n, P13966462701503572678.a n = A088978 (n + 1)

end A088978

/-! ## A088978.P8681690872832322728

`A063918(A080089(n+1)+1)`
-/

namespace A088978.P8681690872832322728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063918 (A080089 (n + 1) + 1).toNat

end

end A088978.P8681690872832322728

namespace A088978

/-- `A063918(A080089(n+1)+1)` -/
def P8681690872832322728.Spec : Prop :=
  ∀ n, P8681690872832322728.a n = A088978 (n + 1)

end A088978

/-! ## A088978.P13688910196517344776

`1-A008683(A068504(n+1))`
-/

namespace A088978.P13688910196517344776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A008683 (A068504 (n + 1)).toNat

end

end A088978.P13688910196517344776

namespace A088978

/-- `1-A008683(A068504(n+1))` -/
def P13688910196517344776.Spec : Prop :=
  ∀ n, P13688910196517344776.a n = A088978 (n + 1)

end A088978

/-! ## A088978.P8134582678199025390

`A158388(n)+A098033(n+1)`
-/

namespace A088978.P8134582678199025390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158388 n + A098033 (n + 1)

end

end A088978.P8134582678199025390

namespace A088978

/-- `A158388(n)+A098033(n+1)` -/
def P8134582678199025390.Spec : Prop :=
  ∀ n, P8134582678199025390.a n = A088978 (n + 1)

end A088978

/-! ## A088978.P10305823324240401851

`A040000(n)-A100672(n+1)`
-/

namespace A088978.P10305823324240401851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n - A100672 (n + 1)

end

end A088978.P10305823324240401851

namespace A088978

/-- `A040000(n)-A100672(n+1)` -/
def P10305823324240401851.Spec : Prop :=
  ∀ n, P10305823324240401851.a n = A088978 (n + 1)

end A088978

/-! ## A088978.P6095544371958593491

`gcd(A102781(n+1), A130130(n))`
-/

namespace A088978.P6095544371958593491
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A102781 (n + 1)) (A130130 n)

end

end A088978.P6095544371958593491

namespace A088978

/-- `gcd(A102781(n+1), A130130(n))` -/
def P6095544371958593491.Spec : Prop :=
  ∀ n, (P6095544371958593491.a n : ℤ) = A088978 (n + 1)

end A088978

/-! ## A088978.P13795582498660654952

`A098033(n+1)-A153881(n+1)`
-/

namespace A088978.P13795582498660654952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098033 (n + 1) - A153881 (n + 1)

end

end A088978.P13795582498660654952

namespace A088978

/-- `A098033(n+1)-A153881(n+1)` -/
def P13795582498660654952.Spec : Prop :=
  ∀ n, P13795582498660654952.a n = A088978 (n + 1)

end A088978

/-! ## A088978.P16639465324166141323

`A102781(n+1)/A236965(n+1)`
-/

namespace A088978.P16639465324166141323
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A102781 (n + 1) : ℚ) / (A236965 (n + 1) : ℚ)

end

end A088978.P16639465324166141323

namespace A088978

/-- `A102781(n+1)/A236965(n+1)` -/
def P16639465324166141323.Spec : Prop :=
  ∀ n, P16639465324166141323.a n = (A088978 (n + 1) : ℚ)

end A088978

/-! ## A088978.P477486543578357861

`(A006093(n+1)-A130290(n+1))/A236965(n+1)`
-/

namespace A088978.P477486543578357861
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006093 (n + 1) - A130290 (n + 1) : ℚ) / (A236965 (n + 1) : ℚ)

end

end A088978.P477486543578357861

namespace A088978

/-- `(A006093(n+1)-A130290(n+1))/A236965(n+1)` -/
def P477486543578357861.Spec : Prop :=
  ∀ n, P477486543578357861.a n = (A088978 (n + 1) : ℚ)

end A088978

/-! ## A088978.P15508212167112425444

`A023512(A061716(A061716(A061716(A227471(n+1)))))`
-/

namespace A088978.P15508212167112425444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023512 (A061716 (A061716 (A061716 (A227471 (n + 1)).toNat).toNat).toNat).toNat

end

end A088978.P15508212167112425444

namespace A088978

/-- `A023512(A061716(A061716(A061716(A227471(n+1)))))` -/
def P15508212167112425444.Spec : Prop :=
  ∀ n, P15508212167112425444.a n = A088978 (n + 1)

end A088978

/-! ## A088978.P797506390010790582

`A166124(A068504(n+1))`
-/

namespace A088978.P797506390010790582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166124 (A068504 (n + 1)).toNat

end

end A088978.P797506390010790582

namespace A088978

/-- `A166124(A068504(n+1))` -/
def P797506390010790582.Spec : Prop :=
  ∀ n, P797506390010790582.a n = A088978 (n + 1)

end A088978

/-!
# A088979: a(n) = n! - ((n-1)!!)^2.

The programs for A088979, there is no canonical definition to state claims against.
-/

/-! ## A088979.P9190738224554039171

`abs(A184877(1+n)-(n+2)!)`
-/

namespace A088979.P9190738224554039171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A184877 (1 + n) - (Nat.factorial (n + 2) : ℤ)|

end

end A088979.P9190738224554039171

/-! ## A088979.P11128488030760611680

`A007911(n+3)*A248809(∑[n])`
-/

namespace A088979.P11128488030760611680
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007911 (n + 3) * A248809 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A088979.P11128488030760611680

/-! ## A088979.P17171025984149801963

`Δ[A129981(n)]*A007911(n+3)`
-/

namespace A088979.P17171025984149801963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129981 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A007911 (n + 3)

end

end A088979.P17171025984149801963

/-! ## A088979.P3315673427813248007

`A000142(2+n)-A184877(n+1)`
-/

namespace A088979.P3315673427813248007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (2 + n) - A184877 (n + 1)

end

end A088979.P3315673427813248007

/-! ## A088979.P10371126618080226183

`A006882(n+1)*A007911(n+3)`
-/

namespace A088979.P10371126618080226183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006882 (n + 1) * A007911 (n + 3)

end

end A088979.P10371126618080226183

/-! ## A088979.P7484399893616158937

`record[A094587(n+3)]-A184877(n+1)`
-/

namespace A088979.P7484399893616158937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094587 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A184877 (n + 1)

end

end A088979.P7484399893616158937

/-! ## A088979.P1278358234725362810

`A007911(n+3)*A230698(A253145(n))`
-/

namespace A088979.P1278358234725362810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007911 (n + 3) * A230698 (A253145 n).toNat

end

end A088979.P1278358234725362810

/-! ## A088979.P4182132806052509538

`A007911(n+3)*A172089(A134869(n+1))`
-/

namespace A088979.P4182132806052509538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007911 (n + 3) * A172089 (A134869 (n + 1)).toNat

end

end A088979.P4182132806052509538

/-! ## A088979.P15946183785985341990

`A007911(n+3)*A172089(A000217(n+2))`
-/

namespace A088979.P15946183785985341990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007911 (n + 3) * A172089 (A000217 (n + 2)).toNat

end

end A088979.P15946183785985341990

/-! ## A088979.P83306039445719888

`A230698(A134869(n+1))*A230698(A253145(n))`
-/

namespace A088979.P83306039445719888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230698 (A134869 (n + 1)).toNat * A230698 (A253145 n).toNat

end

end A088979.P83306039445719888

/-!
# A088980: G.f.: 1 + x + Sum_{n >= 1} ( x^(2^n)/ ((1+x^(2^(n-1)))*Product_{j=0..n-1} (1-x^(2^j)) ) ).

The programs for A088980, there is no canonical definition to state claims against.
-/

/-! ## A088980.P15979802919949283824

`a(n-2)+a(floor(n/2))` with `a(0)=1, a(1)=1, a(2)=1, a(3)=0`
-/

namespace A088980.P15979802919949283824
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 0] fun n a =>
  a (n - 2) + a ⌊(n : ℚ) / 2⌋.toNat

end

end A088980.P15979802919949283824

/-! ## A088980.P805973470536726003

`abs(a(n-2)+a(and(n, -2)/2))` with `a(0)=1, a(1)=1, a(2)=1, a(3)=0`
-/

namespace A088980.P805973470536726003
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 0] fun n a =>
  a (n - 2) + a (SequenceMachineLib.roundAway ((Int.land (n : ℤ) (-2) : ℚ) / 2)).toNat

end

end A088980.P805973470536726003

/-! ## A088980.P886921789043191847

`ceil(a(n-2)+a(and(n, -2)/2))` with `a(0)=1, a(1)=1, a(2)=1, a(3)=0`

`ceil` is left out, it is the identity on integers.
-/

namespace A088980.P886921789043191847
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 0] fun n a =>
  a (n - 2) + a (SequenceMachineLib.roundAway ((Int.land (n : ℤ) (-2) : ℚ) / 2)).toNat

end

end A088980.P886921789043191847

/-! ## A088980.P7725986947182402211

`round(a(n-2)+a(and(n, -2)/2))` with `a(0)=1, a(1)=1, a(2)=1, a(3)=0`

`round` is left out, it is the identity on integers.
-/

namespace A088980.P7725986947182402211
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 0] fun n a =>
  a (n - 2) + a (SequenceMachineLib.roundAway ((Int.land (n : ℤ) (-2) : ℚ) / 2)).toNat

end

end A088980.P7725986947182402211

/-! ## A088980.P1144001492791096546

`A088931(round(acot(n)+n))`
-/

namespace A088980.P1144001492791096546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088931 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

end

end A088980.P1144001492791096546

/-! ## A088980.P1198974882096054489

`A088931(n)^floor(atan(n))`
-/

namespace A088980.P1198974882096054489
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A088931 n : ℚ) ^ (⌊Real.arctan (n : ℝ)⌋ : ℤ)

end

end A088980.P1198974882096054489

/-! ## A088980.P1105119818819440953

`gcd(A088931(n), A094497(n))`
-/

namespace A088980.P1105119818819440953
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A088931 n) (A094497 n)

end

end A088980.P1105119818819440953

/-! ## A088980.P12489329838265981521

`max(A088931(n), A090678(n))`
-/

namespace A088980.P12489329838265981521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A088931 n) (A090678 n)

end

end A088980.P12489329838265981521

/-! ## A088980.P13748915242603988527

`A088931(n)+A019590(n+1)`
-/

namespace A088980.P13748915242603988527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088931 n + A019590 (n + 1)

end

end A088980.P13748915242603988527

/-!
# A088981: a(n+2) = a(n+1) + a(n) - (2*n + 1) where a(0)=7, a(1)=11.

The programs for A088981, the canonical program `A088981.P15143407969733008252` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A088981 has offset 0).

The definition of A088981 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A088981.P6939619118393445077

`ogf((7-10x-2x^2+3x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A088981.P6939619118393445077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, -10, -2, 3] [1, -3, 2, 1, -1] n

end

end A088981.P6939619118393445077

namespace A088981

/-- `ogf((7-10x-2x^2+3x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P6939619118393445077.Spec : Prop :=
  ∀ n, P6939619118393445077.a n = A088981 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P6939619118393445077.correct : P6939619118393445077.Spec := by
  sequence_tactic Tactics.window7_closers_references [A088981] [A088981.P6939619118393445077.a, A088981.P15143407969733008252.a] [A000071, A000071.P17543778731970887199.a, A089061, A089061.P9119614650874609432.a, A000045, A000045.P11838749114346432762.a]

end A088981

/-! ## A088981.P15143407969733008252

`A089061(n)+A000071(n+4)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A088981

/-- `A089061(n)+A000071(n+4)` -/
def P15143407969733008252.Spec : Prop :=
  ∀ n, P15143407969733008252.a n = A088981 n

theorem P15143407969733008252.correct : P15143407969733008252.Spec := by
  intro n
  simp only [A088981]

end A088981

/-! ## A088981.P3584001424418194625

`3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` with `a(0)=7, a(1)=11, a(2)=17, a(3)=25`
-/

namespace A088981.P3584001424418194625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7, 11, 17, 25] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2) - a (n - 3) + a (n - 4)

end

end A088981.P3584001424418194625

namespace A088981

/-- `3*a(n-1)-2*a(n-2)-a(n-3)+a(n-4)` -/
def P3584001424418194625.Spec : Prop :=
  ∀ n, P3584001424418194625.a n = A088981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3584001424418194625.correct : P3584001424418194625.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A088981] [A088981.P3584001424418194625.a, A088981.P15143407969733008252.a] [A000071, A000071.P17543778731970887199.a, A089061, A089061.P9119614650874609432.a, A000045, A000045.P11838749114346432762.a]

end A088981

/-! ## A088981.P10470471541552389844

`2*∑[floor(ϕ*a(n-1))]+3` with `a(0)=2, a(1)=2`
-/

namespace A088981.P10470471541552389844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n f1 =>
  ⌊Real.goldenRatio * (f1 (n - 1) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j) + 3

end

end A088981.P10470471541552389844

namespace A088981

/-- `2*∑[floor(ϕ*a(n-1))]+3` -/
def P10470471541552389844.Spec : Prop :=
  ∀ n, P10470471541552389844.a n = A088981 n

end A088981

/-! ## A088981.P17252578585106802900

`∑[a(n-1)+a(n-2)-2]` with `a(0)=7, a(1)=4, a(2)=6`
-/

namespace A088981.P17252578585106802900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [7, 4, 6] fun n f1 =>
  f1 (n - 1) + (f1 (n - 2) - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088981.P17252578585106802900

namespace A088981

/-- `∑[a(n-1)+a(n-2)-2]` -/
def P17252578585106802900.Spec : Prop :=
  ∀ n, P17252578585106802900.a n = A088981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17252578585106802900.correct : P17252578585106802900.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A088981] [A088981.P17252578585106802900.f1, A088981.P17252578585106802900.a, A088981.P15143407969733008252.a] [A000071, A000071.P17543778731970887199.a, A089061, A089061.P9119614650874609432.a, A000045, A000045.P11838749114346432762.a]

end A088981

/-! ## A088981.P10685792540291246700

`∑[a(n-1)-(2-a(n-2))]` with `a(0)=7, a(1)=4, a(2)=6`
-/

namespace A088981.P10685792540291246700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [7, 4, 6] fun n f1 =>
  f1 (n - 1) - (2 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A088981.P10685792540291246700

namespace A088981

/-- `∑[a(n-1)-(2-a(n-2))]` -/
def P10685792540291246700.Spec : Prop :=
  ∀ n, P10685792540291246700.a n = A088981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10685792540291246700.correct : P10685792540291246700.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A088981] [A088981.P10685792540291246700.f1, A088981.P10685792540291246700.a, A088981.P15143407969733008252.a] [A000071, A000071.P17543778731970887199.a, A089061, A089061.P9119614650874609432.a, A000045, A000045.P11838749114346432762.a]

end A088981

/-! ## A088981.P782091056099909320

`∑[A288603(n)]+5`
-/

namespace A088981.P782091056099909320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288603 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 5

end

end A088981.P782091056099909320

namespace A088981

/-- `∑[A288603(n)]+5` -/
def P782091056099909320.Spec : Prop :=
  ∀ n, P782091056099909320.a n = A088981 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P782091056099909320.correct : P782091056099909320.Spec := by
  sequence_tactic Tactics.window7_closers_references [A088981] [A088981.P782091056099909320.f1, A088981.P782091056099909320.a, A088981.P15143407969733008252.a] [A000071, A000071.P17543778731970887199.a, A089061, A089061.P9119614650874609432.a, A288603, A288603.P6951966911550313138.a, A000045, A000045.P11838749114346432762.a]

end A088981

/-! ## A088981.P9259895434144480091

`∑[A001595(n)+3]+3`
-/

namespace A088981.P9259895434144480091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001595 n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 3

end

end A088981.P9259895434144480091

namespace A088981

/-- `∑[A001595(n)+3]+3` -/
def P9259895434144480091.Spec : Prop :=
  ∀ n, P9259895434144480091.a n = A088981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9259895434144480091.correct : P9259895434144480091.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A088981] [A088981.P9259895434144480091.f1, A088981.P9259895434144480091.a, A088981.P15143407969733008252.a] [A000071, A000071.P17543778731970887199.a, A001595, A001595.P7415644279485961533.a, A089061, A089061.P9119614650874609432.a, A000045, A000045.P11838749114346432762.a]

end A088981

/-! ## A088981.P16887290949106287601

`2*A232896(n+2)+1`
-/

namespace A088981.P16887290949106287601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A232896 (n + 2) + 1

end

end A088981.P16887290949106287601

namespace A088981

/-- `2*A232896(n+2)+1` -/
def P16887290949106287601.Spec : Prop :=
  ∀ n, P16887290949106287601.a n = A088981 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P16887290949106287601.correct : P16887290949106287601.Spec := by
  sequence_tactic Tactics.window7_closers_references [A088981] [A088981.P16887290949106287601.a, A088981.P15143407969733008252.a] [A000071, A000071.P17543778731970887199.a, A089061, A089061.P9119614650874609432.a, A232896, A232896.P8555422635021155506.a, A000045, A000045.P11838749114346432762.a]

end A088981

/-! ## A088981.P11379484352315927045

`2*A081659(n+2)-1`
-/

namespace A088981.P11379484352315927045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A081659 (n + 2) - 1

end

end A088981.P11379484352315927045

namespace A088981

/-- `2*A081659(n+2)-1` -/
def P11379484352315927045.Spec : Prop :=
  ∀ n, P11379484352315927045.a n = A088981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11379484352315927045.correct : P11379484352315927045.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A088981] [A088981.P11379484352315927045.a, A088981.P15143407969733008252.a] [A000071, A000071.P17543778731970887199.a, A081659, A081659.P2520138309410164665.a, A089061, A089061.P9119614650874609432.a, A000045, A000045.P11838749114346432762.a]

end A088981

/-! ## A088981.P5974043480763707958

`2*A255875(n+1)+5`
-/

namespace A088981.P5974043480763707958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A255875 (n + 1) + 5

end

end A088981.P5974043480763707958

namespace A088981

/-- `2*A255875(n+1)+5` -/
def P5974043480763707958.Spec : Prop :=
  ∀ n, P5974043480763707958.a n = A088981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5974043480763707958.correct : P5974043480763707958.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A088981] [A088981.P5974043480763707958.a, A088981.P15143407969733008252.a] [A000071, A000071.P17543778731970887199.a, A089061, A089061.P9119614650874609432.a, A255875, A255875.P6717115776912908425.a, A000045, A000045.P11838749114346432762.a]

end A088981

/-! ## A088981.P15984923321371616902

`2*A002062(n+3)-3`
-/

namespace A088981.P15984923321371616902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002062 (n + 3) - 3

end

end A088981.P15984923321371616902

namespace A088981

/-- `2*A002062(n+3)-3` -/
def P15984923321371616902.Spec : Prop :=
  ∀ n, P15984923321371616902.a n = A088981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15984923321371616902.correct : P15984923321371616902.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A088981] [A088981.P15984923321371616902.a, A088981.P15143407969733008252.a] [A000071, A000071.P17543778731970887199.a, A002062, A002062.P4072436808255348786.a, A089061, A089061.P9119614650874609432.a, A000045, A000045.P11838749114346432762.a]

end A088981

/-! ## A088981.P12030993291806807305

`A097280(n+1)+2*n`
-/

namespace A088981.P12030993291806807305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097280 (n + 1) + (2 * n : ℤ)

end

end A088981.P12030993291806807305

namespace A088981

/-- `A097280(n+1)+2*n` -/
def P12030993291806807305.Spec : Prop :=
  ∀ n, P12030993291806807305.a n = A088981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12030993291806807305.correct : P12030993291806807305.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A088981] [A088981.P12030993291806807305.a, A088981.P15143407969733008252.a] [A000071, A000071.P17543778731970887199.a, A089061, A089061.P9119614650874609432.a, A097280, A097280.P4212939208197462869.a, A000045, A000045.P11838749114346432762.a]

end A088981

/-! ## A088981.P2346783715729513814

`2*(A020695(n)+n)+3`
-/

namespace A088981.P2346783715729513814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A020695 n + (n : ℤ)) + 3

end

end A088981.P2346783715729513814

namespace A088981

/-- `2*(A020695(n)+n)+3` -/
def P2346783715729513814.Spec : Prop :=
  ∀ n, P2346783715729513814.a n = A088981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2346783715729513814.correct : P2346783715729513814.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A088981] [A088981.P2346783715729513814.a, A088981.P15143407969733008252.a] [A000071, A000071.P17543778731970887199.a, A020695, A020695.P5292720263086745780.a, A089061, A089061.P9119614650874609432.a, A000045, A000045.P11838749114346432762.a]

end A088981

/-! ## A088981.P6715316671656307140

`A154691(n)+2*(n+3)`
-/

namespace A088981.P6715316671656307140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154691 n + (2 * (n + 3) : ℤ)

end

end A088981.P6715316671656307140

namespace A088981

/-- `A154691(n)+2*(n+3)` -/
def P6715316671656307140.Spec : Prop :=
  ∀ n, P6715316671656307140.a n = A088981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6715316671656307140.correct : P6715316671656307140.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A088981] [A088981.P6715316671656307140.a, A088981.P15143407969733008252.a] [A000071, A000071.P17543778731970887199.a, A089061, A089061.P9119614650874609432.a, A154691, A154691.P6142259610213504236.a, A000045, A000045.P11838749114346432762.a]

end A088981

/-! ## A088981.P12700561665998586252

`A168193(n)+2*n+7`
-/

namespace A088981.P12700561665998586252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168193 n + (2 * n + 7 : ℤ)

end

end A088981.P12700561665998586252

namespace A088981

/-- `A168193(n)+2*n+7` -/
def P12700561665998586252.Spec : Prop :=
  ∀ n, P12700561665998586252.a n = A088981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12700561665998586252.correct : P12700561665998586252.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A088981] [A088981.P12700561665998586252.a, A088981.P15143407969733008252.a] [A000071, A000071.P17543778731970887199.a, A089061, A089061.P9119614650874609432.a, A168193, A168193.P10033512296613066054.a, A000045, A000045.P11838749114346432762.a]

end A088981

/-! ## A088981.P483803424122480114

`A288603(n+2)+Δ[n²]`
-/

namespace A088981.P483803424122480114
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288603 (n + 2) + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A088981.P483803424122480114

namespace A088981

/-- `A288603(n+2)+Δ[n²]` -/
def P483803424122480114.Spec : Prop :=
  ∀ n, P483803424122480114.a n = A088981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P483803424122480114.correct : P483803424122480114.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A088981] [A088981.P483803424122480114.f1, A088981.P483803424122480114.a, A088981.P15143407969733008252.a] [A000071, A000071.P17543778731970887199.a, A089061, A089061.P9119614650874609432.a, A288603, A288603.P6951966911550313138.a, A000045, A000045.P11838749114346432762.a]

end A088981

/-! ## A088981.P17476279303315063570

`A001588(n+3)+2*(n+1)`
-/

namespace A088981.P17476279303315063570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001588 (n + 3) + (2 * (n + 1) : ℤ)

end

end A088981.P17476279303315063570

namespace A088981

/-- `A001588(n+3)+2*(n+1)` -/
def P17476279303315063570.Spec : Prop :=
  ∀ n, P17476279303315063570.a n = A088981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17476279303315063570.correct : P17476279303315063570.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A088981] [A088981.P17476279303315063570.a, A088981.P15143407969733008252.a] [A000071, A000071.P17543778731970887199.a, A001588, A001588.P17789746109592414280.a, A089061, A089061.P9119614650874609432.a, A000045, A000045.P11838749114346432762.a]

end A088981

/-! ## A088981.P6832047507085524357

`A001595(n+2)+2*(n+2)`
-/

namespace A088981.P6832047507085524357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001595 (n + 2) + (2 * (n + 2) : ℤ)

end

end A088981.P6832047507085524357

namespace A088981

/-- `A001595(n+2)+2*(n+2)` -/
def P6832047507085524357.Spec : Prop :=
  ∀ n, P6832047507085524357.a n = A088981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6832047507085524357.correct : P6832047507085524357.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A088981] [A088981.P6832047507085524357.a, A088981.P15143407969733008252.a] [A000071, A000071.P17543778731970887199.a, A001595, A001595.P7415644279485961533.a, A089061, A089061.P9119614650874609432.a, A000045, A000045.P11838749114346432762.a]

end A088981

/-! ## A088981.P714489614175381352

`A078642(n+1)+2*n+3`
-/

namespace A088981.P714489614175381352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078642 (n + 1) + (2 * n + 3 : ℤ)

end

end A088981.P714489614175381352

namespace A088981

/-- `A078642(n+1)+2*n+3` -/
def P714489614175381352.Spec : Prop :=
  ∀ n, P714489614175381352.a n = A088981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P714489614175381352.correct : P714489614175381352.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A088981] [A088981.P714489614175381352.a, A088981.P15143407969733008252.a] [A000071, A000071.P17543778731970887199.a, A078642, A078642.P10542729900721948604.a, A089061, A089061.P9119614650874609432.a, A000045, A000045.P11838749114346432762.a]

end A088981

/-!
# A088982: Primes that are between consecutive prime-indexed primes.

The programs for A088982, the canonical program `A088982.P4156197862445489170` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A088982 has offset 1).

The definition of A088982 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A088982.P4156197862445489170

`A000040(A002808(n+1))`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A088982

/-- `A000040(A002808(n+1))` -/
def P4156197862445489170.Spec : Prop :=
  ∀ n, P4156197862445489170.a n = A088982 (n + 1)

theorem P4156197862445489170.correct : P4156197862445489170.Spec := by
  intro n
  simp only [A088982, Nat.add_sub_cancel]

end A088982

/-! ## A088982.P5586135488994245811

`p?[A141437(n+2)]`
-/

namespace A088982.P5586135488994245811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141437 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A088982.P5586135488994245811

namespace A088982

/-- `p?[A141437(n+2)]` -/
def P5586135488994245811.Spec : Prop :=
  ∀ n, P5586135488994245811.a n = A088982 (n + 1)

end A088982

/-! ## A088982.P11716164423492107357

`A073168(n+1)+A065858(n+1)`
-/

namespace A088982.P11716164423492107357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073168 (n + 1) + A065858 (n + 1)

end

end A088982.P11716164423492107357

namespace A088982

/-- `A073168(n+1)+A065858(n+1)` -/
def P11716164423492107357.Spec : Prop :=
  ∀ n, P11716164423492107357.a n = A088982 (n + 1)

end A088982

/-! ## A088982.P1563282986706166479

`A275991(n+1)+A000040(n+1)`
-/

namespace A088982.P1563282986706166479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275991 (n + 1) + A000040 (n + 1)

end

end A088982.P1563282986706166479

namespace A088982

/-- `A275991(n+1)+A000040(n+1)` -/
def P1563282986706166479.Spec : Prop :=
  ∀ n, P1563282986706166479.a n = A088982 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1563282986706166479.correct : P1563282986706166479.Spec := by
  intro n
  simp only [A088982, Nat.add_sub_cancel, A088982.P1563282986706166479.a, A088982.P4156197862445489170.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A275991, A275991.P2384493440369064135.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A088982

/-! ## A088982.P17247659544968245245

`A007821(2+n)`
-/

namespace A088982.P17247659544968245245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007821 (2 + n)

end

end A088982.P17247659544968245245

namespace A088982

/-- `A007821(2+n)` -/
def P17247659544968245245.Spec : Prop :=
  ∀ n, P17247659544968245245.a n = A088982 (n + 1)

end A088982

/-! ## A088982.P17687019061443733677

`A309649(n+2)`
-/

namespace A088982.P17687019061443733677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309649 (n + 2)

end

end A088982.P17687019061443733677

namespace A088982

/-- `A309649(n+2)` -/
def P17687019061443733677.Spec : Prop :=
  ∀ n, P17687019061443733677.a n = A088982 (n + 1)

end A088982

/-! ## A088982.P16649692224297890623

`A073168(n+1)+A022449(n+2)`
-/

namespace A088982.P16649692224297890623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073168 (n + 1) + A022449 (n + 2)

end

end A088982.P16649692224297890623

namespace A088982

/-- `A073168(n+1)+A022449(n+2)` -/
def P16649692224297890623.Spec : Prop :=
  ∀ n, P16649692224297890623.a n = A088982 (n + 1)

end A088982

/-! ## A088982.P15466413047998631801

`A275991(n+1)+A008578(n+2)`
-/

namespace A088982.P15466413047998631801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275991 (n + 1) + A008578 (n + 2)

end

end A088982.P15466413047998631801

namespace A088982

/-- `A275991(n+1)+A008578(n+2)` -/
def P15466413047998631801.Spec : Prop :=
  ∀ n, P15466413047998631801.a n = A088982 (n + 1)

end A088982

/-! ## A088982.P72938178925386245

`A168271(n+2)+A144570(n+2)`
-/

namespace A088982.P72938178925386245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168271 (n + 2) + A144570 (n + 2)

end

end A088982.P72938178925386245

namespace A088982

/-- `A168271(n+2)+A144570(n+2)` -/
def P72938178925386245.Spec : Prop :=
  ∀ n, P72938178925386245.a n = A088982 (n + 1)

end A088982

/-! ## A088982.P15391166802200706884

`A215848(Δ[A053767(n)]-2)`
-/

namespace A088982.P15391166802200706884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053767 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (f1 (n + 1) - f1 n - 2).toNat

end

end A088982.P15391166802200706884

namespace A088982

/-- `A215848(Δ[A053767(n)]-2)` -/
def P15391166802200706884.Spec : Prop :=
  ∀ n, P15391166802200706884.a n = A088982 (n + 1)

end A088982

/-! ## A088982.P15614599985239405099

`A045319(A072668(n+1))`
-/

namespace A088982.P15614599985239405099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A072668 (n + 1)).toNat

end

end A088982.P15614599985239405099

namespace A088982

/-- `A045319(A072668(n+1))` -/
def P15614599985239405099.Spec : Prop :=
  ∀ n, P15614599985239405099.a n = A088982 (n + 1)

end A088982

/-! ## A088982.P3883207707790681656

`A045344(A002808(n+1)-1)`
-/

namespace A088982.P3883207707790681656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (A002808 (n + 1) - 1).toNat

end

end A088982.P3883207707790681656

namespace A088982

/-- `A045344(A002808(n+1)-1)` -/
def P3883207707790681656.Spec : Prop :=
  ∀ n, P3883207707790681656.a n = A088982 (n + 1)

end A088982

/-! ## A088982.P14957445174678318146

`A065091(A002808(n+1)-1)`
-/

namespace A088982.P14957445174678318146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A002808 (n + 1) - 1).toNat

end

end A088982.P14957445174678318146

namespace A088982

/-- `A065091(A002808(n+1)-1)` -/
def P14957445174678318146.Spec : Prop :=
  ∀ n, P14957445174678318146.a n = A088982 (n + 1)

end A088982

/-! ## A088982.P8793040117756195274

`A140475(A002808(n+1)-1)`
-/

namespace A088982.P8793040117756195274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140475 (A002808 (n + 1) - 1).toNat

end

end A088982.P8793040117756195274

namespace A088982

/-- `A140475(A002808(n+1)-1)` -/
def P8793040117756195274.Spec : Prop :=
  ∀ n, P8793040117756195274.a n = A088982 (n + 1)

end A088982

/-! ## A088982.P8206552356934262061

`p?[A346180(n+3)]`
-/

namespace A088982.P8206552356934262061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346180 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A088982.P8206552356934262061

namespace A088982

/-- `p?[A346180(n+3)]` -/
def P8206552356934262061.Spec : Prop :=
  ∀ n, P8206552356934262061.a n = A088982 (n + 1)

end A088982

/-! ## A088982.P13272549962356460738

`A000040(Δ[A053767(n)])`
-/

namespace A088982.P13272549962356460738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053767 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (f1 (n + 1) - f1 n).toNat

end

end A088982.P13272549962356460738

namespace A088982

/-- `A000040(Δ[A053767(n)])` -/
def P13272549962356460738.Spec : Prop :=
  ∀ n, P13272549962356460738.a n = A088982 (n + 1)

end A088982

/-! ## A088982.P6319313776249922710

`A006005(A018252(n+2))`
-/

namespace A088982.P6319313776249922710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (A018252 (n + 2)).toNat

end

end A088982.P6319313776249922710

namespace A088982

/-- `A006005(A018252(n+2))` -/
def P6319313776249922710.Spec : Prop :=
  ∀ n, P6319313776249922710.a n = A088982 (n + 1)

end A088982

/-! ## A088982.P7469969124694609524

`A008578(A079696(n+1))`
-/

namespace A088982.P7469969124694609524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A079696 (n + 1)).toNat

end

end A088982.P7469969124694609524

namespace A088982

/-- `A008578(A079696(n+1))` -/
def P7469969124694609524.Spec : Prop :=
  ∀ n, P7469969124694609524.a n = A088982 (n + 1)

end A088982

/-! ## A088982.P10967087028505148295

`A162786(A352447(n+2))`
-/

namespace A088982.P10967087028505148295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162786 (A352447 (n + 2)).toNat

end

end A088982.P10967087028505148295

namespace A088982

/-- `A162786(A352447(n+2))` -/
def P10967087028505148295.Spec : Prop :=
  ∀ n, P10967087028505148295.a n = A088982 (n + 1)

end A088982

/-! ## A088982.P6109643174186900520

`A158611(A002808(n+1)+2)`
-/

namespace A088982.P6109643174186900520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A002808 (n + 1) + 2).toNat

end

end A088982.P6109643174186900520

namespace A088982

/-- `A158611(A002808(n+1)+2)` -/
def P6109643174186900520.Spec : Prop :=
  ∀ n, P6109643174186900520.a n = A088982 (n + 1)

end A088982

/-!
# A088983: Numbers k such that each of the 6 consecutive numbers k through k+5 has exactly two distinct prime factors.

The programs for A088983, there is no canonical definition to state claims against.
-/

/-! ## A088983.P1250242594657145215

`A045934(char[12]+n+1)`
-/

namespace A088983.P1250242594657145215
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045934 ((if ∃ j, f1 j = n then 1 else 0) + n + 1)

end

end A088983.P1250242594657145215

/-! ## A088983.P10875037220341382320

`record[A045934(∏{digits}[n, #]+1)]`
-/

namespace A088983.P10875037220341382320
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045934 (((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x).prod + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A088983.P10875037220341382320

/-! ## A088983.P12563866851728508325

`A045934(n+1)+round((n-5)/17)`
-/

namespace A088983.P12563866851728508325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045934 (n + 1) + SequenceMachineLib.roundAway (((n : ℤ) - 5 : ℚ) / 17)

end

end A088983.P12563866851728508325

/-! ## A088983.P12551058399470203961

`A004151(A045934(n+1))`
-/

namespace A088983.P12551058399470203961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004151 (A045934 (n + 1)).toNat

end

end A088983.P12551058399470203961

/-!
# A088984: a(n) = (n!!)^2 - n!.

The programs for A088984, there is no canonical definition to state claims against.
-/

/-! ## A088984.P18121739466153736327

`A184877(2+n)-(n+2)!`
-/

namespace A088984.P18121739466153736327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184877 (2 + n) - (Nat.factorial (n + 2) : ℤ)

end

end A088984.P18121739466153736327

/-! ## A088984.P2560868759134911940

`A184877(n+2)-A000142(n+2)`
-/

namespace A088984.P2560868759134911940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184877 (n + 2) - A000142 (n + 2)

end

end A088984.P2560868759134911940

/-! ## A088984.P18295629294607459938

`A006882(n+2)*A007911(n+3)`
-/

namespace A088984.P18295629294607459938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006882 (n + 2) * A007911 (n + 3)

end

end A088984.P18295629294607459938

/-! ## A088984.P6756486771229326524

`A006882(n+2)²-A000142(n+2)`
-/

namespace A088984.P6756486771229326524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006882 (n + 2) ^ 2 - A000142 (n + 2)

end

end A088984.P6756486771229326524

/-! ## A088984.P555521054101645148

`Δ[A006882(n+1)]*A006882(n+2)`
-/

namespace A088984.P555521054101645148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006882 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A006882 (n + 2)

end

end A088984.P555521054101645148

/-! ## A088984.P11957243617742561146

`A007911(n+3)*A248809(∑[n+1])`
-/

namespace A088984.P11957243617742561146
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007911 (n + 3) * A248809 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A088984.P11957243617742561146

/-! ## A088984.P11628004027249621691

`Δ[A128882(n+1)]*Δ[A129981(n+1)]`
-/

namespace A088984.P11628004027249621691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128882 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129981 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * (f2 (n + 1) - f2 n)

end

end A088984.P11628004027249621691

/-! ## A088984.P16275900435298213858

`(A007911(n+3)+Δ[A129981(n)])*A007911(n+3)`
-/

namespace A088984.P16275900435298213858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129981 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A007911 (n + 3) + (f1 (n + 1) - f1 n)) * A007911 (n + 3)

end

end A088984.P16275900435298213858

/-! ## A088984.P4700484271707946361

`(A230698(A253145(n))+A007911(n+3))*A007911(n+3)`
-/

namespace A088984.P4700484271707946361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A230698 (A253145 n).toNat + A007911 (n + 3)) * A007911 (n + 3)

end

end A088984.P4700484271707946361

/-! ## A088984.P1542547924735892051

`(A172089(A134869(n+1))+A007911(n+3))*A007911(n+3)`
-/

namespace A088984.P1542547924735892051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A172089 (A134869 (n + 1)).toNat + A007911 (n + 3)) * A007911 (n + 3)

end

end A088984.P1542547924735892051

/-!
# A088985: Numbers of the form prime(prime(n)+1), with n satisfying prime(n)+2 = prime(n+1).

The programs for A088985, the canonical program `A088985.P2809892186902908002` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A088985 has offset 1).

The definition of A088985 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A088985.P11378764272258656059

`A072677(A029707(1+n))`
-/

namespace A088985.P11378764272258656059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072677 (A029707 (1 + n)).toNat

end

end A088985.P11378764272258656059

namespace A088985

/-- `A072677(A029707(1+n))` -/
def P11378764272258656059.Spec : Prop :=
  ∀ n, P11378764272258656059.a n = A088985 (n + 1)

end A088985

/-! ## A088985.P10349118177033168350

`A055003(A107770(n+1))`
-/

namespace A088985.P10349118177033168350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055003 (A107770 (n + 1)).toNat

end

end A088985.P10349118177033168350

namespace A088985

/-- `A055003(A107770(n+1))` -/
def P10349118177033168350.Spec : Prop :=
  ∀ n, P10349118177033168350.a n = A088985 (n + 1)

end A088985

/-! ## A088985.P15395807222524828751

`∩[A055003(n+1), A072677(n+1)]`
-/

namespace A088985.P15395807222524828751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055003 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072677 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088985.P15395807222524828751

namespace A088985

/-- `∩[A055003(n+1), A072677(n+1)]` -/
def P15395807222524828751.Spec : Prop :=
  ∀ n, (P15395807222524828751.a n : ℤ) = A088985 (n + 1)

end A088985

/-! ## A088985.P12535088610607181130

`∩[A072677(n+1), A175248(n+1)]`
-/

namespace A088985.P12535088610607181130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072677 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175248 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A088985.P12535088610607181130

namespace A088985

/-- `∩[A072677(n+1), A175248(n+1)]` -/
def P12535088610607181130.Spec : Prop :=
  ∀ n, (P12535088610607181130.a n : ℤ) = A088985 (n + 1)

end A088985

/-! ## A088985.P2809892186902908002

`A007504(2*A040040(n+1))-A007504(A054735(n+1)/2-1)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A088985

/-- `A007504(2*A040040(n+1))-A007504(A054735(n+1)/2-1)` -/
def P2809892186902908002.Spec : Prop :=
  ∀ n, P2809892186902908002.a n = A088985 (n + 1)

theorem P2809892186902908002.correct : P2809892186902908002.Spec := by
  intro n
  simp only [A088985, Nat.add_sub_cancel]

end A088985

/-! ## A088985.P6074402775663817393

`A031215(A040040(n+1))`
-/

namespace A088985.P6074402775663817393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (A040040 (n + 1)).toNat

end

end A088985.P6074402775663817393

namespace A088985

/-- `A031215(A040040(n+1))` -/
def P6074402775663817393.Spec : Prop :=
  ∀ n, P6074402775663817393.a n = A088985 (n + 1)

end A088985

/-! ## A088985.P13616523538893368018

`A001748(A014574(n+1))/3`
-/

namespace A088985.P13616523538893368018
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001748 (A014574 (n + 1)).toNat : ℚ) / 3

end

end A088985.P13616523538893368018

namespace A088985

/-- `A001748(A014574(n+1))/3` -/
def P13616523538893368018.Spec : Prop :=
  ∀ n, P13616523538893368018.a n = (A088985 (n + 1) : ℚ)

end A088985

/-! ## A088985.P9988075541187544256

`A001748(A144834(n+1)+2)/3`
-/

namespace A088985.P9988075541187544256
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001748 (A144834 (n + 1) + 2).toNat : ℚ) / 3

end

end A088985.P9988075541187544256

namespace A088985

/-- `A001748(A144834(n+1)+2)/3` -/
def P9988075541187544256.Spec : Prop :=
  ∀ n, P9988075541187544256.a n = (A088985 (n + 1) : ℚ)

end A088985

/-! ## A088985.P538938351264563611

`A088982(A169643(n+1))`
-/

namespace A088985.P538938351264563611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088982 (A169643 (n + 1)).toNat

end

end A088985.P538938351264563611

namespace A088985

/-- `A088982(A169643(n+1))` -/
def P538938351264563611.Spec : Prop :=
  ∀ n, P538938351264563611.a n = A088985 (n + 1)

end A088985

/-! ## A088985.P11149459331307955035

`A000040(A014574(n+1))`
-/

namespace A088985.P11149459331307955035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A014574 (n + 1)).toNat

end

end A088985.P11149459331307955035

namespace A088985

/-- `A000040(A014574(n+1))` -/
def P11149459331307955035.Spec : Prop :=
  ∀ n, P11149459331307955035.a n = A088985 (n + 1)

end A088985

/-! ## A088985.P7940122972877739803

`A008578(A006512(n+1))`
-/

namespace A088985.P7940122972877739803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A006512 (n + 1)).toNat

end

end A088985.P7940122972877739803

namespace A088985

/-- `A008578(A006512(n+1))` -/
def P7940122972877739803.Spec : Prop :=
  ∀ n, P7940122972877739803.a n = A088985 (n + 1)

end A088985

/-! ## A088985.P1682506070896678123

`A045319(A001359(n+1))`
-/

namespace A088985.P1682506070896678123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A001359 (n + 1)).toNat

end

end A088985.P1682506070896678123

namespace A088985

/-- `A045319(A001359(n+1))` -/
def P1682506070896678123.Spec : Prop :=
  ∀ n, P1682506070896678123.a n = A088985 (n + 1)

end A088985

/-! ## A088985.P14225971332792920761

`A004139(A144834(n+1))`
-/

namespace A088985.P14225971332792920761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (A144834 (n + 1)).toNat

end

end A088985.P14225971332792920761

namespace A088985

/-- `A004139(A144834(n+1))` -/
def P14225971332792920761.Spec : Prop :=
  ∀ n, P14225971332792920761.a n = A088985 (n + 1)

end A088985

/-! ## A088985.P15057183109760280164

`A064554(A094743(n+2))`
-/

namespace A088985.P15057183109760280164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064554 (A094743 (n + 2)).toNat

end

end A088985.P15057183109760280164

namespace A088985

/-- `A064554(A094743(n+2))` -/
def P15057183109760280164.Spec : Prop :=
  ∀ n, P15057183109760280164.a n = A088985 (n + 1)

end A088985

/-! ## A088985.P13680156009176784940

`A065091(A124588(n+2))`
-/

namespace A088985.P13680156009176784940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A124588 (n + 2)).toNat

end

end A088985.P13680156009176784940

namespace A088985

/-- `A065091(A124588(n+2))` -/
def P13680156009176784940.Spec : Prop :=
  ∀ n, P13680156009176784940.a n = A088985 (n + 1)

end A088985

/-! ## A088985.P12390175080821046193

`A161847(A001359(n+1)+1)`
-/

namespace A088985.P12390175080821046193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161847 (A001359 (n + 1) + 1).toNat

end

end A088985.P12390175080821046193

namespace A088985

/-- `A161847(A001359(n+1)+1)` -/
def P12390175080821046193.Spec : Prop :=
  ∀ n, P12390175080821046193.a n = A088985 (n + 1)

end A088985

/-! ## A088985.P2990581521936089281

`A006005(2*A040040(n+1))`
-/

namespace A088985.P2990581521936089281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (2 * A040040 (n + 1)).toNat

end

end A088985.P2990581521936089281

namespace A088985

/-- `A006005(2*A040040(n+1))` -/
def P2990581521936089281.Spec : Prop :=
  ∀ n, P2990581521936089281.a n = A088985 (n + 1)

end A088985

/-! ## A088985.P15948132837890635148

`A151800(A057470(n+1))`
-/

namespace A088985.P15948132837890635148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A057470 (n + 1)).toNat

end

end A088985.P15948132837890635148

namespace A088985

/-- `A151800(A057470(n+1))` -/
def P15948132837890635148.Spec : Prop :=
  ∀ n, P15948132837890635148.a n = A088985 (n + 1)

end A088985

/-! ## A088985.P12562160864868351336

`A151799(A057473(n+1))`
-/

namespace A088985.P12562160864868351336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (A057473 (n + 1)).toNat

end

end A088985.P12562160864868351336

namespace A088985

/-- `A151799(A057473(n+1))` -/
def P12562160864868351336.Spec : Prop :=
  ∀ n, P12562160864868351336.a n = A088985 (n + 1)

end A088985

/-! ## A088985.P18441930557134044894

`A073846(A054735(n+1))`
-/

namespace A088985.P18441930557134044894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (A054735 (n + 1)).toNat

end

end A088985.P18441930557134044894

namespace A088985

/-- `A073846(A054735(n+1))` -/
def P18441930557134044894.Spec : Prop :=
  ∀ n, P18441930557134044894.a n = A088985 (n + 1)

end A088985

/-!
# A088986: Numbers k such that each of k through k+4 are divisible by exactly two primes.

The programs for A088986, there is no canonical definition to state claims against.
-/

/-! ## A088986.P13296223255721045341

`filter[A045933(1+n), A215480(#)]`
-/

namespace A088986.P13296223255721045341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045933 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A215480 (f1 j).toNat = 1) n)

end

end A088986.P13296223255721045341

/-!
# A088987: Triples of primes between two consecutive prime-indexed primes.

The programs for A088987, there is no canonical definition to state claims against.
-/

/-! ## A088987.P1755746180578715556

`A000040(A271211(1+n))`
-/

namespace A088987.P1755746180578715556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A271211 (1 + n)).toNat

end

end A088987.P1755746180578715556

/-! ## A088987.P9121378923861354399

`A008578(A271211(1+n)+1)`
-/

namespace A088987.P9121378923861354399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A271211 (1 + n) + 1).toNat

end

end A088987.P9121378923861354399

/-! ## A088987.P17294774697421467388

`A182986(A271211(1+n)+1)`
-/

namespace A088987.P17294774697421467388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A271211 (1 + n) + 1).toNat

end

end A088987.P17294774697421467388

/-! ## A088987.P15846897876017614868

`A008864(A271211(n+1))-1`
-/

namespace A088987.P15846897876017614868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (A271211 (n + 1)).toNat - 1

end

end A088987.P15846897876017614868

/-! ## A088987.P9678160076316911057

`A045319(A271211(n+1)-1)`
-/

namespace A088987.P9678160076316911057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A271211 (n + 1) - 1).toNat

end

end A088987.P9678160076316911057

/-! ## A088987.P497667642633926863

`A046022(A271211(n+1)+2)`
-/

namespace A088987.P497667642633926863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (A271211 (n + 1) + 2).toNat

end

end A088987.P497667642633926863

/-! ## A088987.P4860642925776608036

`A065091(A271211(n+1)-1)`
-/

namespace A088987.P4860642925776608036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A271211 (n + 1) - 1).toNat

end

end A088987.P4860642925776608036

/-! ## A088987.P7017793384764861950

`A073846(2*A271211(n+1))`
-/

namespace A088987.P7017793384764861950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (2 * A271211 (n + 1)).toNat

end

end A088987.P7017793384764861950

/-!
# A088988: Least prime that begins a run of exactly 2n-1 primes between two consecutive prime-indexed primes.

The programs for A088988, there is no canonical definition to state claims against.
-/

/-! ## A088988.P10669472938939709551

`A000040(1+A000230(n+1))`
-/

namespace A088988.P10669472938939709551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (1 + A000230 (n + 1)).toNat

end

end A088988.P10669472938939709551

/-! ## A088988.P11601849552521083103

`A000040(1+A000040(A038664(n+1)))`
-/

namespace A088988.P11601849552521083103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (1 + A000040 (A038664 (n + 1)).toNat).toNat

end

end A088988.P11601849552521083103

/-! ## A088988.P15364580067125686388

`A072677(A038664(n+1))`
-/

namespace A088988.P15364580067125686388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072677 (A038664 (n + 1)).toNat

end

end A088988.P15364580067125686388

/-! ## A088988.P13934678811037293247

`A045319(A000230(n+1))`
-/

namespace A088988.P13934678811037293247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A000230 (n + 1)).toNat

end

end A088988.P13934678811037293247

/-! ## A088988.P628927072420817776

`A000040(A045881(n+1))`
-/

namespace A088988.P628927072420817776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A045881 (n + 1)).toNat

end

end A088988.P628927072420817776

/-!
# A088989: Denominators of coefficients of odd powers of 1/q in the solution series for Tan[x]/x=1.

The programs for A088989, there is no canonical definition to state claims against.
-/

/-! ## A088989.P11554668532129680415

`A025547(n+1)*A326454(A000975(n))`
-/

namespace A088989.P11554668532129680415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025547 (n + 1) * A326454 (A000975 n).toNat

end

end A088989.P11554668532129680415

/-! ## A088989.P17212708503048597606

`gcd(A231634(n+1), A279930(A008000(n)))`
-/

namespace A088989.P17212708503048597606
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A231634 (n + 1)) (A279930 (A008000 n).toNat)

end

end A088989.P17212708503048597606

/-! ## A088989.P2559639260653696201

`A025547(n+1)*A319765(A075215(n+1))`
-/

namespace A088989.P2559639260653696201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025547 (n + 1) * A319765 (A075215 (n + 1)).toNat

end

end A088989.P2559639260653696201

/-!
# A088990: Triangle related to generalized Euler numbers of type 2^n (A005799).

The programs for A088990, there is no canonical definition to state claims against.
-/

/-! ## A088990.P864315020435119408

`A369829(A090181(n)²)`
-/

namespace A088990.P864315020435119408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369829 (A090181 n ^ 2).toNat

end

end A088990.P864315020435119408

/-! ## A088990.P5487196741320747941

`A183168(4^A097805(n))`
-/

namespace A088990.P5487196741320747941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183168 (SequenceMachineLib.roundAway ((4 : ℚ) ^ (A097805 n : ℤ))).toNat

end

end A088990.P5487196741320747941

/-! ## A088990.P1927951970958352487

`A123497(A097805(n)*A123125(n))`
-/

namespace A088990.P1927951970958352487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123497 (A097805 n * A123125 n).toNat

end

end A088990.P1927951970958352487

/-!
# A088991: Derangement numbers d(n,4) where d(n,k) = k(n-1)(d(n-1,k) + d(n-2,k)), with d(0,k) = 1 and d(1,k) = 0.

The programs for A088991, there is no canonical definition to state claims against.
-/

/-! ## A088991.P4295213187663720194

`4*(a(n-1)+a(n-2))*(n-1)` with `a(0)=1, a(1)=0`
-/

namespace A088991.P4295213187663720194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  4 * ((a (n - 1) + a (n - 2)) * ((n : ℤ) - 1))

end

end A088991.P4295213187663720194

/-! ## A088991.P11413194033584356553

`4*(a(n-1)-floor(-a(n-2)))*(n-1)` with `a(0)=1, a(1)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A088991.P11413194033584356553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  4 * ((a (n - 1) - (-a (n - 2))) * ((n : ℤ) - 1))

end

end A088991.P11413194033584356553

/-! ## A088991.P17499419091073080071

`4*(a(n-1)-round(-a(n-2)))*(n-1)` with `a(0)=1, a(1)=0`

`round` is left out, it is the identity on integers.
-/

namespace A088991.P17499419091073080071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  4 * ((a (n - 1) - (-a (n - 2))) * ((n : ℤ) - 1))

end

end A088991.P17499419091073080071

/-! ## A088991.P8198696220669697221

`(4-4*(1-a(n-1)-a(n-2)))*(n-1)` with `a(0)=1, a(1)=0`
-/

namespace A088991.P8198696220669697221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  (4 - 4 * (1 - a (n - 1) - a (n - 2))) * ((n : ℤ) - 1)

end

end A088991.P8198696220669697221

/-! ## A088991.P15109940745891742383

`A383313(n)*2^n`
-/

namespace A088991.P15109940745891742383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383313 n * (2 ^ n : ℤ)

end

end A088991.P15109940745891742383

/-! ## A088991.P13389286743638120008

`A000079(n)*A383313(n)`
-/

namespace A088991.P13389286743638120008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A383313 n

end

end A088991.P13389286743638120008

/-! ## A088991.P935443115853536278

`A011782(n+1)*A383313(n)`
-/

namespace A088991.P935443115853536278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (n + 1) * A383313 n

end

end A088991.P935443115853536278

/-!
# A088992: Derangement numbers d(n,5) where d(n,k) = k(n-1)(d(n-1,k) + d(n-2,k)), with d(0,k) = 1 and d(1,k) = 0.

The programs for A088992, there is no canonical definition to state claims against.
-/

/-! ## A088992.P5333568414058107596

`(n-1)*5*(a(n-1)+a(n-2))` with `a(0)=1, a(1)=0`
-/

namespace A088992.P5333568414058107596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  ((n : ℤ) - 1) * (5 * (a (n - 1) + a (n - 2)))

end

end A088992.P5333568414058107596

/-! ## A088992.P13232800302691637201

`5*(n-1)*(a(n-1)-ceil(-a(n-2)))` with `a(0)=1, a(1)=0`

`ceil` is left out, it is the identity on integers.
-/

namespace A088992.P13232800302691637201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  5 * (((n : ℤ) - 1) * (a (n - 1) - (-a (n - 2))))

end

end A088992.P13232800302691637201

/-! ## A088992.P10337515710245699415

`5*(a(n-1)-(char[1]-a(n-2)))*(n-1)` with `a(0)=1, a(1)=0`
-/

namespace A088992.P10337515710245699415
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  5 * ((a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))) * ((n : ℤ) - 1))

end

end A088992.P10337515710245699415

/-!
# A088993: Primes such that exactly five of them occur between consecutive prime-indexed primes.

The programs for A088993, there is no canonical definition to state claims against.
-/

/-! ## A088993.P8475540262605105114

`A000040(A271232(1+n))`
-/

namespace A088993.P8475540262605105114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A271232 (1 + n)).toNat

end

end A088993.P8475540262605105114

/-! ## A088993.P8642528606935468624

`A008578(A271232(1+n)+1)`
-/

namespace A088993.P8642528606935468624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A271232 (1 + n) + 1).toNat

end

end A088993.P8642528606935468624

/-! ## A088993.P7010613472145335916

`A045319(A271232(1+n)-1)`
-/

namespace A088993.P7010613472145335916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A271232 (1 + n) - 1).toNat

end

end A088993.P7010613472145335916

/-! ## A088993.P10297367389099684154

`A045344(A271232(n+1)-1)`
-/

namespace A088993.P10297367389099684154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (A271232 (n + 1) - 1).toNat

end

end A088993.P10297367389099684154

/-! ## A088993.P17767676373380700890

`A065091(A271232(n+1)-1)`
-/

namespace A088993.P17767676373380700890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A271232 (n + 1) - 1).toNat

end

end A088993.P17767676373380700890

/-! ## A088993.P9060554078621901508

`A004139(A271232(n+1)-2)`
-/

namespace A088993.P9060554078621901508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (A271232 (n + 1) - 2).toNat

end

end A088993.P9060554078621901508

/-! ## A088993.P16163270172261914078

`A215848(A271232(n+1)-2)`
-/

namespace A088993.P16163270172261914078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (A271232 (n + 1) - 2).toNat

end

end A088993.P16163270172261914078

/-! ## A088993.P16553553058860031777

`A073846(2*A271232(n+1))`
-/

namespace A088993.P16553553058860031777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (2 * A271232 (n + 1)).toNat

end

end A088993.P16553553058860031777

/-!
# A088994: Number of permutations in the symmetric group S_n such that the size of their centralizer is odd.

The programs for A088994, there is no canonical definition to state claims against.
-/

/-! ## A088994.P16387892590179072522

`n!-A088335(n)`
-/

namespace A088994.P16387892590179072522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - A088335 n

end

end A088994.P16387892590179072522

/-! ## A088994.P10196312410721437835

`A000142(n)-A088335(n)`
-/

namespace A088994.P10196312410721437835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n - A088335 n

end

end A088994.P10196312410721437835

/-! ## A088994.P17240542172361765938

`Δ[A003422(n)]-A088335(n)`
-/

namespace A088994.P17240542172361765938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003422 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A088335 n

end

end A088994.P17240542172361765938

/-!
# A088996: Triangle T(n, k) read by rows: T(n, k) = Sum_{j=0..n} binomial(j, n-k) * |Stirling1(n, n-j)|.

The programs for A088996, the canonical program `A088996.P12318536469646098552` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A088996 has offset 0).

The definition of A088996 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A088996.P12318536469646098552

`row(n)*T(n-1,k-1)+(row(n)-1)*T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A088996

/-- `row(n)*T(n-1,k-1)+(row(n)-1)*T(n-1,k)` -/
def P12318536469646098552.Spec : Prop :=
  ∀ n, P12318536469646098552.a n = A088996 n

theorem P12318536469646098552.correct : P12318536469646098552.Spec := by
  intro n
  simp only [A088996]

end A088996

/-! ## A088996.P15028019250206448578

`(T(n-1,k-1)+T(n-1,k))*row(n)-T(n-1,k)` with `a(0)=1`
-/

namespace A088996.P15028019250206448578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n) * (SequenceMachineLib.triRow n : ℤ) - SequenceMachineLib.triUp a n

end

end A088996.P15028019250206448578

namespace A088996

/-- `(T(n-1,k-1)+T(n-1,k))*row(n)-T(n-1,k)` -/
def P15028019250206448578.Spec : Prop :=
  ∀ n, P15028019250206448578.a n = A088996 n

end A088996

/-! ## A088996.P12070998005351346783

`row(n)*T(n-1,k-1)-(1-row(n))*T(n-1,k)` with `a(0)=1`
-/

namespace A088996.P12070998005351346783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triRow n : ℤ) * SequenceMachineLib.triUpLeft a n - (1 - (SequenceMachineLib.triRow n : ℤ)) * SequenceMachineLib.triUp a n

end

end A088996.P12070998005351346783

namespace A088996

/-- `row(n)*T(n-1,k-1)-(1-row(n))*T(n-1,k)` -/
def P12070998005351346783.Spec : Prop :=
  ∀ n, P12070998005351346783.a n = A088996 n

/-- Found by the tactic `unfold_ring`. -/
theorem P12070998005351346783.correct : P12070998005351346783.Spec := by
  intro n
  simp only [A088996, Nat.add_sub_cancel, A088996.P12070998005351346783.a, A088996.P12318536469646098552.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A088996

/-! ## A088996.P15741961018657617423

`A275926(A148038(n))+A156815(n)`
-/

namespace A088996.P15741961018657617423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275926 (A148038 n).toNat + A156815 n

end

end A088996.P15741961018657617423

namespace A088996

/-- `A275926(A148038(n))+A156815(n)` -/
def P15741961018657617423.Spec : Prop :=
  ∀ n, P15741961018657617423.a n = A088996 n

end A088996

/-! ## A088996.P9752445667227641879

`A225479(n)+A151795(A350256(n))`
-/

namespace A088996.P9752445667227641879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225479 n + A151795 (A350256 n).toNat

end

end A088996.P9752445667227641879

namespace A088996

/-- `A225479(n)+A151795(A350256(n))` -/
def P9752445667227641879.Spec : Prop :=
  ∀ n, P9752445667227641879.a n = A088996 n

end A088996

/-!
# A088997: Base-10 numbers such that a(n) plus any nonnegative palindrome less than a(n) does not yield a palindrome.

The programs for A088997, there is no canonical definition to state claims against.
-/

/-! ## A088997.P9686366949178941656

`A001704(∑[A004108(n)!])`
-/

namespace A088997.P9686366949178941656
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A004108 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001704 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A088997.P9686366949178941656

/-!
# A088998: Flip 6,9 primes.

The programs for A088998, there is no canonical definition to state claims against.
-/

/-! ## A088998.P14475972211401258660

`p?[gcd(n, A222251(n))*A222251(n)]`
-/

namespace A088998.P14475972211401258660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (n : ℤ) (A222251 n) : ℤ) * A222251 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A088998.P14475972211401258660

/-! ## A088998.P61188249549307971

`p?[A088999(n+1)]`
-/

namespace A088998.P61188249549307971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088999 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A088998.P61188249549307971

/-! ## A088998.P12733762558946323401

`filter[A088999(n+1), A010051(#)]`
-/

namespace A088998.P12733762558946323401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088999 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A088998.P12733762558946323401

/-! ## A088998.P1730126288020019009

`filter[A088999(n+1), A080339(#)]`
-/

namespace A088998.P1730126288020019009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088999 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A088998.P1730126288020019009

/-! ## A088998.P17726606929836032438

`filter[A088999(n+1), A080545(#)]`
-/

namespace A088998.P17726606929836032438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088999 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080545 (f1 j).toNat = 1) n)

end

end A088998.P17726606929836032438

/-!
# A088999: Flip 6,9 numbers: if number k contains decimal digit '6' or '9', then flip all occurrences of '6' to '9' and vice versa.

The programs for A088999, there is no canonical definition to state claims against.
-/

/-! ## A088999.P5160136305135236448

`A222251(comp[lcm(n, A222251(n))])`
-/

namespace A088999.P5160136305135236448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (A222251 n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222251 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A088999.P5160136305135236448

/-! ## A088999.P16833849834430938171

`A084192(∑[n])-4*(n-2*or(1, n))`
-/

namespace A088999.P16833849834430938171
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084192 (∑ j ∈ Finset.range (n + 1), f1 j) - 4 * ((n : ℤ) - (2 * Nat.lor 1 n : ℤ))

end

end A088999.P16833849834430938171

/-! ## A088999.P11757990992272529647

`A115302(A088520(A092259(n+1)))-(n+1)`
-/

namespace A088999.P11757990992272529647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115302 (A088520 (A092259 (n + 1)).toNat).toNat - (n + 1 : ℤ)

end

end A088999.P11757990992272529647

