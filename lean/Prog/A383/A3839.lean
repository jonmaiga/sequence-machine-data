import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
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
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C038
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A383900: Square array A(n,k), n>=0, k>=0, read by antidiagonals downwards, where column k is the expansion of Product_{j=0..k} (1 + j*x)/(1 - j*x).

The programs for A383900, there is no canonical definition to state claims against.
-/

/-! ## A383900.P16396039158749562146

`T(n-1,k)+(T(n-2,k-1)+T(n-1,k-1))*(row(n)-col(n))` with `a(0)=1`
-/

namespace A383900.P16396039158749562146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triUpLeft a n) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))

end

end A383900.P16396039158749562146

/-! ## A383900.P7223775023772836344

`A175197(A249157(1+n))`
-/

namespace A383900.P7223775023772836344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175197 (A249157 (1 + n)).toNat

end

end A383900.P7223775023772836344

/-! ## A383900.P477495681592749454

`A195310(A277410(n+1)+1)`
-/

namespace A383900.P477495681592749454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195310 (A277410 (n + 1) + 1).toNat

end

end A383900.P477495681592749454

/-! ## A383900.P17698066073268999200

`A214075(n)*A296132(A261763(n))`
-/

namespace A383900.P17698066073268999200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214075 n * A296132 (A261763 n).toNat

end

end A383900.P17698066073268999200

/-! ## A383900.P12613923814537193063

`gcd(A341935(A362787(n)), A362787(n))`
-/

namespace A383900.P12613923814537193063
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A341935 (A362787 n).toNat) (A362787 n)

end

end A383900.P12613923814537193063

/-!
# A383902: Square table read by ascending antidiagonals where T(n,k) = binomial(k+2^n-2,k).

The programs for A383902, there is no canonical definition to state claims against.
-/

/-! ## A383902.P18191892785687271928

`A383905(∑[char[∑[n]]]²-n-1)`
-/

namespace A383902.P18191892785687271928
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383905 ((((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - (n : ℤ) - 1).toNat

end

end A383902.P18191892785687271928

/-! ## A383902.P7526706109717214993

`A209859(A323837(n))`
-/

namespace A383902.P7526706109717214993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209859 (A323837 n).toNat

end

end A383902.P7526706109717214993

/-! ## A383902.P4941044635898073610

`A151509(A015161(n)+n+1)`
-/

namespace A383902.P4941044635898073610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151509 (A015161 n + (n + 1 : ℤ)).toNat

end

end A383902.P4941044635898073610

/-! ## A383902.P8600487602067823665

`A048993(A001221(2^n)+n)`
-/

namespace A383902.P8600487602067823665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048993 (A001221 (2 ^ n) + (n : ℤ)).toNat

end

end A383902.P8600487602067823665

/-! ## A383902.P3541989084297368163

`A272414(A322013(n+1))`
-/

namespace A383902.P3541989084297368163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272414 (A322013 (n + 1)).toNat

end

end A383902.P3541989084297368163

/-!
# A383904: a(n) is the number of complement pairs of primitive 2n-bead balanced binary necklaces.

The programs for A383904, there is no canonical definition to state claims against.
-/

/-! ## A383904.P1735089894574574994

`(A022553(n)-A000048(n))/2`
-/

namespace A383904.P1735089894574574994
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022553 n - A000048 n : ℚ) / 2

end

end A383904.P1735089894574574994

/-! ## A383904.P17659117679453345840

`A045632(n)-A000048(n)`
-/

namespace A383904.P17659117679453345840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045632 n - A000048 n

end

end A383904.P17659117679453345840

/-! ## A383904.P17215183851483063962

`A386388(n)-A387130(n)`
-/

namespace A383904.P17215183851483063962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386388 n - A387130 n

end

end A383904.P17215183851483063962

/-! ## A383904.P15135425397410556311

`A022553(n)-A045632(n)`
-/

namespace A383904.P15135425397410556311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022553 n - A045632 n

end

end A383904.P15135425397410556311

/-! ## A383904.P10088391955064009532

`A003239(n)-A386946(n)-A045632(n)`
-/

namespace A383904.P10088391955064009532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003239 n - A386946 n - A045632 n

end

end A383904.P10088391955064009532

/-! ## A383904.P234477763312568979

`2*A045628(n)-A045680(n)-A045632(n)`
-/

namespace A383904.P234477763312568979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A045628 n - A045680 n - A045632 n

end

end A383904.P234477763312568979

/-! ## A383904.P9674458302812737619

`A289978((∑[n]+1)%∑[n+1])-A045632(n)`
-/

namespace A383904.P9674458302812737619
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289978 ((∑ j ∈ Finset.range (n + 1), f1 j + 1) % (∑ j ∈ Finset.range (n + 1), f2 j)) - A045632 n

end

end A383904.P9674458302812737619

/-! ## A383904.P14616332783940011343

`A045632(n)-A053633(A212342(n))`
-/

namespace A383904.P14616332783940011343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045632 n - A053633 (A212342 n).toNat

end

end A383904.P14616332783940011343

/-! ## A383904.P5495575390390003892

`A289978(A133263(n)-1)-A045632(n)`
-/

namespace A383904.P5495575390390003892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289978 (A133263 n - 1).toNat - A045632 n

end

end A383904.P5495575390390003892

/-!
# A383905: Square table read by descending antidiagonals where T(n,k) = binomial(k+2^n-2,k).

The programs for A383905, there is no canonical definition to state claims against.
-/

/-! ## A383905.P9008143679952479076

`A383902(∑[char[∑[n]]]²-n-1)`
-/

namespace A383905.P9008143679952479076
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383902 ((((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - (n : ℤ) - 1).toNat

end

end A383905.P9008143679952479076

/-!
# A383906: Semiprimes k such that the sums of the even digits of k and of the odd digits of k are equal.

The programs for A383906, the canonical program `A383906.P235347200383278698` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383906 has offset 1).

The definition of A383906 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 709 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A383906.P235347200383278698

`∩[A001358(n+1), A036301(n+1)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A383906

/-- `∩[A001358(n+1), A036301(n+1)]` -/
def P235347200383278698.Spec : Prop :=
  ∀ n, (P235347200383278698.a n : ℤ) = A383906 (n + 1)

theorem P235347200383278698.correct : P235347200383278698.Spec := by
  intro n
  simp only [A383906, Nat.add_sub_cancel]

end A383906

/-! ## A383906.P9759397842798239747

`filter[A036301(2+n), A064911(#)]`
-/

namespace A383906.P9759397842798239747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036301 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A383906.P9759397842798239747

namespace A383906

/-- `filter[A036301(2+n), A064911(#)]` -/
def P9759397842798239747.Spec : Prop :=
  ∀ n, P9759397842798239747.a n = A383906 (n + 1)

end A383906

/-! ## A383906.P11313800302053482231

`∩[A036301(n+1), A176540(n+1)]`
-/

namespace A383906.P11313800302053482231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036301 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176540 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383906.P11313800302053482231

namespace A383906

/-- `∩[A036301(n+1), A176540(n+1)]` -/
def P11313800302053482231.Spec : Prop :=
  ∀ n, (P11313800302053482231.a n : ℤ) = A383906 (n + 1)

end A383906

/-! ## A383906.P9398305782103069050

`eq[n, A374897(A304439(n))]`
-/

namespace A383906.P9398305782103069050
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374897 (A304439 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A383906.P9398305782103069050

namespace A383906

/-- `eq[n, A374897(A304439(n))]` -/
def P9398305782103069050.Spec : Prop :=
  ∀ n, (P9398305782103069050.a n : ℤ) = A383906 (n + 1)

end A383906

/-!
# A383907: Echo primes: primes p such that the greatest prime factor of p-1 is a suffix of p.

The programs for A383907, there is no canonical definition to state claims against.
-/

/-! ## A383907.P14342879224734299981

`p?[A383896(n+1)]`
-/

namespace A383907.P14342879224734299981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383896 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A383907.P14342879224734299981

/-! ## A383907.P12343816359742996516

`∩[A009087(n+1), A383896(n+1)]`
-/

namespace A383907.P12343816359742996516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009087 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383896 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383907.P12343816359742996516

/-! ## A383907.P15787896506732821782

`∩[A038680(n+1), A383896(n+1)]`
-/

namespace A383907.P15787896506732821782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038680 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383896 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383907.P15787896506732821782

/-! ## A383907.P4338680495047268742

`∩[A000040(n+1), A383896(n+1)]`
-/

namespace A383907.P4338680495047268742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383896 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383907.P4338680495047268742

/-! ## A383907.P14081541917677284789

`∩[A004139(n+1), A383896(n+1)]`
-/

namespace A383907.P14081541917677284789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383896 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383907.P14081541917677284789

/-! ## A383907.P13367348474130892814

`∩[A006005(n+1), A383896(n+1)]`
-/

namespace A383907.P13367348474130892814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383896 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383907.P13367348474130892814

/-! ## A383907.P1812861506771461068

`∩[A008578(n+1), A383896(n+1)]`
-/

namespace A383907.P1812861506771461068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383896 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383907.P1812861506771461068

/-! ## A383907.P7392522788062168703

`∩[A033946(n+1), A383896(n+1)]`
-/

namespace A383907.P7392522788062168703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383896 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383907.P7392522788062168703

/-! ## A383907.P2264818103995482815

`∩[A045319(n+1), A383896(n+1)]`
-/

namespace A383907.P2264818103995482815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383896 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383907.P2264818103995482815

/-! ## A383907.P4814310187010151046

`∩[A045344(n+1), A383896(n+1)]`
-/

namespace A383907.P4814310187010151046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383896 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383907.P4814310187010151046

/-!
# A383909: In the base 4 expansion of n, map: 0 -> 20, 1 -> 21, 2 -> 30, 3 -> 31.

The programs for A383909, there is no canonical definition to state claims against.
-/

/-! ## A383909.P14040716574187529989

`A060864(A124516(n+1))+n`
-/

namespace A383909.P14040716574187529989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060864 (A124516 (n + 1)).toNat + (n : ℤ)

end

end A383909.P14040716574187529989

/-!
# A383910: Expansion of Product_{k=0..3} (1 + k*x)/(1 - k*x).

The programs for A383910, the canonical program `A383910.P8211624234500359538` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383910 has offset 0).

The definition of A383910 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A383910.P8211624234500359538

`6*a(n-1)-11*a(n-2)+6*a(n-3)` with `a(0)=1, a(1)=12, a(2)=72, a(3)=312`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383910

/-- `6*a(n-1)-11*a(n-2)+6*a(n-3)` -/
def P8211624234500359538.Spec : Prop :=
  ∀ n, P8211624234500359538.a n = A383910 n

theorem P8211624234500359538.correct : P8211624234500359538.Spec := by
  intro n
  simp only [A383910]

end A383910

/-! ## A383910.P11055621592980413711

`A366058(n)+6*A091344(n)`
-/

namespace A383910.P11055621592980413711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366058 n + 6 * A091344 n

end

end A383910.P11055621592980413711

namespace A383910

/-- `A366058(n)+6*A091344(n)` -/
def P11055621592980413711.Spec : Prop :=
  ∀ n, P11055621592980413711.a n = A383910 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11055621592980413711.correct : P11055621592980413711.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383910] [A383910.P11055621592980413711.a, A383910.P8211624234500359538.a] [A091344, A091344.P9314832849917747821.a, A366058, A366058.P15991970352664156073.f1, A366058.P15991970352664156073.a]

end A383910

/-! ## A383910.P11346561986230134680

`A372148(n+1)-2*A091344(n)`
-/

namespace A383910.P11346561986230134680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372148 (n + 1) - 2 * A091344 n

end

end A383910.P11346561986230134680

namespace A383910

/-- `A372148(n+1)-2*A091344(n)` -/
def P11346561986230134680.Spec : Prop :=
  ∀ n, P11346561986230134680.a n = A383910 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11346561986230134680.correct : P11346561986230134680.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383910] [A383910.P11346561986230134680.a, A383910.P8211624234500359538.a] [A091344, A091344.P9314832849917747821.a, A372148, A372148.P5993108117007690091.a]

end A383910

/-! ## A383910.P6308796685813292234

`A383900(eq[3, A025581(n)])`
-/

namespace A383910.P6308796685813292234
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383900 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A383910.P6308796685813292234

namespace A383910

/-- `A383900(eq[3, A025581(n)])` -/
def P6308796685813292234.Spec : Prop :=
  ∀ n, P6308796685813292234.a n = A383910 n

end A383910

/-!
# A383911: Expansion of Product_{k=0..4} (1 + k*x)/(1 - k*x).

The programs for A383911, the canonical program `A383911.P13606611818806099941` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383911 has offset 0).

The definition of A383911 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 164 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A383911.P13606611818806099941

`A383913(n)+A383913(n)-A383910(n)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A383911

/-- `A383913(n)+A383913(n)-A383910(n)` -/
def P13606611818806099941.Spec : Prop :=
  ∀ n, P13606611818806099941.a n = A383911 n

theorem P13606611818806099941.correct : P13606611818806099941.Spec := by
  intro n
  simp only [A383911]

end A383911

/-! ## A383911.P15909983966789597300

`A383900(A052905(2+n))`
-/

namespace A383911.P15909983966789597300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383900 (A052905 (2 + n)).toNat

end

end A383911.P15909983966789597300

namespace A383911

/-- `A383900(A052905(2+n))` -/
def P15909983966789597300.Spec : Prop :=
  ∀ n, P15909983966789597300.a n = A383911 n

end A383911

/-!
# A383912: Expansion of (1+x) * (1+2*x)/((1-x) * (1-2*x) * (1-3*x)).

The programs for A383912, the canonical program `A383912.P10099894049125275689` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383912 has offset 0).

The definition of A383912 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+3x+2x^2)/(1-6x+11x^2-6x^3))` (program `A383912.P10099894049125275689`, by `A383912.P10099894049125275689.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A383912.P10099894049125275689

`ogf((1+3x+2x^2)/(1-6x+11x^2-6x^3))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383912

/-- `ogf((1+3x+2x^2)/(1-6x+11x^2-6x^3))` -/
def P10099894049125275689.Spec : Prop :=
  ∀ n, P10099894049125275689.a n = A383912 n

theorem P10099894049125275689.correct : P10099894049125275689.Spec := by
  intro n
  simp only [A383912]

end A383912

/-! ## A383912.P5514200527146293953

`10*3^n-3*2^(n+2)+3`
-/

namespace A383912.P5514200527146293953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 * 3 ^ n : ℤ) - (3 * 2 ^ (n + 2) : ℤ) + 3

end

end A383912.P5514200527146293953

namespace A383912

/-- `10*3^n-3*2^(n+2)+3` -/
def P5514200527146293953.Spec : Prop :=
  ∀ n, P5514200527146293953.a n = A383912 n

/-- Found by the tactic `generating_function`. -/
theorem P5514200527146293953.correct : P5514200527146293953.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A383912, Nat.add_sub_cancel, A383912.P5514200527146293953.a, A383912.P10099894049125275689.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A383912

/-! ## A383912.P13508743796056940410

`6*a(n-1)-11*a(n-2)+6*a(n-3)` with `a(0)=1, a(1)=9, a(2)=45`
-/

namespace A383912.P13508743796056940410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 9, 45] fun n a =>
  6 * a (n - 1) - 11 * a (n - 2) + 6 * a (n - 3)

end

end A383912.P13508743796056940410

namespace A383912

/-- `6*a(n-1)-11*a(n-2)+6*a(n-3)` -/
def P13508743796056940410.Spec : Prop :=
  ∀ n, P13508743796056940410.a n = A383912 n

/-- Found by the tactic `generating_function`. -/
theorem P13508743796056940410.correct : P13508743796056940410.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A383912, Nat.add_sub_cancel, A383912.P13508743796056940410.a, A383912.P10099894049125275689.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A383912

/-! ## A383912.P12102509070976201255

`∑[ogf((1+3x+2x^2)/(1-5x+6x^2))]`
-/

namespace A383912.P12102509070976201255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 2] [1, -5, 6] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A383912.P12102509070976201255

namespace A383912

/-- `∑[ogf((1+3x+2x^2)/(1-5x+6x^2))]` -/
def P12102509070976201255.Spec : Prop :=
  ∀ n, P12102509070976201255.a n = A383912 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12102509070976201255.correct : P12102509070976201255.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A383912, Nat.add_sub_cancel, A383912.P12102509070976201255.f1, A383912.P12102509070976201255.a, A383912.P10099894049125275689.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 3, 2] [1, -6, 11, -6] [1] [1, -6, 11, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 3, 2] [1, -5, 6] [1] [1, -5, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A383912

/-! ## A383912.P9557738352528689014

`3*(A095121(n)+a(n-1))` with `a(0)=1`
-/

namespace A383912.P9557738352528689014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * (A095121 n + a (n - 1))

end

end A383912.P9557738352528689014

namespace A383912

/-- `3*(A095121(n)+a(n-1))` -/
def P9557738352528689014.Spec : Prop :=
  ∀ n, P9557738352528689014.a n = A383912 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9557738352528689014.correct : P9557738352528689014.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383912] [A383912.P9557738352528689014.a, A383912.P10099894049125275689.a] [A095121, A095121.P4101196610852856255.a]

end A383912

/-! ## A383912.P7802051034830386344

`∑{#}[n, C(n, #)*A321237(#+1)]`
-/

namespace A383912.P7802051034830386344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A321237 (k + 1)

end

end A383912.P7802051034830386344

namespace A383912

/-- `∑{#}[n, C(n, #)*A321237(#+1)]` -/
def P7802051034830386344.Spec : Prop :=
  ∀ n, P7802051034830386344.a n = A383912 n

end A383912

/-! ## A383912.P1015088411382864751

`record[3*(a(n-1)-A122958(n))]` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A383912.P1015088411382864751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1] fun n f1 =>
  3 * (f1 (n - 1) - A122958 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A383912.P1015088411382864751

namespace A383912

/-- `record[3*(a(n-1)-A122958(n))]` -/
def P1015088411382864751.Spec : Prop :=
  ∀ n, P1015088411382864751.a n = A383912 n

end A383912

/-!
# A383913: Expansion of (1+x) * (1+2*x) * (1+3*x)/((1-x) * (1-2*x) * (1-3*x) * (1-4*x)).

The programs for A383913, the canonical program `A383913.P8870609054975775532` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383913 has offset 0).

The definition of A383913 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+6x+11x^2+6x^3)/(1-10x+35x^2-50x^3+24x^4))` (program `A383913.P8870609054975775532`, by `A383913.P8870609054975775532.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A383913.P12591266012079778789

`35*4^n-20*3^(n+1)+15*2^(n+1)-4`
-/

namespace A383913.P12591266012079778789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (35 * 4 ^ n : ℤ) - (20 * 3 ^ (n + 1) : ℤ) + (15 * 2 ^ (n + 1) : ℤ) - 4

end

end A383913.P12591266012079778789

namespace A383913

/-- `35*4^n-20*3^(n+1)+15*2^(n+1)-4` -/
def P12591266012079778789.Spec : Prop :=
  ∀ n, P12591266012079778789.a n = A383913 n

/-- Found by the tactic `generating_function`. -/
theorem P12591266012079778789.correct : P12591266012079778789.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A383913, Nat.add_sub_cancel, A383913.P12591266012079778789.a, A383913.P8870609054975775532.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A383913

/-! ## A383913.P8870609054975775532

`ogf((1+6x+11x^2+6x^3)/(1-10x+35x^2-50x^3+24x^4))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383913

/-- `ogf((1+6x+11x^2+6x^3)/(1-10x+35x^2-50x^3+24x^4))` -/
def P8870609054975775532.Spec : Prop :=
  ∀ n, P8870609054975775532.a n = A383913 n

theorem P8870609054975775532.correct : P8870609054975775532.Spec := by
  intro n
  simp only [A383913]

end A383913

/-! ## A383913.P8530244668495114987

`10*a(n-1)-35*a(n-2)+50*a(n-3)-24*a(n-4)` with `a(0)=1, a(1)=16, a(2)=136, a(3)=856`
-/

namespace A383913.P8530244668495114987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 16, 136, 856] fun n a =>
  10 * a (n - 1) - 35 * a (n - 2) + 50 * a (n - 3) - 24 * a (n - 4)

end

end A383913.P8530244668495114987

namespace A383913

/-- `10*a(n-1)-35*a(n-2)+50*a(n-3)-24*a(n-4)` -/
def P8530244668495114987.Spec : Prop :=
  ∀ n, P8530244668495114987.a n = A383913 n

/-- Found by the tactic `generating_function`. -/
theorem P8530244668495114987.correct : P8530244668495114987.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A383913, Nat.add_sub_cancel, A383913.P8530244668495114987.a, A383913.P8870609054975775532.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A383913

/-! ## A383913.P640324098651992930

`A172108(A000217(n+4)-n)`
-/

namespace A383913.P640324098651992930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172108 (A000217 (n + 4) - (n : ℤ)).toNat

end

end A383913.P640324098651992930

namespace A383913

/-- `A172108(A000217(n+4)-n)` -/
def P640324098651992930.Spec : Prop :=
  ∀ n, P640324098651992930.a n = A383913 n

end A383913

/-!
# A383915: Number of points enclosed by the unique circle that goes through the 8 points (-n, 0), (-n, 1), (0, n+1), (1, n+1), (n+1, 1), (n+1, 0), (1, -n), (0, -n).

The programs for A383915, the canonical program `A383915.P394767537302665195` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383915 has offset 1).

The definition of A383915 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A383915.P394767537302665195

`4*∑{#}[n, ceil(sqrt((n+1)²+n+1+1/2-(#+1-1/2)²)-1/2)]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383915

/-- `4*∑{#}[n, ceil(sqrt((n+1)²+n+1+1/2-(#+1-1/2)²)-1/2)]` -/
def P394767537302665195.Spec : Prop :=
  ∀ n, P394767537302665195.a n = A383915 (n + 1)

theorem P394767537302665195.correct : P394767537302665195.Spec := by
  intro n
  simp only [A383915, Nat.add_sub_cancel]

end A383915

/-! ## A383915.P3719227171690609631

`∑[4*A162431(n)]`
-/

namespace A383915.P3719227171690609631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A162431 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A383915.P3719227171690609631

namespace A383915

/-- `∑[4*A162431(n)]` -/
def P3719227171690609631.Spec : Prop :=
  ∀ n, P3719227171690609631.a n = A383915 (n + 1)

end A383915

/-! ## A383915.P9297091114429268698

`A053415(2*n+3)`
-/

namespace A383915.P9297091114429268698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053415 (2 * n + 3)

end

end A383915.P9297091114429268698

namespace A383915

/-- `A053415(2*n+3)` -/
def P9297091114429268698.Spec : Prop :=
  ∀ n, P9297091114429268698.a n = A383915 (n + 1)

end A383915

/-! ## A383915.P6754281562870686299

`A402005((n+1)*(2*n+3))`
-/

namespace A383915.P6754281562870686299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402005 ((n + 1) * (2 * n + 3))

end

end A383915.P6754281562870686299

namespace A383915

/-- `A402005((n+1)*(2*n+3))` -/
def P6754281562870686299.Spec : Prop :=
  ∀ n, P6754281562870686299.a n = A383915 (n + 1)

end A383915

/-! ## A383915.P434337588880797301

`A008574(∑[A162431(n)])`
-/

namespace A383915.P434337588880797301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162431 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A383915.P434337588880797301

namespace A383915

/-- `A008574(∑[A162431(n)])` -/
def P434337588880797301.Spec : Prop :=
  ∀ n, P434337588880797301.a n = A383915 (n + 1)

end A383915

/-! ## A383915.P18387763370783872728

`A008586(∑[A162431(n)])`
-/

namespace A383915.P18387763370783872728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162431 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008586 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A383915.P18387763370783872728

namespace A383915

/-- `A008586(∑[A162431(n)])` -/
def P18387763370783872728.Spec : Prop :=
  ∀ n, P18387763370783872728.a n = A383915 (n + 1)

end A383915

/-! ## A383915.P6115582718986202185

`record[A053415(n+3)/A038712(n+1)]`
-/

namespace A383915.P6115582718986202185
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053415 (n + 3) : ℚ) / (A038712 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A383915.P6115582718986202185

namespace A383915

/-- `record[A053415(n+3)/A038712(n+1)]` -/
def P6115582718986202185.Spec : Prop :=
  ∀ n, P6115582718986202185.a n = (A383915 (n + 1) : ℚ)

end A383915

/-!
# A383916: a(n) = Sum_{k=0..n} binomial(2*n, k) * (n-k)^(3*n).

The programs for A383916, the canonical program `A383916.P6964396090191679011` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383916 has offset 0).

The definition of A383916 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(2*n, #)*(n-#)^(3*n)]` (program `A383916.P6964396090191679011`, by `A383916.P6964396090191679011.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A383916.P6964396090191679011

`∑{#}[n, C(2*n, #)*(n-#)^(3*n)]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383916

/-- `∑{#}[n, C(2*n, #)*(n-#)^(3*n)]` -/
def P6964396090191679011.Spec : Prop :=
  ∀ n, P6964396090191679011.a n = A383916 n

theorem P6964396090191679011.correct : P6964396090191679011.Spec := by
  intro n
  simp only [A383916]

end A383916

/-!
# A383917: a(n) = Sum_{k=0..n} binomial(2*n, k) * (n-k)^(5*n).

The programs for A383917, the canonical program `A383917.P2873844813644659996` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383917 has offset 0).

The definition of A383917 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(2*n, #)*(n-#)^(5*n)]` (program `A383917.P2873844813644659996`, by `A383917.P2873844813644659996.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A383917.P2873844813644659996

`∑{#}[n, C(2*n, #)*(n-#)^(5*n)]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383917

/-- `∑{#}[n, C(2*n, #)*(n-#)^(5*n)]` -/
def P2873844813644659996.Spec : Prop :=
  ∀ n, P2873844813644659996.a n = A383917 n

theorem P2873844813644659996.correct : P2873844813644659996.Spec := by
  intro n
  simp only [A383917]

end A383917

/-!
# A383918: Primes made up of 0's and five 1's only.

The programs for A383918, there is no canonical definition to state claims against.
-/

/-! ## A383918.P11087294087778261320

`∩[A020449(n+1), A062341(n+1)]`
-/

namespace A383918.P11087294087778261320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020449 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062341 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383918.P11087294087778261320

/-! ## A383918.P14594943790174695676

`∩[A020449(n+1), A038447(n+1)]`
-/

namespace A383918.P14594943790174695676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020449 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038447 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383918.P14594943790174695676

/-! ## A383918.P11065989694748698364

`∩[A038447(n+1), A062341(n+1)]`
-/

namespace A383918.P11065989694748698364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038447 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062341 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383918.P11065989694748698364

/-! ## A383918.P11532385201887479427

`∩[A038447(n+1), A069598(n+1)]`
-/

namespace A383918.P11532385201887479427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038447 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069598 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383918.P11532385201887479427

/-! ## A383918.P11010091552234639142

`∩[A038447(n+1), A209930(n+1)]`
-/

namespace A383918.P11010091552234639142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038447 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209930 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383918.P11010091552234639142

/-! ## A383918.P715904098584991435

`∩[A062341(n+1), A209930(n+1)]`
-/

namespace A383918.P715904098584991435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062341 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209930 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383918.P715904098584991435

/-! ## A383918.P15453442388700333158

`∩[A038447(n+1), A385345(n+1)]`
-/

namespace A383918.P15453442388700333158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038447 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385345 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383918.P15453442388700333158

/-! ## A383918.P2692049420289874749

`∩[A062341(n+1), A385345(n+1)]`
-/

namespace A383918.P2692049420289874749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062341 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385345 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383918.P2692049420289874749

/-! ## A383918.P6151288457693494327

`∩[A062341(n+1), A007088(n)]`
-/

namespace A383918.P6151288457693494327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062341 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383918.P6151288457693494327

/-! ## A383918.P13648217035134748065

`∩[A062341(n+1), A077813(n+1)]`
-/

namespace A383918.P13648217035134748065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062341 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077813 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383918.P13648217035134748065

/-! ## A383918.P469914133044997719

`∩[A062341(n+1), A280049(n+1)]`
-/

namespace A383918.P469914133044997719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062341 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280049 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383918.P469914133044997719

/-! ## A383918.P1773910990434048910

`∩[A037415(n+1), A062341(n+1)]`
-/

namespace A383918.P1773910990434048910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037415 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062341 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383918.P1773910990434048910

/-!
# A383919: Primes made up of 0's and seven 1's only.

The programs for A383919, there is no canonical definition to state claims against.
-/

/-! ## A383919.P18442885720959723355

`∩[A020449(n+1), A038449(n+1)]`
-/

namespace A383919.P18442885720959723355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020449 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038449 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383919.P18442885720959723355

/-! ## A383919.P3301695252425909185

`∩[A038449(n+1), A069598(n+1)]`
-/

namespace A383919.P3301695252425909185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038449 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069598 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383919.P3301695252425909185

/-! ## A383919.P5206164029281716924

`∩[A038449(n+1), A209930(n+1)]`
-/

namespace A383919.P5206164029281716924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038449 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209930 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383919.P5206164029281716924

/-! ## A383919.P5593535796475467892

`∩[A038449(n+1), A385345(n+1)]`
-/

namespace A383919.P5593535796475467892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038449 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385345 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383919.P5593535796475467892

/-!
# A383920: Smallest m such that sigma(m) >= n*m/2.

The programs for A383920, there is no canonical definition to state claims against.
-/

/-! ## A383920.P10632184255279099470

`A136339(A069916(n+1))`
-/

namespace A383920.P10632184255279099470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136339 (A069916 (n + 1)).toNat

end

end A383920.P10632184255279099470

/-! ## A383920.P18024247435552683048

`A333665(A070211(n+1))`
-/

namespace A383920.P18024247435552683048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333665 (A070211 (n + 1)).toNat

end

end A383920.P18024247435552683048

/-!
# A383921: Least integer k for which sigma(k - x) + sigma(k + x) >= n*k has at least one solution.

The programs for A383921, there is no canonical definition to state claims against.
-/

/-! ## A383921.P1182241706956122503

`A333219(A272662(n))+A236863(n)`
-/

namespace A383921.P1182241706956122503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333219 (A272662 n).toNat + A236863 n

end

end A383921.P1182241706956122503

/-! ## A383921.P12654620910131603595

`A333219(A272662(n))+A241467(n+1)`
-/

namespace A383921.P12654620910131603595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333219 (A272662 n).toNat + A241467 (n + 1)

end

end A383921.P12654620910131603595

/-!
# A383922: a(n) = A002104(n) + A002104(n+1) - 1.

The programs for A383922, the canonical program `A383922.P6416788775665426922` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383922 has offset 0).

The definition of A383922 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A383922.P16274343366181194762

`n*a(n-1)-a(n-2)-(n-2)*a(n-3)+4` with `a(0)=0, a(1)=3, a(2)=10`
-/

namespace A383922.P16274343366181194762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3, 10] fun n a =>
  (n : ℤ) * a (n - 1) - a (n - 2) - ((n : ℤ) - 2) * a (n - 3) + 4

end

end A383922.P16274343366181194762

namespace A383922

/-- `n*a(n-1)-a(n-2)-(n-2)*a(n-3)+4` -/
def P16274343366181194762.Spec : Prop :=
  ∀ n, P16274343366181194762.a n = A383922 n

end A383922

/-! ## A383922.P6416788775665426922

`A002104(n)+A002104(n+1)-1`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A383922

/-- `A002104(n)+A002104(n+1)-1` -/
def P6416788775665426922.Spec : Prop :=
  ∀ n, P6416788775665426922.a n = A383922 n

theorem P6416788775665426922.correct : P6416788775665426922.Spec := by
  intro n
  simp only [A383922]

end A383922

/-! ## A383922.P7641225744630374526

`A002104(n)+A001338(n+1)`
-/

namespace A383922.P7641225744630374526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002104 n + A001338 (n + 1)

end

end A383922.P7641225744630374526

namespace A383922

/-- `A002104(n)+A001338(n+1)` -/
def P7641225744630374526.Spec : Prop :=
  ∀ n, P7641225744630374526.a n = A383922 n

end A383922

/-! ## A383922.P11730443258435396423

`A002104(n+1)+A002104(n)-1`
-/

namespace A383922.P11730443258435396423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002104 (n + 1) + (A002104 n - 1)

end

end A383922.P11730443258435396423

namespace A383922

/-- `A002104(n+1)+A002104(n)-1` -/
def P11730443258435396423.Spec : Prop :=
  ∀ n, P11730443258435396423.a n = A383922 n

/-- Found by the tactic `unfold_ring`. -/
theorem P11730443258435396423.correct : P11730443258435396423.Spec := by
  intro n
  simp only [A383922, Nat.add_sub_cancel, A383922.P11730443258435396423.a, A383922.P6416788775665426922.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A383922

/-! ## A383922.P8624712837576069158

`A001338(n+1)+(∑[A054091(n)]-1)/2`
-/

namespace A383922.P8624712837576069158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054091 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001338 (n + 1) : ℚ) + ((∑ j ∈ Finset.range (n + 1), f1 j - 1 : ℤ) : ℚ) / 2

end

end A383922.P8624712837576069158

namespace A383922

/-- `A001338(n+1)+(∑[A054091(n)]-1)/2` -/
def P8624712837576069158.Spec : Prop :=
  ∀ n, P8624712837576069158.a n = (A383922 n : ℚ)

end A383922

/-! ## A383922.P5025175894410385110

`A001338(n+1)+∑[A143409(∑[n]-n)]-1`
-/

namespace A383922.P5025175894410385110
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143409 (∑ j ∈ Finset.range (n + 1), f2 j - n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001338 (n + 1) + (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A383922.P5025175894410385110

namespace A383922

/-- `A001338(n+1)+∑[A143409(∑[n]-n)]-1` -/
def P5025175894410385110.Spec : Prop :=
  ∀ n, P5025175894410385110.a n = A383922 n

end A383922

/-! ## A383922.P1533908801289406803

`A002104(n)+A007526(n)+A002104(n)`
-/

namespace A383922.P1533908801289406803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002104 n + (A007526 n + A002104 n)

end

end A383922.P1533908801289406803

namespace A383922

/-- `A002104(n)+A007526(n)+A002104(n)` -/
def P1533908801289406803.Spec : Prop :=
  ∀ n, P1533908801289406803.a n = A383922 n

end A383922

/-!
# A383923: Numbers of the form m^p where both p and (m^(p^2) - 1)/(m^p - 1) are prime.

The programs for A383923, there is no canonical definition to state claims against.
-/

/-! ## A383923.P12504003499434600188

`A395985(A383924(n+1))`
-/

namespace A383923.P12504003499434600188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395985 (A383924 (n + 1)).toNat

end

end A383923.P12504003499434600188

/-! ## A383923.P16171951560643477843

`A059711(A000041(n)*A383924(n+1))`
-/

namespace A383923.P16171951560643477843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059711 (A000041 n * A383924 (n + 1)).toNat

end

end A383923.P16171951560643477843

/-!
# A383924: Primes of the form (m^(p^2) - 1)/(m^p - 1) with a prime p, sorted with respect to the value of m^p.

The programs for A383924, there is no canonical definition to state claims against.
-/

/-! ## A383924.P10457267355451782302

`A331806(A383923(n+1)^A008284(n+1))`
-/

namespace A383924.P10457267355451782302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331806 (SequenceMachineLib.roundAway ((A383923 (n + 1) : ℚ) ^ (A008284 (n + 1) : ℤ))).toNat

end

end A383924.P10457267355451782302

/-! ## A383924.P6474892137262640518

`A331806(A383923(n+1))%A105656(3*n+4)`
-/

namespace A383924.P6474892137262640518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A331806 (A383923 (n + 1)).toNat) (A105656 (3 * n + 4))

end

end A383924.P6474892137262640518

/-!
# A383925: Primes of the form (m^(p^2) - 1)/(m^p - 1) with prime p and integer m >= 2.

The programs for A383925, there is no canonical definition to state claims against.
-/

/-! ## A383925.P12341534819330788899

`A331806(A383926(n+1))`
-/

namespace A383925.P12341534819330788899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331806 (A383926 (n + 1)).toNat

end

end A383925.P12341534819330788899

/-! ## A383925.P14691757499586911695

`∩[A249410(n+1), A339955(n+1)]`
-/

namespace A383925.P14691757499586911695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249410 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339955 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383925.P14691757499586911695

/-! ## A383925.P4636939807657588647

`∩[A078324(n+1), A161682(n+1)]`
-/

namespace A383925.P4636939807657588647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078324 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161682 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383925.P4636939807657588647

/-! ## A383925.P5482449410721929969

`∩[A078325(n+1), A161682(n+1)]`
-/

namespace A383925.P5482449410721929969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078325 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161682 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383925.P5482449410721929969

/-!
# A383926: Powers m^p with prime p, producing primes (m^(p^2) - 1)/(m^p - 1) in A383925.

The programs for A383926, there is no canonical definition to state claims against.
-/

/-! ## A383926.P288651121668041149

`A059711(A383925(n+1))`
-/

namespace A383926.P288651121668041149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059711 (A383925 (n + 1)).toNat

end

end A383926.P288651121668041149

/-! ## A383926.P12172399772268204716

`filter[A086930(n+2), A075802(#)]`
-/

namespace A383926.P12172399772268204716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086930 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A075802 (f1 j).toNat = 1) n)

end

end A383926.P12172399772268204716

/-!
# A383928: Expansion of g.f. cosh(9*arctanh(4*sqrt(x))).

The programs for A383928, there is no canonical definition to state claims against.
-/

/-! ## A383928.P9817360076487234174

`4^n*A285046(n)`
-/

namespace A383928.P9817360076487234174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) * A285046 n

end

end A383928.P9817360076487234174

/-! ## A383928.P11490414644956353604

`A000079(n)*A285046(n)*A000079(n)`
-/

namespace A383928.P11490414644956353604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A285046 n * A000079 n

end

end A383928.P11490414644956353604

/-! ## A383928.P8791535936720738839

`A384417(n)/4^n`
-/

namespace A383928.P8791535936720738839
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A384417 n : ℚ) / (4 ^ n : ℚ)

end

end A383928.P8791535936720738839

/-!
# A383929: a(n) = Sum_{k=0..n} (-1)^k * binomial(2*n, k) * (n-k)^(3*n).

The programs for A383929, the canonical program `A383929.P6240632504083157579` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383929 has offset 0).

The definition of A383929 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, (-1)^#*C(2*n, #)*(n-#)^(3*n)]` (program `A383929.P6240632504083157579`, by `A383929.P6240632504083157579.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A383929.P6240632504083157579

`∑{#}[n, (-1)^#*C(2*n, #)*(n-#)^(3*n)]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383929

/-- `∑{#}[n, (-1)^#*C(2*n, #)*(n-#)^(3*n)]` -/
def P6240632504083157579.Spec : Prop :=
  ∀ n, P6240632504083157579.a n = A383929 n

theorem P6240632504083157579.correct : P6240632504083157579.Spec := by
  intro n
  simp only [A383929]

end A383929

/-!
# A383930: a(n) = Sum_{k=0..n} (-1)^k * binomial(2*n, k) * (n-k)^(5*n).

The programs for A383930, the canonical program `A383930.P4948772701851514697` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383930 has offset 0).

The definition of A383930 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, (-1)^#*C(2*n, #)*(n-#)^(5*n)]` (program `A383930.P4948772701851514697`, by `A383930.P4948772701851514697.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A383930.P4948772701851514697

`∑{#}[n, (-1)^#*C(2*n, #)*(n-#)^(5*n)]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383930

/-- `∑{#}[n, (-1)^#*C(2*n, #)*(n-#)^(5*n)]` -/
def P4948772701851514697.Spec : Prop :=
  ∀ n, P4948772701851514697.a n = A383930 n

theorem P4948772701851514697.correct : P4948772701851514697.Spec := by
  intro n
  simp only [A383930]

end A383930

/-!
# A383935: Expansion of 1 / ( (1-3*x) * (1-6*x) )^(1/3).

The programs for A383935, there is no canonical definition to state claims against.
-/

/-! ## A383935.P6672049584312612568

`∑{#}[n, (-1)^(n-#)*C(n, #)*A383627(#)]`
-/

namespace A383935.P6672049584312612568
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A383627 k : ℚ)

end

end A383935.P6672049584312612568

/-!
# A383936: Expansion of 1 / ( (1-6*x) * (1+3*x)^2 )^(1/3).

The programs for A383936, there is no canonical definition to state claims against.
-/

/-! ## A383936.P8481859064378750883

`A145366(A387215(n+3))`
-/

namespace A383936.P8481859064378750883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145366 (A387215 (n + 3)).toNat

end

end A383936.P8481859064378750883

/-!
# A383937: Expansion of 1 / ( (1-3*x) * (1-6*x) )^(2/3).

The programs for A383937, there is no canonical definition to state claims against.
-/

/-! ## A383937.P15793263020203153277

`∑{#}[n, A383935(#)*A383935(n-#)]`
-/

namespace A383937.P15793263020203153277
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A383935 k * A383935 (n - k)

end

end A383937.P15793263020203153277

/-!
# A383942: a(n) = (8*10^(2n) - 10^(n+1) + 2) / 9.

The programs for A383942, the canonical program `A383942.P9378418643718104757` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383942 has offset 1).

The definition of A383942 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A383942.anchor (n : ℕ) : (A383942 (n + 1) : ℚ) = ((8 * 10 ^ (2 * (n + 1)) : ℤ) - (10 ^ (n + 2) : ℤ) + 2 : ℚ) / 9` in `Proof.A383.A383942`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A383942.P9378418643718104757

`(8*10^(2*(n+1))-10^(n+2)+2)/9`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383942

/-- `(8*10^(2*(n+1))-10^(n+2)+2)/9` -/
def P9378418643718104757.Spec : Prop :=
  ∀ n, P9378418643718104757.a n = (A383942 (n + 1) : ℚ)

end A383942

/-! ## A383942.P14251850588528015651

`A178635(n+1)+A002280(n+1)`
-/

namespace A383942.P14251850588528015651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178635 (n + 1) + A002280 (n + 1)

end

end A383942.P14251850588528015651

namespace A383942

/-- `A178635(n+1)+A002280(n+1)` -/
def P14251850588528015651.Spec : Prop :=
  ∀ n, P14251850588528015651.a n = A383942 (n + 1)

end A383942

/-! ## A383942.P14219468627813044327

`A059482(2*(n+1))-A002275(n+2)`
-/

namespace A383942.P14219468627813044327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059482 (2 * (n + 1)) - A002275 (n + 2)

end

end A383942.P14219468627813044327

namespace A383942

/-- `A059482(2*(n+1))-A002275(n+2)` -/
def P14219468627813044327.Spec : Prop :=
  ∀ n, P14219468627813044327.a n = A383942 (n + 1)

end A383942

/-! ## A383942.P18013605189009491149

`A173812(2*(n+1))-col(A173812(2*(n+1)))`
-/

namespace A383942.P18013605189009491149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173812 (2 * (n + 1)) - (SequenceMachineLib.triCol (A173812 (2 * (n + 1))).toNat : ℤ)

end

end A383942.P18013605189009491149

namespace A383942

/-- `A173812(2*(n+1))-col(A173812(2*(n+1)))` -/
def P18013605189009491149.Spec : Prop :=
  ∀ n, P18013605189009491149.a n = A383942 (n + 1)

end A383942

/-! ## A383942.P2180114698778240739

`(A350995(n)+A097166(n))*A097166(n+1)`
-/

namespace A383942.P2180114698778240739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A350995 n + A097166 n) * A097166 (n + 1)

end

end A383942.P2180114698778240739

namespace A383942

/-- `(A350995(n)+A097166(n))*A097166(n+1)` -/
def P2180114698778240739.Spec : Prop :=
  ∀ n, P2180114698778240739.a n = A383942 (n + 1)

end A383942

/-! ## A383942.P17528485841051294541

`(A246057(n+1)-A002277(n+1))*A002280(n+1)`
-/

namespace A383942.P17528485841051294541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A246057 (n + 1) - A002277 (n + 1)) * A002280 (n + 1)

end

end A383942.P17528485841051294541

namespace A383942

/-- `(A246057(n+1)-A002277(n+1))*A002280(n+1)` -/
def P17528485841051294541.Spec : Prop :=
  ∀ n, P17528485841051294541.a n = A383942 (n + 1)

end A383942

/-!
# A383943: GCD of the psi-amicable pairs: a(n) = gcd(A323329(n), A323330(n)).

The programs for A383943, there is no canonical definition to state claims against.
-/

/-! ## A383943.P261592083245885808

`gcd(A323329(n+1), A323330(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A383943.P261592083245885808
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A323329 (n + 1)) (A323330 (n + 1))

end

end A383943.P261592083245885808

/-! ## A383943.P11386856241025214725

`A387885(n+1)/A389098(n+1)`
-/

namespace A383943.P11386856241025214725
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A387885 (n + 1) : ℚ) / (A389098 (n + 1) : ℚ)

end

end A383943.P11386856241025214725

/-! ## A383943.P4419717737965648048

`gcd(A323329(1+n), A387641(n+1))`
-/

namespace A383943.P4419717737965648048
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A323329 (1 + n)) (A387641 (n + 1))

end

end A383943.P4419717737965648048

/-! ## A383943.P15089017774160708239

`A323329(n+1)*A323330(n+1)/A389098(n+1)`
-/

namespace A383943.P15089017774160708239
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A323329 (n + 1) * A323330 (n + 1) : ℚ) / (A389098 (n + 1) : ℚ)

end

end A383943.P15089017774160708239

/-! ## A383943.P10273446185809466107

`gcd(A323330(n+1)-A387643(n+1), A387643(n+1))`
-/

namespace A383943.P10273446185809466107
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A323330 (n + 1) - A387643 (n + 1)) (A387643 (n + 1))

end

end A383943.P10273446185809466107

/-!
# A383944: Expansion of 1/sqrt((1-7*x)^3 * (1+x)).

The programs for A383944, the canonical program `A383944.P14950969984796663192` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383944 has offset 0).

The definition of A383944 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A383944.P14950969984796663192

`∑{#}[n, 2^#*(-1)^(n-#)*(2*#+1)*C(2*#, #)*C(n+1, n-#)]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383944

/-- `∑{#}[n, 2^#*(-1)^(n-#)*(2*#+1)*C(2*#, #)*C(n+1, n-#)]` -/
def P14950969984796663192.Spec : Prop :=
  ∀ n, P14950969984796663192.a n = (A383944 n : ℚ)

end A383944

/-!
# A383945: Expansion of 1/sqrt((1-7*x)^5 * (1+x)).

The programs for A383945, the canonical program `A383945.P7916415680544594934` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383945 has offset 0).

The definition of A383945 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A383945.P7916415680544594934

`∑{#}[n, (-2)^#*7^(n-#)*C(2*#, #)*C(n+2, n-#)]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383945

/-- `∑{#}[n, (-2)^#*7^(n-#)*C(2*#, #)*C(n+2, n-#)]` -/
def P7916415680544594934.Spec : Prop :=
  ∀ n, P7916415680544594934.a n = (A383945 n : ℚ)

end A383945

/-!
# A383946: Expansion of 1/sqrt((1-9*x)^3 * (1-x)).

The programs for A383946, the canonical program `A383946.P14398761455561589935` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383946 has offset 0).

The definition of A383946 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A383946.P14398761455561589935

`∑{#}[n, 2^#*(2*#+1)*C(2*#, #)*C(n+1, n-#)]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383946

/-- `∑{#}[n, 2^#*(2*#+1)*C(2*#, #)*C(n+1, n-#)]` -/
def P14398761455561589935.Spec : Prop :=
  ∀ n, (P14398761455561589935.a n : ℤ) = A383946 n

theorem P14398761455561589935.correct : P14398761455561589935.Spec := by
  intro n
  simp only [A383946]

end A383946

/-! ## A383946.P3453132740727993315

`∑[∑{#}[n, 2^#*(2*#+1)*C(2*#, #)*C(n, n-#)]]`
-/

namespace A383946.P3453132740727993315
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), 2 ^ k * (2 * k + 1) * Nat.choose (2 * k) k * Nat.choose n ((n : ℤ) - (k : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A383946.P3453132740727993315

namespace A383946

/-- `∑[∑{#}[n, 2^#*(2*#+1)*C(2*#, #)*C(n, n-#)]]` -/
def P3453132740727993315.Spec : Prop :=
  ∀ n, (P3453132740727993315.a n : ℤ) = A383946 n

end A383946

/-! ## A383946.P4506102044966084819

`∑[A387208(n)]`
-/

namespace A383946.P4506102044966084819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387208 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A383946.P4506102044966084819

namespace A383946

/-- `∑[A387208(n)]` -/
def P4506102044966084819.Spec : Prop :=
  ∀ n, P4506102044966084819.a n = A383946 n

end A383946

/-! ## A383946.P11252500391788023829

`Δ[∑[n]*A059231(n)]`
-/

namespace A383946.P11252500391788023829
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) * A059231 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A383946.P11252500391788023829

namespace A383946

/-- `Δ[∑[n]*A059231(n)]` -/
def P11252500391788023829.Spec : Prop :=
  ∀ n, P11252500391788023829.a n = A383946 n

end A383946

/-! ## A383946.P10127828396878250872

`(n+1)*Δ[A363571(n)]`
-/

namespace A383946.P10127828396878250872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363571 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (f1 (n + 1) - f1 n)

end

end A383946.P10127828396878250872

namespace A383946

/-- `(n+1)*Δ[A363571(n)]` -/
def P10127828396878250872.Spec : Prop :=
  ∀ n, P10127828396878250872.a n = A383946 n

end A383946

/-! ## A383946.P17771681620895226761

`(n+1)*Δ[A084771(n)/4]`
-/

namespace A383946.P17771681620895226761
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A084771 n : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * (f1 (n + 1) - f1 n)

end

end A383946.P17771681620895226761

namespace A383946

/-- `(n+1)*Δ[A084771(n)/4]` -/
def P17771681620895226761.Spec : Prop :=
  ∀ n, P17771681620895226761.a n = (A383946 n : ℚ)

end A383946

/-! ## A383946.P2186081393591656668

`Δ[A059231(n)*A000217(n)]`
-/

namespace A383946.P2186081393591656668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059231 n * A000217 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A383946.P2186081393591656668

namespace A383946

/-- `Δ[A059231(n)*A000217(n)]` -/
def P2186081393591656668.Spec : Prop :=
  ∀ n, P2186081393591656668.a n = A383946 n

end A383946

/-! ## A383946.P10451962249003919940

`Δ[A000217(n)*A127846(n)]`
-/

namespace A383946.P10451962249003919940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n * A127846 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A383946.P10451962249003919940

namespace A383946

/-- `Δ[A000217(n)*A127846(n)]` -/
def P10451962249003919940.Spec : Prop :=
  ∀ n, P10451962249003919940.a n = A383946 n

end A383946

/-!
# A383947: Expansion of 1/sqrt((1+x)^3 * (1-7*x)).

The programs for A383947, the canonical program `A383947.P14938347269258108609` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383947 has offset 0).

The definition of A383947 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A383947.P14938347269258108609

`∑{#}[n, 2^#*(-1)^(n-#)*C(2*#, #)*C(n+1, n-#)]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383947

/-- `∑{#}[n, 2^#*(-1)^(n-#)*C(2*#, #)*C(n+1, n-#)]` -/
def P14938347269258108609.Spec : Prop :=
  ∀ n, P14938347269258108609.a n = (A383947 n : ℚ)

end A383947

/-! ## A383947.P13128102155206720107

`abs(∑[∑[A085456(n)]])`
-/

namespace A383947.P13128102155206720107
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085456 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A383947.P13128102155206720107

namespace A383947

/-- `abs(∑[∑[A085456(n)]])` -/
def P13128102155206720107.Spec : Prop :=
  ∀ n, P13128102155206720107.a n = A383947 n

end A383947

/-! ## A383947.P15413889599322627421

`(1+n)*A337168(n)`
-/

namespace A383947.P15413889599322627421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A337168 n

end

end A383947.P15413889599322627421

namespace A383947

/-- `(1+n)*A337168(n)` -/
def P15413889599322627421.Spec : Prop :=
  ∀ n, P15413889599322627421.a n = A383947 n

end A383947

/-! ## A383947.P10287532368323470964

`A322242(n)-a(n-1)` with `a(0)=1`
-/

namespace A383947.P10287532368323470964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A322242 n - a (n - 1)

end

end A383947.P10287532368323470964

namespace A383947

/-- `A322242(n)-a(n-1)` -/
def P10287532368323470964.Spec : Prop :=
  ∀ n, P10287532368323470964.a n = A383947 n

end A383947

/-! ## A383947.P14361355146896828025

`A000984(n)*A337168(n)/A000108(n)`
-/

namespace A383947.P14361355146896828025
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000984 n * A337168 n : ℚ) / (A000108 n : ℚ)

end

end A383947.P14361355146896828025

namespace A383947

/-- `A000984(n)*A337168(n)/A000108(n)` -/
def P14361355146896828025.Spec : Prop :=
  ∀ n, P14361355146896828025.a n = (A383947 n : ℚ)

end A383947

/-!
# A383948: Expansion of 1/sqrt((1-3*x)^3 * (1-7*x)).

The programs for A383948, the canonical program `A383948.P6400011294250866084` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383948 has offset 0).

The definition of A383948 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A383948.P6400011294250866084

`∑{#}[n, 3^(n-#)*C(2*#, #)*C(n+1, n-#)]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383948

/-- `∑{#}[n, 3^(n-#)*C(2*#, #)*C(n+1, n-#)]` -/
def P6400011294250866084.Spec : Prop :=
  ∀ n, P6400011294250866084.a n = (A383948 n : ℚ)

end A383948

/-! ## A383948.P2038907617471312043

`(1+n)*A104455(n)`
-/

namespace A383948.P2038907617471312043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A104455 n

end

end A383948.P2038907617471312043

namespace A383948

/-- `(1+n)*A104455(n)` -/
def P2038907617471312043.Spec : Prop :=
  ∀ n, P2038907617471312043.a n = A383948 n

end A383948

/-! ## A383948.P6340692993008395880

`(1+n)*A126331(∑[n])`
-/

namespace A383948.P6340692993008395880
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A126331 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A383948.P6340692993008395880

namespace A383948

/-- `(1+n)*A126331(∑[n])` -/
def P6340692993008395880.Spec : Prop :=
  ∀ n, P6340692993008395880.a n = A383948 n

end A383948

/-! ## A383948.P13286612369128867548

`(n+1)*A171589(∑[n])`
-/

namespace A383948.P13286612369128867548
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A171589 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A383948.P13286612369128867548

namespace A383948

/-- `(n+1)*A171589(∑[n])` -/
def P13286612369128867548.Spec : Prop :=
  ∀ n, P13286612369128867548.a n = A383948 n

end A383948

/-! ## A383948.P6963448114360117974

`(n+1)*record[A171589(n)]`
-/

namespace A383948.P6963448114360117974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171589 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A383948.P6963448114360117974

namespace A383948

/-- `(n+1)*record[A171589(n)]` -/
def P6963448114360117974.Spec : Prop :=
  ∀ n, P6963448114360117974.a n = A383948 n

end A383948

/-! ## A383948.P3639708612984066594

`A126331(A000217(n))*(n+1)`
-/

namespace A383948.P3639708612984066594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126331 (A000217 n).toNat * (n + 1 : ℤ)

end

end A383948.P3639708612984066594

namespace A383948

/-- `A126331(A000217(n))*(n+1)` -/
def P3639708612984066594.Spec : Prop :=
  ∀ n, P3639708612984066594.a n = A383948 n

end A383948

/-! ## A383948.P15578150405597352812

`record[A126331(n)*A131818(n+1)]`
-/

namespace A383948.P15578150405597352812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126331 n * A131818 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A383948.P15578150405597352812

namespace A383948

/-- `record[A126331(n)*A131818(n+1)]` -/
def P15578150405597352812.Spec : Prop :=
  ∀ n, P15578150405597352812.a n = A383948 n

end A383948

/-! ## A383948.P14264716923484762396

`record[A126331(n)/A323718(n)]*(n+1)`
-/

namespace A383948.P14264716923484762396
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126331 n : ℚ) / (A323718 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * (n + 1 : ℚ)

end

end A383948.P14264716923484762396

namespace A383948

/-- `record[A126331(n)/A323718(n)]*(n+1)` -/
def P14264716923484762396.Spec : Prop :=
  ∀ n, P14264716923484762396.a n = (A383948 n : ℚ)

end A383948

/-!
# A383949: Expansion of 1/sqrt((1-x)^3 * (1-5*x)).

The programs for A383949, the canonical program `A383949.P10120857065287298672` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383949 has offset 0).

The definition of A383949 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A383949.P10120857065287298672

`∑{#}[n, C(2*#, #)*C(n+1, n-#)]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383949

/-- `∑{#}[n, C(2*#, #)*C(n+1, n-#)]` -/
def P10120857065287298672.Spec : Prop :=
  ∀ n, (P10120857065287298672.a n : ℤ) = A383949 n

theorem P10120857065287298672.correct : P10120857065287298672.Spec := by
  intro n
  simp only [A383949]

end A383949

/-! ## A383949.P7939067795881425462

`∑[A026375(n)]`
-/

namespace A383949.P7939067795881425462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026375 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A383949.P7939067795881425462

namespace A383949

/-- `∑[A026375(n)]` -/
def P7939067795881425462.Spec : Prop :=
  ∀ n, P7939067795881425462.a n = A383949 n

end A383949

/-! ## A383949.P15565543764344279661

`∑[∑[A085362(n)]]`
-/

namespace A383949.P15565543764344279661
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085362 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A383949.P15565543764344279661

namespace A383949

/-- `∑[∑[A085362(n)]]` -/
def P15565543764344279661.Spec : Prop :=
  ∀ n, P15565543764344279661.a n = A383949 n

end A383949

/-! ## A383949.P9141857697430016083

`(n+1)*∑[A002212(n)]`
-/

namespace A383949.P9141857697430016083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002212 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A383949.P9141857697430016083

namespace A383949

/-- `(n+1)*∑[A002212(n)]` -/
def P9141857697430016083.Spec : Prop :=
  ∀ n, P9141857697430016083.a n = A383949 n

end A383949

/-! ## A383949.P13609907101212320862

`(1+n)*A007317(n+1)`
-/

namespace A383949.P13609907101212320862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A007317 (n + 1)

end

end A383949.P13609907101212320862

namespace A383949

/-- `(1+n)*A007317(n+1)` -/
def P13609907101212320862.Spec : Prop :=
  ∀ n, P13609907101212320862.a n = A383949 n

end A383949

/-! ## A383949.P3720907204252035378

`(n+1)*A181768(n+1)`
-/

namespace A383949.P3720907204252035378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A181768 (n + 1)

end

end A383949.P3720907204252035378

namespace A383949

/-- `(n+1)*A181768(n+1)` -/
def P3720907204252035378.Spec : Prop :=
  ∀ n, P3720907204252035378.a n = A383949 n

end A383949

/-! ## A383949.P15709896809917810747

`(n+1)*A055879(Δ[n²])`
-/

namespace A383949.P15709896809917810747
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A055879 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A383949.P15709896809917810747

namespace A383949

/-- `(n+1)*A055879(Δ[n²])` -/
def P15709896809917810747.Spec : Prop :=
  ∀ n, P15709896809917810747.a n = A383949 n

end A383949

/-! ## A383949.P18206658084624364058

`∑{#}[n, C(n, #)*A028270(#)]`
-/

namespace A383949.P18206658084624364058
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A028270 k

end

end A383949.P18206658084624364058

namespace A383949

/-- `∑{#}[n, C(n, #)*A028270(#)]` -/
def P18206658084624364058.Spec : Prop :=
  ∀ n, P18206658084624364058.a n = A383949 n

end A383949

/-! ## A383949.P11831346376503481234

`∑[A110165(∑[n])]`
-/

namespace A383949.P11831346376503481234
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110165 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A383949.P11831346376503481234

namespace A383949

/-- `∑[A110165(∑[n])]` -/
def P11831346376503481234.Spec : Prop :=
  ∀ n, P11831346376503481234.a n = A383949 n

end A383949

/-! ## A383949.P10432934903816546669

`∑[A111965(∑[n])]`
-/

namespace A383949.P10432934903816546669
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111965 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A383949.P10432934903816546669

namespace A383949

/-- `∑[A111965(∑[n])]` -/
def P10432934903816546669.Spec : Prop :=
  ∀ n, P10432934903816546669.a n = A383949 n

end A383949

/-! ## A383949.P16623040091777925104

`∑[A398992(∑[n])]`
-/

namespace A383949.P16623040091777925104
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398992 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A383949.P16623040091777925104

namespace A383949

/-- `∑[A398992(∑[n])]` -/
def P16623040091777925104.Spec : Prop :=
  ∀ n, P16623040091777925104.a n = A383949 n

end A383949

/-! ## A383949.P11282489393554420645

`(n+1)*A104259(∑[n])`
-/

namespace A383949.P11282489393554420645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A104259 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A383949.P11282489393554420645

namespace A383949

/-- `(n+1)*A104259(∑[n])` -/
def P11282489393554420645.Spec : Prop :=
  ∀ n, P11282489393554420645.a n = A383949 n

end A383949

/-! ## A383949.P2576612462780572874

`(n+1)*A106534(∑[n])`
-/

namespace A383949.P2576612462780572874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A106534 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A383949.P2576612462780572874

namespace A383949

/-- `(n+1)*A106534(∑[n])` -/
def P2576612462780572874.Spec : Prop :=
  ∀ n, P2576612462780572874.a n = A383949 n

end A383949

/-! ## A383949.P16806533591959291574

`(n+1)*A399000(∑[n])`
-/

namespace A383949.P16806533591959291574
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A399000 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A383949.P16806533591959291574

namespace A383949

/-- `(n+1)*A399000(∑[n])` -/
def P16806533591959291574.Spec : Prop :=
  ∀ n, P16806533591959291574.a n = A383949 n

end A383949

/-! ## A383949.P13198763376471470700

`∑[A272866(∑[2*n])]`
-/

namespace A383949.P13198763376471470700
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272866 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A383949.P13198763376471470700

namespace A383949

/-- `∑[A272866(∑[2*n])]` -/
def P13198763376471470700.Spec : Prop :=
  ∀ n, P13198763376471470700.a n = A383949 n

end A383949

/-!
# A383950: Expansion of 1/sqrt((1-2*x)^3 * (1-6*x)).

The programs for A383950, the canonical program `A383950.P4974125468808035100` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383950 has offset 0).

The definition of A383950 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A383950.P4974125468808035100

`∑{#}[n, 2^(n-#)*C(2*#, #)*C(n+1, n-#)]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383950

/-- `∑{#}[n, 2^(n-#)*C(2*#, #)*C(n+1, n-#)]` -/
def P4974125468808035100.Spec : Prop :=
  ∀ n, P4974125468808035100.a n = (A383950 n : ℚ)

end A383950

/-! ## A383950.P7603109754550184429

`(n+1)*4^n*∑{#}[n, (-4)^-#*C(n, #)*C(#, floor(#/2))]`
-/

namespace A383950.P7603109754550184429
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * ((4 ^ n : ℚ) * (∑ k ∈ Finset.range (f1 n + 1), (-4 : ℚ) ^ (-(k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (Nat.choose k ⌊(k : ℚ) / 2⌋.toNat : ℚ)))

end

end A383950.P7603109754550184429

namespace A383950

/-- `(n+1)*4^n*∑{#}[n, (-4)^-#*C(n, #)*C(#, floor(#/2))]` -/
def P7603109754550184429.Spec : Prop :=
  ∀ n, P7603109754550184429.a n = (A383950 n : ℚ)

end A383950

/-! ## A383950.P7552993457790464758

`(1+n)*A064613(n)`
-/

namespace A383950.P7552993457790464758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A064613 n

end

end A383950.P7552993457790464758

namespace A383950

/-- `(1+n)*A064613(n)` -/
def P7552993457790464758.Spec : Prop :=
  ∀ n, P7552993457790464758.a n = A383950 n

end A383950

/-! ## A383950.P15946229254455492680

`(1+n)*A171568(∑[n])`
-/

namespace A383950.P15946229254455492680
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A171568 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A383950.P15946229254455492680

namespace A383950

/-- `(1+n)*A171568(∑[n])` -/
def P15946229254455492680.Spec : Prop :=
  ∀ n, P15946229254455492680.a n = A383950 n

end A383950

/-! ## A383950.P10152852517629142324

`(n+1)*record[A171568(n)]`
-/

namespace A383950.P10152852517629142324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171568 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A383950.P10152852517629142324

namespace A383950

/-- `(n+1)*record[A171568(n)]` -/
def P10152852517629142324.Spec : Prop :=
  ∀ n, P10152852517629142324.a n = A383950 n

end A383950

/-! ## A383950.P16026248516333791668

`A081671(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A383950.P16026248516333791668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A081671 n + 2 * a (n - 1)

end

end A383950.P16026248516333791668

namespace A383950

/-- `A081671(n)+2*a(n-1)` -/
def P16026248516333791668.Spec : Prop :=
  ∀ n, P16026248516333791668.a n = A383950 n

end A383950

/-! ## A383950.P1207254580103703643

`A064613(n)*A078812(∑[n])`
-/

namespace A383950.P1207254580103703643
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064613 n * A078812 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A383950.P1207254580103703643

namespace A383950

/-- `A064613(n)*A078812(∑[n])` -/
def P1207254580103703643.Spec : Prop :=
  ∀ n, P1207254580103703643.a n = A383950 n

end A383950

/-! ## A383950.P15844454573302039637

`(n+1)*A124574(A000124(n))`
-/

namespace A383950.P15844454573302039637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A124574 (A000124 n).toNat

end

end A383950.P15844454573302039637

namespace A383950

/-- `(n+1)*A124574(A000124(n))` -/
def P15844454573302039637.Spec : Prop :=
  ∀ n, P15844454573302039637.a n = A383950 n

end A383950

/-!
# A383951: Expansion of 1/sqrt((1-x)^3 * (1-13*x)).

The programs for A383951, the canonical program `A383951.P5701502965930255819` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383951 has offset 0).

The definition of A383951 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A383951.P5701502965930255819

`∑{#}[n, 3^#*C(2*#, #)*C(n+1, n-#)]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383951

/-- `∑{#}[n, 3^#*C(2*#, #)*C(n+1, n-#)]` -/
def P5701502965930255819.Spec : Prop :=
  ∀ n, (P5701502965930255819.a n : ℤ) = A383951 n

theorem P5701502965930255819.correct : P5701502965930255819.Spec := by
  intro n
  simp only [A383951]

end A383951

/-! ## A383951.P13445595806651217675

`∑[A340973(n)]`
-/

namespace A383951.P13445595806651217675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340973 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A383951.P13445595806651217675

namespace A383951

/-- `∑[A340973(n)]` -/
def P13445595806651217675.Spec : Prop :=
  ∀ n, P13445595806651217675.a n = A383951 n

end A383951

/-! ## A383951.P8835978113523391575

`∑[∑[A085364(n)]]`
-/

namespace A383951.P8835978113523391575
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085364 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A383951.P8835978113523391575

namespace A383951

/-- `∑[∑[A085364(n)]]` -/
def P8835978113523391575.Spec : Prop :=
  ∀ n, P8835978113523391575.a n = A383951 n

end A383951

/-! ## A383951.P4524196374577111184

`(1+n)*A337167(n)`
-/

namespace A383951.P4524196374577111184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A337167 n

end

end A383951.P4524196374577111184

namespace A383951

/-- `(1+n)*A337167(n)` -/
def P4524196374577111184.Spec : Prop :=
  ∀ n, P4524196374577111184.a n = A383951 n

end A383951

/-! ## A383951.P1490745932460468231

`(n+1)*A340968(∑[n+3]+n+3)`
-/

namespace A383951.P1490745932460468231
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A340968 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A383951.P1490745932460468231

namespace A383951

/-- `(n+1)*A340968(∑[n+3]+n+3)` -/
def P1490745932460468231.Spec : Prop :=
  ∀ n, P1490745932460468231.a n = A383951 n

end A383951

/-!
# A383952: Number of ways to tile a 1 X n strip using squares, red dominos, and blue dominos, where the number of red dominos must be twice the number of blues.

The programs for A383952, the canonical program `A383952.P3582389833496214204` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383952 has offset 0).

The definition of A383952 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A383952.P3582389833496214204

`∑{#}[floor(n/6), C(n-3*#, 3*#)*C(3*#, #)]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383952

/-- `∑{#}[floor(n/6), C(n-3*#, 3*#)*C(3*#, #)]` -/
def P3582389833496214204.Spec : Prop :=
  ∀ n, (P3582389833496214204.a n : ℤ) = A383952 n

theorem P3582389833496214204.correct : P3582389833496214204.Spec := by
  intro n
  simp only [A383952]

end A383952

/-!
# A383953: a(0) = 4, a(n) = 2*a(n-1) + (-1)^n.

The programs for A383953, the canonical program `A383953.P14880962730702107597` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383953 has offset 0).

The definition of A383953 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)+(-1)^n` (program `A383953.P14880962730702107597`, by `A383953.P14880962730702107597.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A383953.P1435847757475778235

`ogf((4+3x)/(1-x-2x^2))`
-/

namespace A383953.P1435847757475778235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 3] [1, -1, -2] n

end

end A383953.P1435847757475778235

namespace A383953

/-- `ogf((4+3x)/(1-x-2x^2))` -/
def P1435847757475778235.Spec : Prop :=
  ∀ n, P1435847757475778235.a n = A383953 n

/-- Found by the tactic `generating_function`. -/
theorem P1435847757475778235.correct : P1435847757475778235.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A383953, Nat.add_sub_cancel, A383953.P1435847757475778235.a, A383953.P14880962730702107597.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A383953

/-! ## A383953.P14880962730702107597

`2*a(n-1)+(-1)^n` with `a(0)=4`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383953

/-- `2*a(n-1)+(-1)^n` -/
def P14880962730702107597.Spec : Prop :=
  ∀ n, P14880962730702107597.a n = A383953 n

theorem P14880962730702107597.correct : P14880962730702107597.Spec := by
  intro n
  simp only [A383953]

end A383953

/-! ## A383953.P17843804863871591433

`a(n-4)+55*2^(n-4)` with `a(0)=4, a(1)=7, a(2)=15, a(3)=29`
-/

namespace A383953.P17843804863871591433
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [4, 7, 15, 29] fun n a =>
  a (n - 4) + 55 * (2 : ℚ) ^ ((n : ℤ) - 4 : ℤ)

end

end A383953.P17843804863871591433

namespace A383953

/-- `a(n-4)+55*2^(n-4)` -/
def P17843804863871591433.Spec : Prop :=
  ∀ n, P17843804863871591433.a n = (A383953 n : ℚ)

end A383953

/-! ## A383953.P2359502018506765511

`11*A001045(n)+(-1)^n*4`
-/

namespace A383953.P2359502018506765511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * A001045 n + (-1) ^ n * 4

end

end A383953.P2359502018506765511

namespace A383953

/-- `11*A001045(n)+(-1)^n*4` -/
def P2359502018506765511.Spec : Prop :=
  ∀ n, P2359502018506765511.a n = A383953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2359502018506765511.correct : P2359502018506765511.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383953] [A383953.P2359502018506765511.a, A383953.P14880962730702107597.a] [A001045, A001045.P7867134490160464591.a]

end A383953

/-! ## A383953.P17032738694696576253

`A340627(n+1)/2`
-/

namespace A383953.P17032738694696576253
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A340627 (n + 1) : ℚ) / 2

end

end A383953.P17032738694696576253

namespace A383953

/-- `A340627(n+1)/2` -/
def P17032738694696576253.Spec : Prop :=
  ∀ n, P17032738694696576253.a n = (A383953 n : ℚ)

end A383953

/-! ## A383953.P5179300806136956205

`(11*2^n+(-1)^n)/3`
-/

namespace A383953.P5179300806136956205
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((11 * 2 ^ n : ℤ) + (-1) ^ n : ℚ) / 3

end

end A383953.P5179300806136956205

namespace A383953

/-- `(11*2^n+(-1)^n)/3` -/
def P5179300806136956205.Spec : Prop :=
  ∀ n, P5179300806136956205.a n = (A383953 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P5179300806136956205.correct : P5179300806136956205.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A383953, Nat.add_sub_cancel, A383953.P5179300806136956205.a, A383953.P14880962730702107597.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A383953, Nat.add_sub_cancel, A383953.P5179300806136956205.a, A383953.P14880962730702107597.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A383953

/-! ## A383953.P4194308521876553000

`(-1)^n+2*a(n-1)` with `a(0)=4`
-/

namespace A383953.P4194308521876553000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  (-1) ^ n + 2 * a (n - 1)

end

end A383953.P4194308521876553000

namespace A383953

/-- `(-1)^n+2*a(n-1)` -/
def P4194308521876553000.Spec : Prop :=
  ∀ n, P4194308521876553000.a n = A383953 n

/-- Found by the tactic `unfold_ring`. -/
theorem P4194308521876553000.correct : P4194308521876553000.Spec := by
  intro n
  simp only [A383953, Nat.add_sub_cancel, A383953.P4194308521876553000.a, A383953.P14880962730702107597.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A383953

/-! ## A383953.P5544716773832602190

`2*(a(n-1)-n%2)+1` with `a(0)=4`
-/

namespace A383953.P5544716773832602190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  2 * (a (n - 1) - ((n % 2 : ℕ) : ℤ)) + 1

end

end A383953.P5544716773832602190

namespace A383953

/-- `2*(a(n-1)-n%2)+1` -/
def P5544716773832602190.Spec : Prop :=
  ∀ n, P5544716773832602190.a n = A383953 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5544716773832602190.correct : P5544716773832602190.Spec := by
  sequence_tactic Tactics.keepers_merged [A383953] [A383953.P5544716773832602190.a, A383953.P14880962730702107597.a] []

end A383953

/-! ## A383953.P17389682972313205374

`2*(a(n-1)+gcd(2, n))-3` with `a(0)=4`
-/

namespace A383953.P17389682972313205374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  2 * (a (n - 1) + (Nat.gcd 2 n : ℤ)) - 3

end

end A383953.P17389682972313205374

namespace A383953

/-- `2*(a(n-1)+gcd(2, n))-3` -/
def P17389682972313205374.Spec : Prop :=
  ∀ n, P17389682972313205374.a n = A383953 n

end A383953

/-! ## A383953.P11163857875621150546

`floor(a(n-1)+2*a(n-2))` with `a(0)=4, a(1)=7`

`floor` is left out, it is the identity on integers.
-/

namespace A383953.P11163857875621150546
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4, 7] fun n a =>
  a (n - 1) + 2 * a (n - 2)

end

end A383953.P11163857875621150546

namespace A383953

/-- `floor(a(n-1)+2*a(n-2))` -/
def P11163857875621150546.Spec : Prop :=
  ∀ n, (P11163857875621150546.a n : ℤ) = A383953 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11163857875621150546.correct : P11163857875621150546.Spec := by
  sequence_tactic Tactics.keepers_merged [A383953] [A383953.P11163857875621150546.a, A383953.P14880962730702107597.a] []

end A383953

/-! ## A383953.P15893220938512992137

`2*(a(n-2)+a(n-1)/2)` with `a(0)=4, a(1)=7`
-/

namespace A383953.P15893220938512992137
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [4, 7] fun n a =>
  2 * (a (n - 2) + a (n - 1) / 2)

end

end A383953.P15893220938512992137

namespace A383953

/-- `2*(a(n-2)+a(n-1)/2)` -/
def P15893220938512992137.Spec : Prop :=
  ∀ n, P15893220938512992137.a n = (A383953 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P15893220938512992137.correct : P15893220938512992137.Spec := by
  sequence_tactic Tactics.keepers_merged [A383953] [A383953.P15893220938512992137.a, A383953.P14880962730702107597.a] []

end A383953

/-! ## A383953.P668137649821488828

`∑[a(n-1)+2*a(n-2)]` with `a(0)=4, a(1)=3, a(2)=8`
-/

namespace A383953.P668137649821488828
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 3, 8] fun n f1 =>
  f1 (n - 1) + 2 * f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A383953.P668137649821488828

namespace A383953

/-- `∑[a(n-1)+2*a(n-2)]` -/
def P668137649821488828.Spec : Prop :=
  ∀ n, (P668137649821488828.a n : ℤ) = A383953 n

/-- Found by the tactic `keepers_merged`. -/
theorem P668137649821488828.correct : P668137649821488828.Spec := by
  sequence_tactic Tactics.keepers_merged [A383953] [A383953.P668137649821488828.f1, A383953.P668137649821488828.a, A383953.P14880962730702107597.a] []

end A383953

/-! ## A383953.P11037476070646128509

`floor(a(n-2)+a(n-1)+a(n-2))` with `a(0)=4, a(1)=7`

`floor` is left out, it is the identity on integers.
-/

namespace A383953.P11037476070646128509
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4, 7] fun n a =>
  a (n - 2) + (a (n - 1) + a (n - 2))

end

end A383953.P11037476070646128509

namespace A383953

/-- `floor(a(n-2)+a(n-1)+a(n-2))` -/
def P11037476070646128509.Spec : Prop :=
  ∀ n, (P11037476070646128509.a n : ℤ) = A383953 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11037476070646128509.correct : P11037476070646128509.Spec := by
  sequence_tactic Tactics.keepers_merged [A383953] [A383953.P11037476070646128509.a, A383953.P14880962730702107597.a] []

end A383953

/-! ## A383953.P15501214696561031550

`∑[a(n-2)+a(n-1)+a(n-2)]` with `a(0)=4, a(1)=3, a(2)=8`
-/

namespace A383953.P15501214696561031550
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 3, 8] fun n f1 =>
  f1 (n - 2) + (f1 (n - 1) + f1 (n - 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A383953.P15501214696561031550

namespace A383953

/-- `∑[a(n-2)+a(n-1)+a(n-2)]` -/
def P15501214696561031550.Spec : Prop :=
  ∀ n, (P15501214696561031550.a n : ℤ) = A383953 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15501214696561031550.correct : P15501214696561031550.Spec := by
  sequence_tactic Tactics.keepers_merged [A383953] [A383953.P15501214696561031550.f1, A383953.P15501214696561031550.a, A383953.P14880962730702107597.a] []

end A383953

/-! ## A383953.P16795009153805487763

`A048573(n)+2^(n+1)`
-/

namespace A383953.P16795009153805487763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048573 n + (2 ^ (n + 1) : ℤ)

end

end A383953.P16795009153805487763

namespace A383953

/-- `A048573(n)+2^(n+1)` -/
def P16795009153805487763.Spec : Prop :=
  ∀ n, P16795009153805487763.a n = A383953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16795009153805487763.correct : P16795009153805487763.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383953] [A383953.P16795009153805487763.a, A383953.P14880962730702107597.a] [A048573, A048573.P2715505086605759479.a]

end A383953

/-! ## A383953.P16915690866705932056

`A283642(n+1)+2^n`
-/

namespace A383953.P16915690866705932056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283642 (n + 1) + (2 ^ n : ℤ)

end

end A383953.P16915690866705932056

namespace A383953

/-- `A283642(n+1)+2^n` -/
def P16915690866705932056.Spec : Prop :=
  ∀ n, P16915690866705932056.a n = A383953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16915690866705932056.correct : P16915690866705932056.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383953] [A383953.P16915690866705932056.a, A383953.P14880962730702107597.a] [A283642, A283642.P8321737156268357527.a]

end A383953

/-! ## A383953.P8867387015645229975

`A084170(n)+A048578(n)`
-/

namespace A383953.P8867387015645229975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084170 n + A048578 n

end

end A383953.P8867387015645229975

namespace A383953

/-- `A084170(n)+A048578(n)` -/
def P8867387015645229975.Spec : Prop :=
  ∀ n, P8867387015645229975.a n = A383953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8867387015645229975.correct : P8867387015645229975.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383953] [A383953.P8867387015645229975.a, A383953.P14880962730702107597.a] [A048578, A048578.P13686089786535013419.a, A084170, A084170.P3384186663672245564.a]

end A383953

/-! ## A383953.P11102526316853823564

`A153893(n)+A052953(n)`
-/

namespace A383953.P11102526316853823564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153893 n + A052953 n

end

end A383953.P11102526316853823564

namespace A383953

/-- `A153893(n)+A052953(n)` -/
def P11102526316853823564.Spec : Prop :=
  ∀ n, P11102526316853823564.a n = A383953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11102526316853823564.correct : P11102526316853823564.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383953] [A383953.P11102526316853823564.a, A383953.P14880962730702107597.a] [A052953, A052953.P2091872417134132649.a, A153893, A153893.P14487975062432883580.a]

end A383953

/-! ## A383953.P1406649847094402761

`A159290(n)+A128209(n)`
-/

namespace A383953.P1406649847094402761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159290 n + A128209 n

end

end A383953.P1406649847094402761

namespace A383953

/-- `A159290(n)+A128209(n)` -/
def P1406649847094402761.Spec : Prop :=
  ∀ n, P1406649847094402761.a n = A383953 n

end A383953

/-! ## A383953.P2884861846093506388

`A171559(n)+A168642(n)`
-/

namespace A383953.P2884861846093506388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171559 n + A168642 n

end

end A383953.P2884861846093506388

namespace A383953

/-- `A171559(n)+A168642(n)` -/
def P2884861846093506388.Spec : Prop :=
  ∀ n, P2884861846093506388.a n = A383953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2884861846093506388.correct : P2884861846093506388.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383953] [A383953.P2884861846093506388.a, A383953.P14880962730702107597.a] [A168642, A168642.P5693389622201138132.a, A171559, A171559.P874109426277526269.a]

end A383953

/-!
# A383954: a(n) = Product_{i} (phi(p_i^e_i)-1) where n = Product_{i} p_i^e_i and phi is the Euler phi function.

The programs for A383954, there is no canonical definition to state claims against.
-/

/-! ## A383954.P8813670860861851459

`∑{d}[n+1, A008683(#)*A360523((n+1)/#)]`
-/

namespace A383954.P8813670860861851459
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A360523 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A383954.P8813670860861851459

/-! ## A383954.P9147547106874996747

`A058026(n+1)+A007814(A000740(n+1))`
-/

namespace A383954.P9147547106874996747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058026 (n + 1) + A007814 (A000740 (n + 1)).toNat

end

end A383954.P9147547106874996747

/-! ## A383954.P1993171918790749433

`or(A003849(A197365(n+4)), A007431(n+1))`
-/

namespace A383954.P1993171918790749433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A003849 (A197365 (n + 4)).toNat) (A007431 (n + 1))

end

end A383954.P1993171918790749433

/-! ## A383954.P16930418313065143980

`or(A007431(n+1), A079559(A000292(3*n+4)))`
-/

namespace A383954.P16930418313065143980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A007431 (n + 1)) (A079559 (A000292 (3 * n + 4)).toNat)

end

end A383954.P16930418313065143980

/-!
# A383957: Sum of the legs of the unique primitive Pythagorean triple whose inradius is A000108(n) and such that its long leg and its hypotenuse are consecutive natural numbers.

The programs for A383957, the canonical program `A383957.P8900195989436403223` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383957 has offset 0).

The definition of A383957 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A383957.P8900195989436403223

`2*A000108(n)²+4*A000108(n)+1`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A383957

/-- `2*A000108(n)²+4*A000108(n)+1` -/
def P8900195989436403223.Spec : Prop :=
  ∀ n, P8900195989436403223.a n = A383957 n

theorem P8900195989436403223.correct : P8900195989436403223.Spec := by
  intro n
  simp only [A383957]

end A383957

/-! ## A383957.P16764030598936042877

`2*(1+A000108(n))²-1`
-/

namespace A383957.P16764030598936042877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (1 + A000108 n) ^ 2 - 1

end

end A383957.P16764030598936042877

namespace A383957

/-- `2*(1+A000108(n))²-1` -/
def P16764030598936042877.Spec : Prop :=
  ∀ n, P16764030598936042877.a n = A383957 n

/-- Found by the tactic `unfold_ring`. -/
theorem P16764030598936042877.correct : P16764030598936042877.Spec := by
  intro n
  simp only [A383957, Nat.add_sub_cancel, A383957.P16764030598936042877.a, A383957.P8900195989436403223.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A383957

/-! ## A383957.P9840369458015664221

`A382114(n)+C(2*n, n)/(n+1)`
-/

namespace A383957.P9840369458015664221
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A382114 n : ℚ) + (Nat.choose (2 * n) n : ℚ) / (n + 1 : ℚ)

end

end A383957.P9840369458015664221

namespace A383957

/-- `A382114(n)+C(2*n, n)/(n+1)` -/
def P9840369458015664221.Spec : Prop :=
  ∀ n, P9840369458015664221.a n = (A383957 n : ℚ)

end A383957

/-! ## A383957.P133143510644284292

`2*(1+A000984(n)/(n+1))²-1`
-/

namespace A383957.P133143510644284292
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (1 + (A000984 n : ℚ) / (n + 1 : ℚ)) ^ 2 - 1

end

end A383957.P133143510644284292

namespace A383957

/-- `2*(1+A000984(n)/(n+1))²-1` -/
def P133143510644284292.Spec : Prop :=
  ∀ n, P133143510644284292.a n = (A383957 n : ℚ)

end A383957

/-! ## A383957.P10884330076381224194

`A382114(n)+A000108(n)`
-/

namespace A383957.P10884330076381224194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382114 n + A000108 n

end

end A383957.P10884330076381224194

namespace A383957

/-- `A382114(n)+A000108(n)` -/
def P10884330076381224194.Spec : Prop :=
  ∀ n, P10884330076381224194.a n = A383957 n

/-- Found by the tactic `unfold_references`. -/
theorem P10884330076381224194.correct : P10884330076381224194.Spec := by
  intro n
  simp only [A383957, Nat.add_sub_cancel, A383957.P10884330076381224194.a, A383957.P8900195989436403223.a, A000108, A000108.P17551949696095299361.a, A382114, A382114.P18285456847627497086.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A383957

/-! ## A383957.P8401352517209305553

`A386291(n)+A383251(n)`
-/

namespace A383957.P8401352517209305553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386291 n + A383251 n

end

end A383957.P8401352517209305553

namespace A383957

/-- `A386291(n)+A383251(n)` -/
def P8401352517209305553.Spec : Prop :=
  ∀ n, P8401352517209305553.a n = A383957 n

/-- Found by the tactic `unfold_references`. -/
theorem P8401352517209305553.correct : P8401352517209305553.Spec := by
  intro n
  simp only [A383957, Nat.add_sub_cancel, A383957.P8401352517209305553.a, A383957.P8900195989436403223.a, A000108, A000108.P17551949696095299361.a, A383251, A383251.P10776672623636940607.a, A386291, A386291.P6378607592052834356.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A383957

/-! ## A383957.P4941433263186687241

`A386291(n)+A068875(n)+A054977(n)`
-/

namespace A383957.P4941433263186687241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386291 n + (A068875 n + A054977 n)

end

end A383957.P4941433263186687241

namespace A383957

/-- `A386291(n)+A068875(n)+A054977(n)` -/
def P4941433263186687241.Spec : Prop :=
  ∀ n, P4941433263186687241.a n = A383957 n

end A383957

/-! ## A383957.P1292093595439195697

`A000108(n)+A381483(n)/A000108(n)`
-/

namespace A383957.P1292093595439195697
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000108 n : ℚ) + (A381483 n : ℚ) / (A000108 n : ℚ)

end

end A383957.P1292093595439195697

namespace A383957

/-- `A000108(n)+A381483(n)/A000108(n)` -/
def P1292093595439195697.Spec : Prop :=
  ∀ n, P1292093595439195697.a n = (A383957 n : ℚ)

end A383957

/-! ## A383957.P114333111243072512

`A382114(n)+A381483(n)/A382114(n)`
-/

namespace A383957.P114333111243072512
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A382114 n : ℚ) + (A381483 n : ℚ) / (A382114 n : ℚ)

end

end A383957.P114333111243072512

namespace A383957

/-- `A382114(n)+A381483(n)/A382114(n)` -/
def P114333111243072512.Spec : Prop :=
  ∀ n, P114333111243072512.a n = (A383957 n : ℚ)

end A383957

/-!
# A383958: Sum of the legs of the unique primitive Pythagorean triple (a,b,c) such that (a-b+c)/2 = A000108(n) and its long leg and hypotenuse are consecutive natural numbers.

The programs for A383958, the canonical program `A383958.P9624006830103847093` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383958 has offset 0).

The definition of A383958 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A383958.P9624006830103847093

`2*A001246(n)-1`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A383958

/-- `2*A001246(n)-1` -/
def P9624006830103847093.Spec : Prop :=
  ∀ n, P9624006830103847093.a n = A383958 n

theorem P9624006830103847093.correct : P9624006830103847093.Spec := by
  intro n
  simp only [A383958]

end A383958

/-! ## A383958.P13554302666530694050

`2*A000108(n)²-1`
-/

namespace A383958.P13554302666530694050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000108 n ^ 2 - 1

end

end A383958.P13554302666530694050

namespace A383958

/-- `2*A000108(n)²-1` -/
def P13554302666530694050.Spec : Prop :=
  ∀ n, P13554302666530694050.a n = A383958 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P13554302666530694050.correct : P13554302666530694050.Spec := by
  sequence_tactic Tactics.offset_window_closers [A383958] [A383958.P13554302666530694050.a, A383958.P9624006830103847093.a] []

end A383958

/-! ## A383958.P7248137906075681257

`2*(C(2*n, n)/(1+n))²-1`
-/

namespace A383958.P7248137906075681257
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((Nat.choose (2 * n) n : ℚ) / (1 + n : ℚ)) ^ 2 - 1

end

end A383958.P7248137906075681257

namespace A383958

/-- `2*(C(2*n, n)/(1+n))²-1` -/
def P7248137906075681257.Spec : Prop :=
  ∀ n, P7248137906075681257.a n = (A383958 n : ℚ)

end A383958

/-! ## A383958.P6194889009772631266

`2*(C(2*n, n)/(n+1))^2-1`
-/

namespace A383958.P6194889009772631266
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((Nat.choose (2 * n) n : ℚ) / (n + 1 : ℚ)) ^ 2 - 1

end

end A383958.P6194889009772631266

namespace A383958

/-- `2*(C(2*n, n)/(n+1))^2-1` -/
def P6194889009772631266.Spec : Prop :=
  ∀ n, P6194889009772631266.a n = (A383958 n : ℚ)

end A383958

/-! ## A383958.P13670262090835189912

`(C(2*n, n)/(2*n-(n-1)))²*2-1`
-/

namespace A383958.P13670262090835189912
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.choose (2 * n) n : ℚ) / ((2 * n : ℤ) - ((n : ℤ) - 1) : ℚ)) ^ 2 * 2 - 1

end

end A383958.P13670262090835189912

namespace A383958

/-- `(C(2*n, n)/(2*n-(n-1)))²*2-1` -/
def P13670262090835189912.Spec : Prop :=
  ∀ n, P13670262090835189912.a n = (A383958 n : ℚ)

end A383958

/-! ## A383958.P15265873980054405179

`2*A168491(n)²-1`
-/

namespace A383958.P15265873980054405179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A168491 n ^ 2 - 1

end

end A383958.P15265873980054405179

namespace A383958

/-- `2*A168491(n)²-1` -/
def P15265873980054405179.Spec : Prop :=
  ∀ n, P15265873980054405179.a n = A383958 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15265873980054405179.correct : P15265873980054405179.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383958] [A383958.P15265873980054405179.a, A383958.P9624006830103847093.a] [A001246, A001246.P6480413615949402633.a, A168491, A168491.P1156082334228349470.a, A000108, A000108.P17551949696095299361.a]

end A383958

/-! ## A383958.P14012234536357969682

`2*A039599(∑[n])²-1`
-/

namespace A383958.P14012234536357969682
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A039599 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - 1

end

end A383958.P14012234536357969682

namespace A383958

/-- `2*A039599(∑[n])²-1` -/
def P14012234536357969682.Spec : Prop :=
  ∀ n, P14012234536357969682.a n = A383958 n

end A383958

/-! ## A383958.P12969803310273729068

`A386291(n)-A383251(n)`
-/

namespace A383958.P12969803310273729068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386291 n - A383251 n

end

end A383958.P12969803310273729068

namespace A383958

/-- `A386291(n)-A383251(n)` -/
def P12969803310273729068.Spec : Prop :=
  ∀ n, P12969803310273729068.a n = A383958 n

/-- Found by the tactic `unfold_references`. -/
theorem P12969803310273729068.correct : P12969803310273729068.Spec := by
  intro n
  simp only [A383958, Nat.add_sub_cancel, A383958.P12969803310273729068.a, A383958.P9624006830103847093.a, A001246, A001246.P6480413615949402633.a, A383251, A383251.P10776672623636940607.a, A386291, A386291.P6378607592052834356.a, A000108, A000108.P17551949696095299361.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A383958

/-! ## A383958.P10945785400479507281

`A383957(n)-2*A383251(n)`
-/

namespace A383958.P10945785400479507281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383957 n - 2 * A383251 n

end

end A383958.P10945785400479507281

namespace A383958

/-- `A383957(n)-2*A383251(n)` -/
def P10945785400479507281.Spec : Prop :=
  ∀ n, P10945785400479507281.a n = A383958 n

/-- Found by the tactic `unfold_references`. -/
theorem P10945785400479507281.correct : P10945785400479507281.Spec := by
  intro n
  simp only [A383958, Nat.add_sub_cancel, A383958.P10945785400479507281.a, A383958.P9624006830103847093.a, A001246, A001246.P6480413615949402633.a, A383251, A383251.P10776672623636940607.a, A383957, A383957.P8900195989436403223.a, A000108, A000108.P17551949696095299361.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A383958

/-! ## A383958.P15050974099686901844

`A386291(n)+A386291(n)-A383957(n)`
-/

namespace A383958.P15050974099686901844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386291 n + (A386291 n - A383957 n)

end

end A383958.P15050974099686901844

namespace A383958

/-- `A386291(n)+A386291(n)-A383957(n)` -/
def P15050974099686901844.Spec : Prop :=
  ∀ n, P15050974099686901844.a n = A383958 n

/-- Found by the tactic `unfold_references`. -/
theorem P15050974099686901844.correct : P15050974099686901844.Spec := by
  intro n
  simp only [A383958, Nat.add_sub_cancel, A383958.P15050974099686901844.a, A383958.P9624006830103847093.a, A001246, A001246.P6480413615949402633.a, A383957, A383957.P8900195989436403223.a, A386291, A386291.P6378607592052834356.a, A000108, A000108.P17551949696095299361.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A383958

/-!
# A383959: The number of prime powers p^e having the property that e is a unitary divisor of the p-adic valuation of n.

The programs for A383959, the canonical program `A383959.P1818647861430019517` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383959 has offset 1).

The definition of A383959 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A383959.P1818647861430019517

`∑{e}[1+n, A034444(#)]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A383959

/-- `∑{e}[1+n, A034444(#)]` -/
def P1818647861430019517.Spec : Prop :=
  ∀ n, P1818647861430019517.a n = A383959 (n + 1)

theorem P1818647861430019517.correct : P1818647861430019517.Spec := by
  intro n
  simp only [A383959, Nat.add_sub_cancel]

end A383959

/-! ## A383959.P8856419237401576182

`∑{e}[n+1, A048669(#)]`
-/

namespace A383959.P8856419237401576182
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A048669 (Nat.factorization (f1 n) p)

end

end A383959.P8856419237401576182

namespace A383959

/-- `∑{e}[n+1, A048669(#)]` -/
def P8856419237401576182.Spec : Prop :=
  ∀ n, P8856419237401576182.a n = A383959 (n + 1)

end A383959

/-! ## A383959.P7384130574368570640

`∑{e}[n+1, A365488(#)]`
-/

namespace A383959.P7384130574368570640
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A365488 (Nat.factorization (f1 n) p)

end

end A383959.P7384130574368570640

namespace A383959

/-- `∑{e}[n+1, A365488(#)]` -/
def P7384130574368570640.Spec : Prop :=
  ∀ n, P7384130574368570640.a n = A383959 (n + 1)

end A383959

/-! ## A383959.P15231765505928408826

`∑{e}[n+1, A365491(#)]`
-/

namespace A383959.P15231765505928408826
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A365491 (Nat.factorization (f1 n) p)

end

end A383959.P15231765505928408826

namespace A383959

/-- `∑{e}[n+1, A365491(#)]` -/
def P15231765505928408826.Spec : Prop :=
  ∀ n, P15231765505928408826.a n = A383959 (n + 1)

end A383959

/-! ## A383959.P8933668601325788946

`∑{e}[1+n, A365499(#)]`
-/

namespace A383959.P8933668601325788946
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A365499 (Nat.factorization (f1 n) p)

end

end A383959.P8933668601325788946

namespace A383959

/-- `∑{e}[1+n, A365499(#)]` -/
def P8933668601325788946.Spec : Prop :=
  ∀ n, P8933668601325788946.a n = A383959 (n + 1)

end A383959

/-! ## A383959.P8741952317620610635

`∑{e}[n+1, A369310(#)]`
-/

namespace A383959.P8741952317620610635
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A369310 (Nat.factorization (f1 n) p)

end

end A383959.P8741952317620610635

namespace A383959

/-- `∑{e}[n+1, A369310(#)]` -/
def P8741952317620610635.Spec : Prop :=
  ∀ n, P8741952317620610635.a n = A383959 (n + 1)

end A383959

/-!
# A383960: The number of prime powers p^e having the property that e is an infinitary divisor of the p-adic valuation of n.

The programs for A383960, the canonical program `A383960.P12625858686405319927` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383960 has offset 1).

The definition of A383960 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A383960.P3570314713610097032

`∑{e}[1+n, A037445(#)]`
-/

namespace A383960.P3570314713610097032
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A037445 (Nat.factorization (f1 n) p)

end

end A383960.P3570314713610097032

namespace A383960

/-- `∑{e}[1+n, A037445(#)]` -/
def P3570314713610097032.Spec : Prop :=
  ∀ n, P3570314713610097032.a n = A383960 (n + 1)

end A383960

/-! ## A383960.P12625858686405319927

`∑{e}[1+n, A286324(#)]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A383960

/-- `∑{e}[1+n, A286324(#)]` -/
def P12625858686405319927.Spec : Prop :=
  ∀ n, P12625858686405319927.a n = A383960 (n + 1)

theorem P12625858686405319927.correct : P12625858686405319927.Spec := by
  intro n
  simp only [A383960, Nat.add_sub_cancel]

end A383960

/-! ## A383960.P305178070729468511

`∑{e}[n+1, A318307(#)]`
-/

namespace A383960.P305178070729468511
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A318307 (Nat.factorization (f1 n) p)

end

end A383960.P305178070729468511

namespace A383960

/-- `∑{e}[n+1, A318307(#)]` -/
def P305178070729468511.Spec : Prop :=
  ∀ n, P305178070729468511.a n = A383960 (n + 1)

end A383960

/-! ## A383960.P7169696353617139517

`∑{e}[n+1, A399829(#)]`
-/

namespace A383960.P7169696353617139517
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A399829 (Nat.factorization (f1 n) p)

end

end A383960.P7169696353617139517

namespace A383960

/-- `∑{e}[n+1, A399829(#)]` -/
def P7169696353617139517.Spec : Prop :=
  ∀ n, P7169696353617139517.a n = A383960 (n + 1)

end A383960

/-! ## A383960.P13543120979357752490

`∑{e}[1+n, A400139(#)]`
-/

namespace A383960.P13543120979357752490
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A400139 (Nat.factorization (f1 n) p)

end

end A383960.P13543120979357752490

namespace A383960

/-- `∑{e}[1+n, A400139(#)]` -/
def P13543120979357752490.Spec : Prop :=
  ∀ n, P13543120979357752490.a n = A383960 (n + 1)

end A383960

/-! ## A383960.P11089370358495686148

`A048675(A383865(n+1))`
-/

namespace A383960.P11089370358495686148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048675 (A383865 (n + 1)).toNat

end

end A383960.P11089370358495686148

namespace A383960

/-- `A048675(A383865(n+1))` -/
def P11089370358495686148.Spec : Prop :=
  ∀ n, P11089370358495686148.a n = A383960 (n + 1)

end A383960

/-!
# A383962: Irregular triangle read by rows: T(n,k) is the index of the k-th odd divisor in the list of divisors of n, with n >= 1, k >= 1.

The programs for A383962, there is no canonical definition to state claims against.
-/

/-! ## A383962.P17622029398219035815

`A029931(gcd(A341970(n+1), A372092(3*(n+1))))`
-/

namespace A383962.P17622029398219035815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029931 (Int.gcd (A341970 (n + 1)) (A372092 (3 * (n + 1))))

end

end A383962.P17622029398219035815

/-! ## A383962.P11369032149511096399

`A341970(n+1)-A121373(A001567(n+3))`
-/

namespace A383962.P11369032149511096399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341970 (n + 1) - A121373 (A001567 (n + 3)).toNat

end

end A383962.P11369032149511096399

/-! ## A383962.P10360968208577501734

`A341970(n+1)-A341995(A063509(n+1))`
-/

namespace A383962.P10360968208577501734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341970 (n + 1) - A341995 (A063509 (n + 1)).toNat

end

end A383962.P10360968208577501734

/-! ## A383962.P17466289569884174381

`A341970(n+1)-A354353(A146221(n+5))`
-/

namespace A383962.P17466289569884174381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341970 (n + 1) - A354353 (A146221 (n + 5)).toNat

end

end A383962.P17466289569884174381

/-! ## A383962.P12535810027715000797

`A083897(xor(A010785(2*n+1), A389142(n)))`
-/

namespace A383962.P12535810027715000797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083897 (Int.xor (A010785 (2 * n + 1)) (A389142 n)).toNat

end

end A383962.P12535810027715000797

/-!
# A383963: Irregular triangle read by rows: T(n,k) is the sum of the k-th pair of conjugate divisors of n. If n is a square then the central term in the row n is equal to 2*sqrt(n), with n >= 1, 1 <= k <= A000005(n).

The programs for A383963, there is no canonical definition to state claims against.
-/

/-! ## A383963.P3392192470828850798

`A002024(A056534(1+n))+1`
-/

namespace A383963.P3392192470828850798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A056534 (1 + n)).toNat + 1

end

end A383963.P3392192470828850798

/-! ## A383963.P12094330957566920759

`A056538(1+n)+A027750(n+1)`
-/

namespace A383963.P12094330957566920759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056538 (1 + n) + A027750 (n + 1)

end

end A383963.P12094330957566920759

/-! ## A383963.P9807028770625925968

`A056538(n+1)+abs(A233773(1+n))`
-/

namespace A383963.P9807028770625925968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056538 (n + 1) + |A233773 (1 + n)|

end

end A383963.P9807028770625925968

/-! ## A383963.P12326704106109354368

`A056538(n+1)+runs[A244051(n+1)]`
-/

namespace A383963.P12326704106109354368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244051 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056538 (n + 1) + ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℤ)

end

end A383963.P12326704106109354368

/-! ## A383963.P3415346218843656153

`A056538(n+1)+A263730(2+n)+1`
-/

namespace A383963.P3415346218843656153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056538 (n + 1) + (A263730 (2 + n) + 1)

end

end A383963.P3415346218843656153

/-! ## A383963.P8131541182399208581

`A027750(n+1)+A004736(A056534(n+1))`
-/

namespace A383963.P8131541182399208581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027750 (n + 1) + A004736 (A056534 (n + 1)).toNat

end

end A383963.P8131541182399208581

/-! ## A383963.P11312976905707990642

`A056538(n+1)+A002260(A056534(n+1))`
-/

namespace A383963.P11312976905707990642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056538 (n + 1) + A002260 (A056534 (n + 1)).toNat

end

end A383963.P11312976905707990642

/-! ## A383963.P7330754599365621502

`A004736(A056538(n+1)+A056534(n+1))`
-/

namespace A383963.P7330754599365621502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (A056538 (n + 1) + A056534 (n + 1)).toNat

end

end A383963.P7330754599365621502

/-! ## A383963.P16729671617991864122

`A056538(n+1)+gcd(A000038(n), A233773(n+1))`
-/

namespace A383963.P16729671617991864122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056538 (n + 1) + (Int.gcd (A000038 n) (A233773 (n + 1)) : ℤ)

end

end A383963.P16729671617991864122

/-! ## A383963.P8901737532793826380

`A056538(n+1)+A002260(eq[1, A051731(n+1)]+1)`
-/

namespace A383963.P8901737532793826380
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056538 (n + 1) + A002260 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A383963.P8901737532793826380

/-!
# A383966: Numbers k such that floor(2^k / 5) is a prime.

The programs for A383966, there is no canonical definition to state claims against.
-/

/-! ## A383966.P7424751832213886692

`eq[A010726(n), A074717(n+1)]`
-/

namespace A383966.P7424751832213886692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010726 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074717 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A383966.P7424751832213886692

/-! ## A383966.P13931952474529358856

`eq[A074717(n+1), A086064(n)]`
-/

namespace A383966.P13931952474529358856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074717 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086064 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A383966.P13931952474529358856

/-!
# A383967: Inventory sequence recording number of terms with 1,2,3,... decimal digits. Count until occurrence of a term = 0, whereupon reset the count; continue.

The programs for A383967, there is no canonical definition to state claims against.
-/

/-! ## A383967.P18397813940440936830

`∏{e}[A001969(A219531(n))+1, #]-1`
-/

namespace A383967.P18397813940440936830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001969 (A219531 n).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p : ℕ) : ℤ) - 1

end

end A383967.P18397813940440936830

/-! ## A383967.P12762560778290584004

`A324861(gcd(A000079(n), A322389(n+1)))`
-/

namespace A383967.P12762560778290584004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324861 (Int.gcd (A000079 n) (A322389 (n + 1)))

end

end A383967.P12762560778290584004

/-! ## A383967.P7622073606089806036

`A002487(A014551(n))%A002487(A387415(n+1))`
-/

namespace A383967.P7622073606089806036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002487 (A014551 n).toNat) (A002487 (A387415 (n + 1)).toNat)

end

end A383967.P7622073606089806036

/-! ## A383967.P626947330944141353

`A060575(A166467(n))`
-/

namespace A383967.P626947330944141353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060575 (A166467 n).toNat

end

end A383967.P626947330944141353

/-! ## A383967.P18310477058480918428

`A119387(A288298(n))`
-/

namespace A383967.P18310477058480918428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119387 (A288298 n).toNat

end

end A383967.P18310477058480918428

/-!
# A383968: Number of distinct subsets S of [1..n] such that for all 1 <= k <= n, there exists two elements x,y in S (not necessarily distinct) such that x+y = 2k.

The programs for A383968, there is no canonical definition to state claims against.
-/

/-! ## A383968.P4089180447620898068

`A225687(A182299(n+2))`
-/

namespace A383968.P4089180447620898068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225687 (A182299 (n + 2)).toNat

end

end A383968.P4089180447620898068

/-! ## A383968.P11603614188247189302

`row(∑[A004526(A330645(n+1))]+1)`
-/

namespace A383968.P11603614188247189302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A330645 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A383968.P11603614188247189302

/-! ## A383968.P2642497112676963538

`A257639(A149259(n)+A000081(n))`
-/

namespace A383968.P2642497112676963538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257639 (A149259 n + A000081 n).toNat

end

end A383968.P2642497112676963538

/-! ## A383968.P6670293801576508202

`A120039(n+1)+A002024(A000108(n))`
-/

namespace A383968.P6670293801576508202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120039 (n + 1) + A002024 (A000108 n).toNat

end

end A383968.P6670293801576508202

/-! ## A383968.P6224739793480970554

`A000194(A148802(n))`
-/

namespace A383968.P6224739793480970554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A148802 n).toNat

end

end A383968.P6224739793480970554

/-!
# A383969: a(n) is the smallest even number m such that the set {m+1, m+3, m+5, ..., m+(2*n-1)} contains no prime numbers.

The programs for A383969, there is no canonical definition to state claims against.
-/

/-! ## A383969.P17747887837630677370

`A030296(2*(n+1))%Δ[A001015(n)]`
-/

namespace A383969.P17747887837630677370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001015 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030296 (2 * (n + 1))) (f1 (n + 1) - f1 n)

end

end A383969.P17747887837630677370

/-! ## A383969.P11909092795402584695

`A104138(n)%2*A030296(2*n+3)`
-/

namespace A383969.P11909092795402584695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A104138 n) 2 * A030296 (2 * n + 3)

end

end A383969.P11909092795402584695

/-! ## A383969.P11908307187473913025

`A030296(2*(n+1))-A048298(n²+8)`
-/

namespace A383969.P11908307187473913025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030296 (2 * (n + 1)) - A048298 (n ^ 2 + 8)

end

end A383969.P11908307187473913025

/-! ## A383969.P8611233008024287775

`A030296(2*n+2)%A078905(n+1)²`
-/

namespace A383969.P8611233008024287775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030296 (2 * n + 2)) (A078905 (n + 1) ^ 2)

end

end A383969.P8611233008024287775

/-! ## A383969.P7133738667191774489

`A030296(2*n+3)%A007623(n+1)²`
-/

namespace A383969.P7133738667191774489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030296 (2 * n + 3)) (A007623 (n + 1) ^ 2)

end

end A383969.P7133738667191774489

/-!
# A383971: Triprimes with sum of digits 3.

The programs for A383971, there is no canonical definition to state claims against.
-/

/-! ## A383971.P3433553905803164571

`∩[A050689(n+1), A052217(n+1)]`
-/

namespace A383971.P3433553905803164571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050689 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052217 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383971.P3433553905803164571

/-!
# A383972: Smallest number m such that (m*(m + 1)/2)^2 is divisible by n.

The programs for A383972, there is no canonical definition to state claims against.
-/

/-! ## A383972.P10151525527452484486

`A011772((n+1)/∏{p}[n+1, #^val(n+1, #²)])`
-/

namespace A383972.P10151525527452484486
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011772 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2) : ℕ) : ℚ))).toNat

end

end A383972.P10151525527452484486

/-! ## A383972.P2991067632700966081

`A344005(2*(1+n)/∏{p}[n+1, #^val(n+1, #²)])`
-/

namespace A383972.P2991067632700966081
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344005 (SequenceMachineLib.roundAway (2 * ((1 + n : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2) : ℕ) : ℚ)))).toNat

end

end A383972.P2991067632700966081

/-!
# A383974: Number of connected subsets of n edges of the icosahedron up to the 120 rotations and reflections of the icosahedron.

The programs for A383974, there is no canonical definition to state claims against.
-/

/-! ## A383974.P13884569933988923694

`A147680(A027040(n))`
-/

namespace A383974.P13884569933988923694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147680 (A027040 n).toNat

end

end A383974.P13884569933988923694

/-! ## A383974.P17136156547724707139

`A322744(A397863(n))`
-/

namespace A383974.P17136156547724707139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322744 (A397863 n).toNat

end

end A383974.P17136156547724707139

/-!
# A383976: In the binary expansion of n, expand bits 1 -> 11 and 0 -> 10.

The programs for A383976, the canonical program `A383976.P7897571520494240251` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383976 has offset 0).

The definition of A383976 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A383976.P7897571520494240251

`2+n%2+4*a(floor(n/2))` with `a(0)=2, a(1)=3`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383976

/-- `2+n%2+4*a(floor(n/2))` -/
def P7897571520494240251.Spec : Prop :=
  ∀ n, (P7897571520494240251.a n : ℤ) = A383976 n

theorem P7897571520494240251.correct : P7897571520494240251.Spec := by
  intro n
  simp only [A383976]

end A383976

/-! ## A383976.P7510107597376292456

`A374625(n)+A062880(n)`
-/

namespace A383976.P7510107597376292456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374625 n + A062880 n

end

end A383976.P7510107597376292456

namespace A383976

/-- `A374625(n)+A062880(n)` -/
def P7510107597376292456.Spec : Prop :=
  ∀ n, P7510107597376292456.a n = A383976 n

end A383976

/-! ## A383976.P7205102561498841345

`A374625(n)+floor(A145818(n+1)/2)`
-/

namespace A383976.P7205102561498841345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374625 n + ⌊(A145818 (n + 1) : ℚ) / 2⌋

end

end A383976.P7205102561498841345

namespace A383976

/-- `A374625(n)+floor(A145818(n+1)/2)` -/
def P7205102561498841345.Spec : Prop :=
  ∀ n, P7205102561498841345.a n = A383976 n

end A383976

/-! ## A383976.P14994062571274318265

`A020988(A070939(n))+A000695(n)`
-/

namespace A383976.P14994062571274318265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020988 (A070939 n).toNat + A000695 n

end

end A383976.P14994062571274318265

namespace A383976

/-- `A020988(A070939(n))+A000695(n)` -/
def P14994062571274318265.Spec : Prop :=
  ∀ n, P14994062571274318265.a n = A383976 n

end A383976

/-! ## A383976.P2325986333358471052

`or(A062880(A028310(n)), A374625(n))`
-/

namespace A383976.P2325986333358471052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A062880 (A028310 n).toNat) (A374625 n)

end

end A383976.P2325986333358471052

namespace A383976

/-- `or(A062880(A028310(n)), A374625(n))` -/
def P2325986333358471052.Spec : Prop :=
  ∀ n, P2325986333358471052.a n = A383976 n

end A383976

/-! ## A383976.P17380734667706244669

`A000695(n)+A374625(n)+A000695(n)`
-/

namespace A383976.P17380734667706244669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000695 n + (A374625 n + A000695 n)

end

end A383976.P17380734667706244669

namespace A383976

/-- `A000695(n)+A374625(n)+A000695(n)` -/
def P17380734667706244669.Spec : Prop :=
  ∀ n, P17380734667706244669.a n = A383976 n

end A383976

/-! ## A383976.P8215968866617135895

`or(A001196(n), A266530(A053644(2*(n+2))))`
-/

namespace A383976.P8215968866617135895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001196 n) (A266530 (A053644 (2 * (n + 2))).toNat)

end

end A383976.P8215968866617135895

namespace A383976

/-- `or(A001196(n), A266530(A053644(2*(n+2))))` -/
def P8215968866617135895.Spec : Prop :=
  ∀ n, P8215968866617135895.a n = A383976 n

end A383976

/-! ## A383976.P5592627203857704910

`A032804(A346303(n+1)-n)`
-/

namespace A383976.P5592627203857704910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032804 (A346303 (n + 1) - (n : ℤ)).toNat

end

end A383976.P5592627203857704910

namespace A383976

/-- `A032804(A346303(n+1)-n)` -/
def P5592627203857704910.Spec : Prop :=
  ∀ n, P5592627203857704910.a n = A383976 n

end A383976

/-! ## A383976.P13764866010419293373

`A374625(n)+A023717(A005823(n+1))`
-/

namespace A383976.P13764866010419293373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374625 n + A023717 (A005823 (n + 1)).toNat

end

end A383976.P13764866010419293373

namespace A383976

/-- `A374625(n)+A023717(A005823(n+1))` -/
def P13764866010419293373.Spec : Prop :=
  ∀ n, P13764866010419293373.a n = A383976 n

end A383976

/-! ## A383976.P13738864637384600832

`A005352(A374625(n))`
-/

namespace A383976.P13738864637384600832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005352 (A374625 n).toNat

end

end A383976.P13738864637384600832

namespace A383976

/-- `A005352(A374625(n))` -/
def P13738864637384600832.Spec : Prop :=
  ∀ n, P13738864637384600832.a n = A383976 n

end A383976

/-! ## A383976.P11005415127946919094

`A374625(n)+A005843(A098871(n)-1)`
-/

namespace A383976.P11005415127946919094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374625 n + A005843 (A098871 n - 1).toNat

end

end A383976.P11005415127946919094

namespace A383976

/-- `A374625(n)+A005843(A098871(n)-1)` -/
def P11005415127946919094.Spec : Prop :=
  ∀ n, P11005415127946919094.a n = A383976 n

end A383976

/-! ## A383976.P8837021774827457644

`xor(A004442(A374625(n)), A145812(n+1))`
-/

namespace A383976.P8837021774827457644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A004442 (A374625 n).toNat) (A145812 (n + 1))

end

end A383976.P8837021774827457644

namespace A383976

/-- `xor(A004442(A374625(n)), A145812(n+1))` -/
def P8837021774827457644.Spec : Prop :=
  ∀ n, P8837021774827457644.a n = A383976 n

end A383976

/-! ## A383976.P10271464042574514494

`A374625(n)+A005843(floor(A145812(n+1)/2))`
-/

namespace A383976.P10271464042574514494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374625 n + A005843 ⌊(A145812 (n + 1) : ℚ) / 2⌋.toNat

end

end A383976.P10271464042574514494

namespace A383976

/-- `A374625(n)+A005843(floor(A145812(n+1)/2))` -/
def P10271464042574514494.Spec : Prop :=
  ∀ n, P10271464042574514494.a n = A383976 n

end A383976

/-! ## A383976.P627883386098124704

`A374625(n)+A005843(A001196(n)+1-A145812(n+1))`
-/

namespace A383976.P627883386098124704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374625 n + A005843 (A001196 n + (1 - A145812 (n + 1))).toNat

end

end A383976.P627883386098124704

namespace A383976

/-- `A374625(n)+A005843(A001196(n)+1-A145812(n+1))` -/
def P627883386098124704.Spec : Prop :=
  ∀ n, P627883386098124704.a n = A383976 n

end A383976

/-!
# A383978: Primes with at least two identical trailing digits.

The programs for A383978, there is no canonical definition to state claims against.
-/

/-! ## A383978.P3859877711995540676

`p?[A314181(2*n)]`
-/

namespace A383978.P3859877711995540676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314181 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A383978.P3859877711995540676

/-! ## A383978.P10470349020574502362

`filter[A314181(2*n), A010051(#)]`
-/

namespace A383978.P10470349020574502362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314181 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A383978.P10470349020574502362

/-! ## A383978.P4150274736230996756

`filter[A314181(2*n), A174275(#)]`
-/

namespace A383978.P4150274736230996756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314181 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174275 (f1 j).toNat = 1) n)

end

end A383978.P4150274736230996756

/-! ## A383978.P10700545603313691575

`filter[A314181(2*n), A323153(#)]`
-/

namespace A383978.P10700545603313691575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314181 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A383978.P10700545603313691575

/-! ## A383978.P16248946475592415264

`filter[A314181(2*n), A353817(#)]`
-/

namespace A383978.P16248946475592415264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314181 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353817 (f1 j).toNat = 1) n)

end

end A383978.P16248946475592415264

/-! ## A383978.P12593629262515107349

`∩[A003626(n+1), A314181(n)]`
-/

namespace A383978.P12593629262515107349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003626 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314181 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383978.P12593629262515107349

/-! ## A383978.P16863166166620021632

`∩[A296923(n+1), A314181(n)]`
-/

namespace A383978.P16863166166620021632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296923 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314181 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383978.P16863166166620021632

/-! ## A383978.P245365373888827636

`filter[A314181(2*n), A171387(#)]`
-/

namespace A383978.P245365373888827636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314181 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A171387 (f1 j).toNat = 1) n)

end

end A383978.P245365373888827636

/-!
# A383979: a(n) is the number of n-digit terms in A383978.

The programs for A383979, there is no canonical definition to state claims against.
-/

/-! ## A383979.P10425510023120202466

`A117967(A002296(n)-A048993(n))`
-/

namespace A383979.P10425510023120202466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117967 (A002296 n - A048993 n).toNat

end

end A383979.P10425510023120202466

/-!
# A383980: Length of shortest path (in Chebyshev distance) that touches all cells in an n X n grid.

The programs for A383980, there is no canonical definition to state claims against.
-/

/-! ## A383980.P5031301416294005060

`∑[A398355(n)%n!]`
-/

namespace A383980.P5031301416294005060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A398355 n) (Nat.factorial n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A383980.P5031301416294005060

/-! ## A383980.P11385104344832231554

`A156878(A075641(n+2))`
-/

namespace A383980.P11385104344832231554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156878 (A075641 (n + 2)).toNat

end

end A383980.P11385104344832231554

/-! ## A383980.P4169107048301835760

`A272058(n)-A280618(n)`
-/

namespace A383980.P4169107048301835760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272058 n - A280618 n

end

end A383980.P4169107048301835760

/-! ## A383980.P321260443962851145

`A389317(n)-A359339(n)`
-/

namespace A383980.P321260443962851145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389317 n - A359339 n

end

end A383980.P321260443962851145

/-! ## A383980.P13049203856909094884

`∑[A373068(n)*A398355(n)]`
-/

namespace A383980.P13049203856909094884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373068 n * A398355 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A383980.P13049203856909094884

/-!
# A383981: Number of connected subsets of n edges of the rhombic dodecahedron up to the 48 rotations and reflections of the rhombic dodecahedron.

The programs for A383981, there is no canonical definition to state claims against.
-/

/-! ## A383981.P4518860612191972017

`A220844(A148184(n))`
-/

namespace A383981.P4518860612191972017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220844 (A148184 n).toNat

end

end A383981.P4518860612191972017

/-! ## A383981.P14828182209448550621

`A325131(A206432(n))`
-/

namespace A383981.P14828182209448550621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325131 (A206432 n).toNat

end

end A383981.P14828182209448550621

/-! ## A383981.P1626802513687339605

`A169755(A196195(n+1))`
-/

namespace A383981.P1626802513687339605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169755 (A196195 (n + 1)).toNat

end

end A383981.P1626802513687339605

/-!
# A383982: Number of connected subsets of n edges of the cuboctahedron up to the 48 rotations and reflections of the cuboctahedron.

The programs for A383982, there is no canonical definition to state claims against.
-/

/-! ## A383982.P5833358560450248766

`A023193(A150440(n))`
-/

namespace A383982.P5833358560450248766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023193 (A150440 n).toNat

end

end A383982.P5833358560450248766

/-! ## A383982.P13692308688261986462

`A185264(A390800(n+1))+A003449(n+4)`
-/

namespace A383982.P13692308688261986462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185264 (A390800 (n + 1)).toNat + A003449 (n + 4)

end

end A383982.P13692308688261986462

/-! ## A383982.P13978269000516298502

`A023193(2*A149412(n))-A346754(A285722(n+1))`
-/

namespace A383982.P13978269000516298502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023193 (2 * A149412 n).toNat - A346754 (A285722 (n + 1)).toNat

end

end A383982.P13978269000516298502

/-!
# A383983: Number of connected subsets of n edges of the rhombic triacontahedron up to the 120 rotations and reflections of the rhombic triacontahedron.

The programs for A383983, there is no canonical definition to state claims against.
-/

/-! ## A383983.P2593973063501454570

`A156562(A148915(n))`
-/

namespace A383983.P2593973063501454570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156562 (A148915 n).toNat

end

end A383983.P2593973063501454570

/-! ## A383983.P12936874231370025515

`A332086(A151095(n)+1)`
-/

namespace A383983.P12936874231370025515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332086 (A151095 n + 1).toNat

end

end A383983.P12936874231370025515

/-! ## A383983.P10841488260536741953

`A215935(A007889(n))+A000228(n+1)`
-/

namespace A383983.P10841488260536741953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215935 (A007889 n).toNat + A000228 (n + 1)

end

end A383983.P10841488260536741953

/-!
# A383984: Number of connected subsets of n edges of the icosidodecahedron up to the 120 rotations and reflections of the icosidodecahedron.

The programs for A383984, there is no canonical definition to state claims against.
-/

/-! ## A383984.P17366786348815436140

`A351567(A109283(n))+A106228(n)`
-/

namespace A383984.P17366786348815436140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351567 (A109283 n).toNat + A106228 n

end

end A383984.P17366786348815436140

/-! ## A383984.P1084997718560360991

`A326622(A365773(n))+A106228(n)`
-/

namespace A383984.P1084997718560360991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326622 (A365773 n).toNat + A106228 n

end

end A383984.P1084997718560360991

/-! ## A383984.P14068232293176271256

`A106228(n)+A093555(A069062(n+1))`
-/

namespace A383984.P14068232293176271256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106228 n + A093555 (A069062 (n + 1)).toNat

end

end A383984.P14068232293176271256

/-!
# A383987: Series expansion of the exponential generating function -tridend(-(1-exp(x))) where tridend(x) = (1 - 3*x - sqrt(1+6*x+x^2)) / (4*x) (A001003).

The programs for A383987, there is no canonical definition to state claims against.
-/

/-! ## A383987.P10229635704600462144

`A383991(n)+A112437(A067096(n+1))`
-/

namespace A383987.P10229635704600462144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383991 n + A112437 (A067096 (n + 1)).toNat

end

end A383987.P10229635704600462144

/-!
# A383988: Series expansion of the exponential generating function -postLie(1-exp(x)) where postLie(x) = -log((1 + sqrt(1-4*x)) / 2) (given by A006963).

The programs for A383988, there is no canonical definition to state claims against.
-/

/-! ## A383988.P4167137083182360665

`A350633(n)-A272619(A209306(n))`
-/

namespace A383988.P4167137083182360665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350633 n - A272619 (A209306 n).toNat

end

end A383988.P4167137083182360665

/-!
# A383989: Series expansion of the exponential generating function ff6^!(exp(x)-1) where ff6^!(x) = x * (1-3*x-x^2+x^3) / (1+3*x+x^2-x^3).

The programs for A383989, there is no canonical definition to state claims against.
-/

/-! ## A383989.P16668136779682939539

`A000367(n)*A182838(A183125(n))`
-/

namespace A383989.P16668136779682939539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000367 n * A182838 (A183125 n).toNat

end

end A383989.P16668136779682939539

/-!
# A383990: Series expansion of the exponential generating function exp(-dend(-x))-1 where dend(x) = (1 - sqrt(1+4*x)) / (2*x) + 1 (given by A000108).

The programs for A383990, there is no canonical definition to state claims against.
-/

/-! ## A383990.P3447190431947098076

`A208975(n)-A357924(A000751(n))`
-/

namespace A383990.P3447190431947098076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208975 n - A357924 (A000751 n).toNat

end

end A383990.P3447190431947098076

/-!
# A383993: Series expansion of the exponential generating function exp(tridup^!(x)) - 1 where tridup^!(x) = x / ((1+x) * (1+2*x)).

The programs for A383993, there is no canonical definition to state claims against.
-/

/-! ## A383993.P16213476509341587119

`A174859(A299123(n+1))`
-/

namespace A383993.P16213476509341587119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174859 (A299123 (n + 1)).toNat

end

end A383993.P16213476509341587119

/-!
# A383994: Series expansion of the exponential generating function exp(wnp^!(x)) - 1 where wnp^!(x) = log(1+x) - x^2/(1+x).

The programs for A383994, there is no canonical definition to state claims against.
-/

/-! ## A383994.P4119378728077571153

`A195828(∑[A006248(n+1)])*A029880(n)`
-/

namespace A383994.P4119378728077571153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006248 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195828 (∑ j ∈ Finset.range (n + 1), f1 j).toNat * A029880 n

end

end A383994.P4119378728077571153

/-!
# A383996: a(n) = Product_{k=0..n-1} (n-4*k).

The programs for A383996, there is no canonical definition to state claims against.
-/

/-! ## A383996.P15285319435708637854

`A384216(A000217(n+4)-4)`
-/

namespace A383996.P15285319435708637854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384216 (A000217 (n + 4) - 4).toNat

end

end A383996.P15285319435708637854

/-!
# A383997: a(n) = Product_{k=0..n-1} (n-5*k).

The programs for A383997, there is no canonical definition to state claims against.
-/

/-! ## A383997.P15405645358595556170

`A384216(A056115(n)+10)`
-/

namespace A383997.P15405645358595556170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384216 (A056115 n + 10).toNat

end

end A383997.P15405645358595556170

/-!
# A383998: Number of distinct truncated Graham sequences (as in Graham's Tree Reconstruction Conjecture) of length 4 on trees of order n.

The programs for A383998, there is no canonical definition to state claims against.
-/

/-! ## A383998.P6018698165393306530

`A000196(A024175(n))`
-/

namespace A383998.P6018698165393306530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A024175 n).toNat

end

end A383998.P6018698165393306530

/-! ## A383998.P12208080542631706782

`A178786(A036767(n))`
-/

namespace A383998.P12208080542631706782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178786 (A036767 n).toNat

end

end A383998.P12208080542631706782

/-! ## A383998.P11053691636322143198

`A111654(A125809(n))`
-/

namespace A383998.P11053691636322143198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111654 (A125809 n).toNat

end

end A383998.P11053691636322143198

/-! ## A383998.P14567710218405916359

`A100617(A148195(n))`
-/

namespace A383998.P14567710218405916359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100617 (A148195 n).toNat

end

end A383998.P14567710218405916359

/-! ## A383998.P1803023881622128296

`A000194(A291292(n))`
-/

namespace A383998.P1803023881622128296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A291292 n).toNat

end

end A383998.P1803023881622128296

/-!
# A383999: Sequence obtained by replacing 3-term subwords of A003849 by 0,1,2,3 as described in Comments.

The programs for A383999, the canonical program `A383999.P17329043194853492655` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383999 has offset 1).

The definition of A383999 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A383999.P16584588142588704491

`A277867(A035614(n))%4`
-/

namespace A383999.P16584588142588704491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A277867 (A035614 n).toNat) 4

end

end A383999.P16584588142588704491

namespace A383999

/-- `A277867(A035614(n))%4` -/
def P16584588142588704491.Spec : Prop :=
  ∀ n, P16584588142588704491.a n = A383999 (n + 1)

end A383999

/-! ## A383999.P7970820970998843354

`xor(log2(A003842(2+n)), A003842(n))`
-/

namespace A383999.P7970820970998843354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (SequenceMachineLib.roundAway (Real.logb 2 (A003842 (2 + n) : ℝ))) (A003842 n)

end

end A383999.P7970820970998843354

namespace A383999

/-- `xor(log2(A003842(2+n)), A003842(n))` -/
def P7970820970998843354.Spec : Prop :=
  ∀ n, P7970820970998843354.a n = A383999 (n + 1)

end A383999

/-! ## A383999.P17329043194853492655

`xor(A003849(n)+1, A003849(n+2))`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A383999

/-- `xor(A003849(n)+1, A003849(n+2))` -/
def P17329043194853492655.Spec : Prop :=
  ∀ n, P17329043194853492655.a n = A383999 (n + 1)

theorem P17329043194853492655.correct : P17329043194853492655.Spec := by
  intro n
  simp only [A383999, Nat.add_sub_cancel]

end A383999

/-! ## A383999.P13606958635089539219

`xor(A014675(n+2)+1, A014675(n))`
-/

namespace A383999.P13606958635089539219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A014675 (n + 2) + 1) (A014675 n)

end

end A383999.P13606958635089539219

namespace A383999

/-- `xor(A014675(n+2)+1, A014675(n))` -/
def P13606958635089539219.Spec : Prop :=
  ∀ n, P13606958635089539219.a n = A383999 (n + 1)

end A383999

/-! ## A383999.P2907531454742683940

`xor(A000035(A104324(n+2)), A003842(n))`
-/

namespace A383999.P2907531454742683940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000035 (A104324 (n + 2)).toNat) (A003842 n)

end

end A383999.P2907531454742683940

namespace A383999

/-- `xor(A000035(A104324(n+2)), A003842(n))` -/
def P2907531454742683940.Spec : Prop :=
  ∀ n, P2907531454742683940.a n = A383999 (n + 1)

end A383999

/-! ## A383999.P15174351755347153055

`val(Δ[A003714(n)²]+1, 2)`
-/

namespace A383999.P15174351755347153055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003714 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (n + 1) - f1 n + 1).toNat 2

end

end A383999.P15174351755347153055

namespace A383999

/-- `val(Δ[A003714(n)²]+1, 2)` -/
def P15174351755347153055.Spec : Prop :=
  ∀ n, (P15174351755347153055.a n : ℤ) = A383999 (n + 1)

end A383999

/-! ## A383999.P16501398268447068397

`xor(A003842(n), A096270(A002251(n+3)))`
-/

namespace A383999.P16501398268447068397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A003842 n) (A096270 (A002251 (n + 3)).toNat)

end

end A383999.P16501398268447068397

namespace A383999

/-- `xor(A003842(n), A096270(A002251(n+3)))` -/
def P16501398268447068397.Spec : Prop :=
  ∀ n, P16501398268447068397.a n = A383999 (n + 1)

end A383999

/-! ## A383999.P13272996444439329948

`A372257(A085358(n))`
-/

namespace A383999.P13272996444439329948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372257 (A085358 n).toNat

end

end A383999.P13272996444439329948

namespace A383999

/-- `A372257(A085358(n))` -/
def P13272996444439329948.Spec : Prop :=
  ∀ n, P13272996444439329948.a n = A383999 (n + 1)

end A383999

