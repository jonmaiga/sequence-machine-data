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
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C050
import Seq.B000.C053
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
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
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
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A152801: a(n) = A152800(n+1,2n) for n>=0.

The programs for A152801, there is no canonical definition to state claims against.
-/

/-! ## A152801.P8311651473302489410

`A006318(n)-A195174(A306003(n+1))`
-/

namespace A152801.P8311651473302489410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006318 n - A195174 (A306003 (n + 1)).toNat

end

end A152801.P8311651473302489410

/-! ## A152801.P7296977838999595441

`A122639(A247594(n))`
-/

namespace A152801.P7296977838999595441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122639 (A247594 n).toNat

end

end A152801.P7296977838999595441

/-!
# A152802: a(n) = A152800(n+2,2n+1) for n>=0.

The programs for A152802, there is no canonical definition to state claims against.
-/

/-! ## A152802.P12884362086987711977

`A152800(A047667(n+1))`
-/

namespace A152802.P12884362086987711977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152800 (A047667 (n + 1)).toNat

end

end A152802.P12884362086987711977

/-! ## A152802.P9740738132928464169

`A094549(A150988(n))`
-/

namespace A152802.P9740738132928464169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094549 (A150988 n).toNat

end

end A152802.P9740738132928464169

/-!
# A152804: Largest term in rows of triangle A152800.

The programs for A152804, there is no canonical definition to state claims against.
-/

/-! ## A152804.P3454805409833147951

`A022819(A327071(n))+2^C(n, 2)`
-/

namespace A152804.P3454805409833147951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022819 (A327071 n).toNat + (2 ^ Nat.choose n 2 : ℤ)

end

end A152804.P3454805409833147951

/-! ## A152804.P3060592717978861458

`A008619(round(2*n/3)*A001142(n))`
-/

namespace A152804.P3060592717978861458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (SequenceMachineLib.roundAway (2 * ((n : ℚ) / 3)) * A001142 n).toNat

end

end A152804.P3060592717978861458

/-!
# A152806: Unsigned row sums of triangle A152805.

The programs for A152806, there is no canonical definition to state claims against.
-/

/-! ## A152806.P14058825595955016378

`char[3]+ceil(sqrt(A323587(n²)))`
-/

namespace A152806.P14058825595955016378
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + ⌈Real.sqrt (A323587 (n ^ 2) : ℝ)⌉

end

end A152806.P14058825595955016378

/-! ## A152806.P9238701990748348578

`A104739(A038149(n))`
-/

namespace A152806.P9238701990748348578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104739 (A038149 n).toNat

end

end A152806.P9238701990748348578

/-! ## A152806.P12087507737237087859

`A333524(A018157(n+1))`
-/

namespace A152806.P12087507737237087859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333524 (A018157 (n + 1)).toNat

end

end A152806.P12087507737237087859

/-!
# A152807: G.f.: limit of the ratio of the g.f.s of adjacent rows in triangle A152805.

The programs for A152807, there is no canonical definition to state claims against.
-/

/-! ## A152807.P6434271317420647902

`A071991(A238639(n+1))`
-/

namespace A152807.P6434271317420647902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071991 (A238639 (n + 1)).toNat

end

end A152807.P6434271317420647902

/-! ## A152807.P15835045192384581524

`A352130(∑[record[lcm(2, n)+3]]-2*n)`
-/

namespace A152807.P15835045192384581524
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n + 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352130 (∑ j ∈ Finset.range (n + 1), f1 j - 2 * n)

end

end A152807.P15835045192384581524

/-!
# A152808: Column 3 of triangle A152798; a(n) = A152798(n+3,3).

The programs for A152808, there is no canonical definition to state claims against.
-/

/-! ## A152808.P16402020287835298976

`A152798(C(n+3+1, 2)+3)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A152808.P16402020287835298976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152798 (Nat.choose (n + 3 + 1) 2 + 3)

end

end A152808.P16402020287835298976

/-! ## A152808.P5553402491912901594

`A152798(∑[n+3]+6)`
-/

namespace A152808.P5553402491912901594
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152798 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A152808.P5553402491912901594

/-! ## A152808.P1947572678093556683

`A100196(A367888(n)+A199876(n))`
-/

namespace A152808.P1947572678093556683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 (A367888 n + A199876 n).toNat

end

end A152808.P1947572678093556683

/-!
# A152809: Column 4 of triangle A152798; a(n) = A152798(n+4,4).

The programs for A152809, there is no canonical definition to state claims against.
-/

/-! ## A152809.P7849163383753569780

`A152798(C(n+4+1, 2)+4)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A152809.P7849163383753569780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152798 (Nat.choose (n + 4 + 1) 2 + 4)

end

end A152809.P7849163383753569780

/-! ## A152809.P8407121075846822170

`A081386(A151118(n))`
-/

namespace A152809.P8407121075846822170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081386 (A151118 n).toNat

end

end A152809.P8407121075846822170

/-!
# A152810: Let the binary expansion of n be n = Sum_{k} 2^{r_k}, let e(n) be the number of r_k's that are even, o(n) the number that are odd; sequence gives odd n such that e(n) > o(n) and e(n)-o(n) == 1 or 2 (mod 6).

The programs for A152810, the canonical program `A152810.P13934869835222671343` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152810 has offset 1).

The definition of A152810 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1012 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A152810.P6117325235536349234

`eq[A166304(n), A286421(2*(n+1))]`
-/

namespace A152810.P6117325235536349234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166304 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286421 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A152810.P6117325235536349234

namespace A152810

/-- `eq[A166304(n), A286421(2*(n+1))]` -/
def P6117325235536349234.Spec : Prop :=
  ∀ n, (P6117325235536349234.a n : ℤ) = A152810 (n + 1)

end A152810

/-! ## A152810.P4840258884438673844

`record[gcd(A000265(n+1), A286489(n+1))]`
-/

namespace A152810.P4840258884438673844
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000265 (n + 1)) (A286489 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A152810.P4840258884438673844

namespace A152810

/-- `record[gcd(A000265(n+1), A286489(n+1))]` -/
def P4840258884438673844.Spec : Prop :=
  ∀ n, (P4840258884438673844.a n : ℤ) = A152810 (n + 1)

end A152810

/-! ## A152810.P13591754269199943049

`eq[A001285(A059029(n)), A065359(n)]`
-/

namespace A152810.P13591754269199943049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 (A059029 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065359 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A152810.P13591754269199943049

namespace A152810

/-- `eq[A001285(A059029(n)), A065359(n)]` -/
def P13591754269199943049.Spec : Prop :=
  ∀ n, (P13591754269199943049.a n : ℤ) = A152810 (n + 1)

end A152810

/-! ## A152810.P5920517917702063394

`record[A000265(A008619(A039004(n+1)))]`
-/

namespace A152810.P5920517917702063394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A008619 (A039004 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A152810.P5920517917702063394

namespace A152810

/-- `record[A000265(A008619(A039004(n+1)))]` -/
def P5920517917702063394.Spec : Prop :=
  ∀ n, P5920517917702063394.a n = A152810 (n + 1)

end A152810

/-! ## A152810.P4963523484373191278

`eq[n+1, A110654(A109043(n)+A065359(n))]`
-/

namespace A152810.P4963523484373191278
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A109043 n + A065359 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A152810.P4963523484373191278

namespace A152810

/-- `eq[n+1, A110654(A109043(n)+A065359(n))]` -/
def P4963523484373191278.Spec : Prop :=
  ∀ n, (P4963523484373191278.a n : ℤ) = A152810 (n + 1)

end A152810

/-! ## A152810.P13934869835222671343

`eq[A059620(2*n+1)+A005536(2*n+1), A005536(2*n)]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A152810

/-- `eq[A059620(2*n+1)+A005536(2*n+1), A005536(2*n)]` -/
def P13934869835222671343.Spec : Prop :=
  ∀ n, (P13934869835222671343.a n : ℤ) = A152810 (n + 1)

theorem P13934869835222671343.correct : P13934869835222671343.Spec := by
  intro n
  simp only [A152810, Nat.add_sub_cancel]

end A152810

/-! ## A152810.P14740318564131912476

`record[gcd(A007310(n+1), A102568(n+1))]`
-/

namespace A152810.P14740318564131912476
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A007310 (n + 1)) (A102568 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A152810.P14740318564131912476

namespace A152810

/-- `record[gcd(A007310(n+1), A102568(n+1))]` -/
def P14740318564131912476.Spec : Prop :=
  ∀ n, (P14740318564131912476.a n : ℤ) = A152810 (n + 1)

end A152810

/-! ## A152810.P281850056763430905

`eq[A131732(A016777(n)), A286421(n+1)]`
-/

namespace A152810.P281850056763430905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131732 (A016777 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286421 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A152810.P281850056763430905

namespace A152810

/-- `eq[A131732(A016777(n)), A286421(n+1)]` -/
def P281850056763430905.Spec : Prop :=
  ∀ n, (P281850056763430905.a n : ℤ) = A152810 (n + 1)

end A152810

/-! ## A152810.P2925840918744436021

`eq[A115313(n+1)², A001285(n)²]`
-/

namespace A152810.P2925840918744436021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115313 (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A152810.P2925840918744436021

namespace A152810

/-- `eq[A115313(n+1)², A001285(n)²]` -/
def P2925840918744436021.Spec : Prop :=
  ∀ n, (P2925840918744436021.a n : ℤ) = A152810 (n + 1)

end A152810

/-! ## A152810.P10237983993687266755

`eq[A115313(n+1)², A127246(n)²]`
-/

namespace A152810.P10237983993687266755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115313 (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127246 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A152810.P10237983993687266755

namespace A152810

/-- `eq[A115313(n+1)², A127246(n)²]` -/
def P10237983993687266755.Spec : Prop :=
  ∀ n, (P10237983993687266755.a n : ℤ) = A152810 (n + 1)

end A152810

/-! ## A152810.P10327781768894014032

`eq[A115313(n+1)², A268727(n)²]`
-/

namespace A152810.P10327781768894014032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115313 (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268727 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A152810.P10327781768894014032

namespace A152810

/-- `eq[A115313(n+1)², A268727(n)²]` -/
def P10327781768894014032.Spec : Prop :=
  ∀ n, (P10327781768894014032.a n : ℤ) = A152810 (n + 1)

end A152810

/-!
# A152811: a(n) = 2*(n^2 + 2*n - 2).

The programs for A152811, the canonical program `A152811.P17181245366381739844` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152811 has offset 1).

The definition of A152811 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*((n+1)²+2*(n+1)-2)` (program `A152811.P17181245366381739844`, by `A152811.P17181245366381739844.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A152811.P12726553810009456284

`ogf((2+6x-4x^2)/(1-3x+3x^2-x^3))`
-/

namespace A152811.P12726553810009456284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 6, -4] [1, -3, 3, -1] n

end

end A152811.P12726553810009456284

namespace A152811

/-- `ogf((2+6x-4x^2)/(1-3x+3x^2-x^3))` -/
def P12726553810009456284.Spec : Prop :=
  ∀ n, P12726553810009456284.a n = A152811 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12726553810009456284.correct : P12726553810009456284.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152811, Nat.add_sub_cancel, A152811.P12726553810009456284.a, A152811.P17181245366381739844.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A152811

/-! ## A152811.P6443142209196853068

`2*(n+1)*(n+3)-4`
-/

namespace A152811.P6443142209196853068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) * (n + 3) : ℤ) - 4

end

end A152811.P6443142209196853068

namespace A152811

/-- `2*(n+1)*(n+3)-4` -/
def P6443142209196853068.Spec : Prop :=
  ∀ n, P6443142209196853068.a n = A152811 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P6443142209196853068.correct : P6443142209196853068.Spec := by
  intro n
  simp only [A152811, Nat.add_sub_cancel, A152811.P6443142209196853068.a, A152811.P17181245366381739844.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A152811

/-! ## A152811.P17181245366381739844

`2*((n+1)²+2*(n+1)-2)`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152811

/-- `2*((n+1)²+2*(n+1)-2)` -/
def P17181245366381739844.Spec : Prop :=
  ∀ n, P17181245366381739844.a n = A152811 (n + 1)

theorem P17181245366381739844.correct : P17181245366381739844.Spec := by
  intro n
  simp only [A152811, Nat.add_sub_cancel]

end A152811

/-! ## A152811.P6595193842985252123

`∑[4+a(n-1)]` with `a(0)=2, a(1)=10`
-/

namespace A152811.P6595193842985252123
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 10] fun n f1 =>
  4 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152811.P6595193842985252123

namespace A152811

/-- `∑[4+a(n-1)]` -/
def P6595193842985252123.Spec : Prop :=
  ∀ n, (P6595193842985252123.a n : ℤ) = A152811 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6595193842985252123.correct : P6595193842985252123.Spec := by
  sequence_tactic Tactics.keepers_merged [A152811] [A152811.P6595193842985252123.f1, A152811.P6595193842985252123.a, A152811.P17181245366381739844.a] []

end A152811

/-! ## A152811.P17953400373022837538

`record[2*((2-n)²-3)]`
-/

namespace A152811.P17953400373022837538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((2 - (n : ℤ)) ^ 2 - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A152811.P17953400373022837538

namespace A152811

/-- `record[2*((2-n)²-3)]` -/
def P17953400373022837538.Spec : Prop :=
  ∀ n, P17953400373022837538.a n = A152811 (n + 1)

end A152811

/-! ## A152811.P14573008383645414219

`∑[ogf((2+6x-4x^2)/(1-2x+x^2))]`
-/

namespace A152811.P14573008383645414219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 6, -4] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152811.P14573008383645414219

namespace A152811

/-- `∑[ogf((2+6x-4x^2)/(1-2x+x^2))]` -/
def P14573008383645414219.Spec : Prop :=
  ∀ n, P14573008383645414219.a n = A152811 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14573008383645414219.correct : P14573008383645414219.Spec := by
  sequence_tactic Tactics.keepers_merged [A152811] [A152811.P14573008383645414219.f1, A152811.P14573008383645414219.a, A152811.P17181245366381739844.a] []

end A152811

/-! ## A152811.P2125703874773717701

`∑[lcm(2, 2*n+3)]-4`
-/

namespace A152811.P2125703874773717701
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 4

end

end A152811.P2125703874773717701

namespace A152811

/-- `∑[lcm(2, 2*n+3)]-4` -/
def P2125703874773717701.Spec : Prop :=
  ∀ n, P2125703874773717701.a n = A152811 (n + 1)

end A152811

/-! ## A152811.P9163116328693928059

`∑[or(2, 4*(n+1))]-4`
-/

namespace A152811.P9163116328693928059
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 (4 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 4

end

end A152811.P9163116328693928059

namespace A152811

/-- `∑[or(2, 4*(n+1))]-4` -/
def P9163116328693928059.Spec : Prop :=
  ∀ n, P9163116328693928059.a n = A152811 (n + 1)

end A152811

/-! ## A152811.P7625665482489612542

`∑[xor(2, 4*(n+1))]-4`
-/

namespace A152811.P7625665482489612542
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (4 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 4

end

end A152811.P7625665482489612542

namespace A152811

/-- `∑[xor(2, 4*(n+1))]-4` -/
def P7625665482489612542.Spec : Prop :=
  ∀ n, P7625665482489612542.a n = A152811 (n + 1)

end A152811

/-! ## A152811.P8213706171905943605

`2*(5-(n²-a(n-1)))` with `a(0)=2`
-/

namespace A152811.P8213706171905943605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  2 * (5 - ((n ^ 2 : ℤ) - a (n - 1)))

end

end A152811.P8213706171905943605

namespace A152811

/-- `2*(5-(n²-a(n-1)))` -/
def P8213706171905943605.Spec : Prop :=
  ∀ n, P8213706171905943605.a n = A152811 (n + 1)

/-- Found by the tactic `induction_first_order`. -/
theorem P8213706171905943605.correct : P8213706171905943605.Spec := by
  intro n
  induction n with
  | zero => simp [A152811, A152811.P8213706171905943605.a, A152811.P17181245366381739844.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A152811, Nat.add_sub_cancel, A152811.P8213706171905943605.a, A152811.P17181245366381739844.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A152811

/-! ## A152811.P15418812469646463662

`xor(1, (2*n+1)*(n+3)+n)`
-/

namespace A152811.P15418812469646463662
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 ((2 * n + 1) * (n + 3) + n)

end

end A152811.P15418812469646463662

namespace A152811

/-- `xor(1, (2*n+1)*(n+3)+n)` -/
def P15418812469646463662.Spec : Prop :=
  ∀ n, (P15418812469646463662.a n : ℤ) = A152811 (n + 1)

end A152811

/-! ## A152811.P3688111934584627360

`∑{d}[-a(n-1), (n+2)²-#]` with `a(0)=5`
-/

namespace A152811.P3688111934584627360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, (((n + 2) ^ 2 : ℤ) - (d : ℤ))

end

end A152811.P3688111934584627360

namespace A152811

/-- `∑{d}[-a(n-1), (n+2)²-#]` -/
def P3688111934584627360.Spec : Prop :=
  ∀ n, P3688111934584627360.a n = A152811 (n + 1)

end A152811

/-! ## A152811.P13373785822197719190

`and((2*n+1)*(n+3)+n, -2)`
-/

namespace A152811.P13373785822197719190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((2 * n + 1) * (n + 3) + n : ℤ) (-2)

end

end A152811.P13373785822197719190

namespace A152811

/-- `and((2*n+1)*(n+3)+n, -2)` -/
def P13373785822197719190.Spec : Prop :=
  ∀ n, P13373785822197719190.a n = A152811 (n + 1)

end A152811

/-! ## A152811.P6754760116424356317

`Δ[(n+2)²+n²]+a(n-1)` with `a(0)=2`
-/

namespace A152811.P6754760116424356317
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ 2 + n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + a (n - 1)

end

end A152811.P6754760116424356317

namespace A152811

/-- `Δ[(n+2)²+n²]+a(n-1)` -/
def P6754760116424356317.Spec : Prop :=
  ∀ n, P6754760116424356317.a n = A152811 (n + 1)

/-- Found by the tactic `induction_first_order`. -/
theorem P6754760116424356317.correct : P6754760116424356317.Spec := by
  intro n
  induction n with
  | zero => simp [A152811, A152811.P6754760116424356317.f1, A152811.P6754760116424356317.a, A152811.P17181245366381739844.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A152811, Nat.add_sub_cancel, A152811.P6754760116424356317.f1, A152811.P6754760116424356317.a, A152811.P17181245366381739844.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A152811

/-! ## A152811.P2028999657122599241

`∑[2*(2%(2*n+1)+2*n+1)]`
-/

namespace A152811.P2028999657122599241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (2 % (2 * n + 1) + (2 * n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152811.P2028999657122599241

namespace A152811

/-- `∑[2*(2%(2*n+1)+2*n+1)]` -/
def P2028999657122599241.Spec : Prop :=
  ∀ n, (P2028999657122599241.a n : ℤ) = A152811 (n + 1)

end A152811

/-! ## A152811.P17785350896976795244

`A304164(n+1)%A164015(n)`
-/

namespace A152811.P17785350896976795244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A304164 (n + 1)) (A164015 n)

end

end A152811.P17785350896976795244

namespace A152811

/-- `A304164(n+1)%A164015(n)` -/
def P17785350896976795244.Spec : Prop :=
  ∀ n, P17785350896976795244.a n = A152811 (n + 1)

end A152811

/-! ## A152811.P7120536041032648349

`lcm(A010694(n), A028872(n+2))`
-/

namespace A152811.P7120536041032648349
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A010694 n) (A028872 (n + 2))

end

end A152811.P7120536041032648349

namespace A152811

/-- `lcm(A010694(n), A028872(n+2))` -/
def P7120536041032648349.Spec : Prop :=
  ∀ n, (P7120536041032648349.a n : ℤ) = A152811 (n + 1)

end A152811

/-! ## A152811.P1863047686517589244

`A108928(n+1)%A126587(n+1)`
-/

namespace A152811.P1863047686517589244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A108928 (n + 1)) (A126587 (n + 1))

end

end A152811.P1863047686517589244

namespace A152811

/-- `A108928(n+1)%A126587(n+1)` -/
def P1863047686517589244.Spec : Prop :=
  ∀ n, P1863047686517589244.a n = A152811 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1863047686517589244.correct : P1863047686517589244.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152811] [A152811.P1863047686517589244.a, A152811.P17181245366381739844.a] [A108928, A108928.P15662389116913581176.a, A126587, A126587.P3273504862915625129.a]

end A152811

/-! ## A152811.P9498368329044754802

`A005337(n+8)%A026054(n+3)`
-/

namespace A152811.P9498368329044754802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005337 (n + 8)) (A026054 (n + 3))

end

end A152811.P9498368329044754802

namespace A152811

/-- `A005337(n+8)%A026054(n+3)` -/
def P9498368329044754802.Spec : Prop :=
  ∀ n, P9498368329044754802.a n = A152811 (n + 1)

end A152811

/-! ## A152811.P9647672135182237597

`∑[record[A142954(n+1)]]`
-/

namespace A152811.P9647672135182237597
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142954 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152811.P9647672135182237597

namespace A152811

/-- `∑[record[A142954(n+1)]]` -/
def P9647672135182237597.Spec : Prop :=
  ∀ n, P9647672135182237597.a n = A152811 (n + 1)

end A152811

/-!
# A152812: Decimal expansion of log_18 (2).

The programs for A152812, there is no canonical definition to state claims against.
-/

/-! ## A152812.P7215703532780026387

`9-A154017(n)`
-/

namespace A152812.P7215703532780026387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A154017 n

end

end A152812.P7215703532780026387

/-!
# A152813: a(n) = 2*n^2 + 10*n + 3.

The programs for A152813, the canonical program `A152813.P6849465060171849523` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152813 has offset 0).

The definition of A152813 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*n²+10*n+3` (program `A152813.P6849465060171849523`, by `A152813.P6849465060171849523.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A152813.P11264931268487795320

`ogf((3+6x-5x^2)/(1-3x+3x^2-x^3))`
-/

namespace A152813.P11264931268487795320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 6, -5] [1, -3, 3, -1] n

end

end A152813.P11264931268487795320

namespace A152813

/-- `ogf((3+6x-5x^2)/(1-3x+3x^2-x^3))` -/
def P11264931268487795320.Spec : Prop :=
  ∀ n, P11264931268487795320.a n = A152813 n

/-- Found by the tactic `generating_function`. -/
theorem P11264931268487795320.correct : P11264931268487795320.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152813, Nat.add_sub_cancel, A152813.P11264931268487795320.a, A152813.P6849465060171849523.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A152813

/-! ## A152813.P6849465060171849523

`2*n²+10*n+3`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152813

/-- `2*n²+10*n+3` -/
def P6849465060171849523.Spec : Prop :=
  ∀ n, (P6849465060171849523.a n : ℤ) = A152813 n

theorem P6849465060171849523.correct : P6849465060171849523.Spec := by
  intro n
  simp only [A152813]

end A152813

/-! ## A152813.P1196122891913649540

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=3, a(1)=15, a(2)=31`
-/

namespace A152813.P1196122891913649540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 15, 31] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A152813.P1196122891913649540

namespace A152813

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P1196122891913649540.Spec : Prop :=
  ∀ n, P1196122891913649540.a n = A152813 n

/-- Found by the tactic `recursion_induction`. -/
theorem P1196122891913649540.correct : P1196122891913649540.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A152813, Nat.add_sub_cancel, A152813.P1196122891913649540.a, A152813.P6849465060171849523.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A152813, Nat.add_sub_cancel, A152813.P1196122891913649540.a, A152813.P6849465060171849523.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A152813

/-! ## A152813.P10030780989244001023

`4*C(n+3, 2)-9`
-/

namespace A152813.P10030780989244001023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * Nat.choose (n + 3) 2 : ℤ) - 9

end

end A152813.P10030780989244001023

namespace A152813

/-- `4*C(n+3, 2)-9` -/
def P10030780989244001023.Spec : Prop :=
  ∀ n, P10030780989244001023.a n = A152813 n

/-- Found by the tactic `unfold_references`. -/
theorem P10030780989244001023.correct : P10030780989244001023.Spec := by
  intro n
  simp only [A152813, Nat.add_sub_cancel, A152813.P10030780989244001023.a, A152813.P6849465060171849523.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A152813

/-! ## A152813.P9350616925539616418

`∑[4+a(n-1)]` with `a(0)=3, a(1)=12`
-/

namespace A152813.P9350616925539616418
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 12] fun n f1 =>
  4 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152813.P9350616925539616418

namespace A152813

/-- `∑[4+a(n-1)]` -/
def P9350616925539616418.Spec : Prop :=
  ∀ n, (P9350616925539616418.a n : ℤ) = A152813 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9350616925539616418.correct : P9350616925539616418.Spec := by
  sequence_tactic Tactics.keepers_merged [A152813] [A152813.P9350616925539616418.f1, A152813.P9350616925539616418.a, A152813.P6849465060171849523.a] []

end A152813

/-! ## A152813.P9253813092926618276

`or(3, 2*(5+n)*n)`
-/

namespace A152813.P9253813092926618276
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 (2 * (5 + n) * n)

end

end A152813.P9253813092926618276

namespace A152813

/-- `or(3, 2*(5+n)*n)` -/
def P9253813092926618276.Spec : Prop :=
  ∀ n, (P9253813092926618276.a n : ℤ) = A152813 n

end A152813

/-! ## A152813.P10300543893988691126

`xor(3, 2*n*(5+n))`
-/

namespace A152813.P10300543893988691126
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 (2 * (n * (5 + n)))

end

end A152813.P10300543893988691126

namespace A152813

/-- `xor(3, 2*n*(5+n))` -/
def P10300543893988691126.Spec : Prop :=
  ∀ n, (P10300543893988691126.a n : ℤ) = A152813 n

end A152813

/-! ## A152813.P11061650091094516435

`∑[ogf((3+6x-5x^2)/(1-2x+x^2))]`
-/

namespace A152813.P11061650091094516435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 6, -5] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152813.P11061650091094516435

namespace A152813

/-- `∑[ogf((3+6x-5x^2)/(1-2x+x^2))]` -/
def P11061650091094516435.Spec : Prop :=
  ∀ n, P11061650091094516435.a n = A152813 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11061650091094516435.correct : P11061650091094516435.Spec := by
  sequence_tactic Tactics.keepers_merged [A152813] [A152813.P11061650091094516435.f1, A152813.P11061650091094516435.a, A152813.P6849465060171849523.a] []

end A152813

/-! ## A152813.P15017446762869433482

`record[2*n*(n-5)+3]`
-/

namespace A152813.P15017446762869433482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n : ℤ) * ((n : ℤ) - 5)) + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A152813.P15017446762869433482

namespace A152813

/-- `record[2*n*(n-5)+3]` -/
def P15017446762869433482.Spec : Prop :=
  ∀ n, P15017446762869433482.a n = A152813 n

end A152813

/-! ## A152813.P12475383068271010932

`a(n-1)+4*(n+2)` with `a(0)=3`
-/

namespace A152813.P12475383068271010932
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  a (n - 1) + 4 * (n + 2)

end

end A152813.P12475383068271010932

namespace A152813

/-- `a(n-1)+4*(n+2)` -/
def P12475383068271010932.Spec : Prop :=
  ∀ n, (P12475383068271010932.a n : ℤ) = A152813 n

/-- Found by the tactic `induction_first_order`. -/
theorem P12475383068271010932.correct : P12475383068271010932.Spec := by
  intro n
  induction n with
  | zero => simp [A152813, A152813.P12475383068271010932.a, A152813.P6849465060171849523.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A152813, Nat.add_sub_cancel, A152813.P12475383068271010932.a, A152813.P6849465060171849523.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A152813

/-! ## A152813.P8277072068859127768

`a(n-1)+(n+3)²-(n+1)²` with `a(0)=3`
-/

namespace A152813.P8277072068859127768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  a (n - 1) + ((n + 3) ^ 2 : ℤ) - ((n + 1) ^ 2 : ℤ)

end

end A152813.P8277072068859127768

namespace A152813

/-- `a(n-1)+(n+3)²-(n+1)²` -/
def P8277072068859127768.Spec : Prop :=
  ∀ n, P8277072068859127768.a n = A152813 n

/-- Found by the tactic `induction_first_order`. -/
theorem P8277072068859127768.correct : P8277072068859127768.Spec := by
  intro n
  induction n with
  | zero => simp [A152813, A152813.P8277072068859127768.a, A152813.P6849465060171849523.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A152813, Nat.add_sub_cancel, A152813.P8277072068859127768.a, A152813.P6849465060171849523.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A152813

/-! ## A152813.P2617896846430936511

`∑[floor(4^(3/a(n-1))*a(n-1))]` with `a(0)=3`
-/

namespace A152813.P2617896846430936511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  ⌊(4 : ℝ) ^ (3 / (f1 (n - 1) : ℚ) : ℝ) * (f1 (n - 1) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152813.P2617896846430936511

namespace A152813

/-- `∑[floor(4^(3/a(n-1))*a(n-1))]` -/
def P2617896846430936511.Spec : Prop :=
  ∀ n, P2617896846430936511.a n = A152813 n

end A152813

/-! ## A152813.P1936519021601860138

`(A145923(n)-3)/2`
-/

namespace A152813.P1936519021601860138
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A145923 n - 3 : ℚ) / 2

end

end A152813.P1936519021601860138

namespace A152813

/-- `(A145923(n)-3)/2` -/
def P1936519021601860138.Spec : Prop :=
  ∀ n, P1936519021601860138.a n = (A152813 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1936519021601860138.correct : P1936519021601860138.Spec := by
  intro n
  simp only [A152813, Nat.add_sub_cancel, A152813.P1936519021601860138.a, A152813.P6849465060171849523.a, A145923, A145923.P7531917158050139915.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A152813

/-! ## A152813.P9120988214173906973

`A158544(n+1)%A160749(n)`
-/

namespace A152813.P9120988214173906973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A158544 (n + 1)) (A160749 n)

end

end A152813.P9120988214173906973

namespace A152813

/-- `A158544(n+1)%A160749(n)` -/
def P9120988214173906973.Spec : Prop :=
  ∀ n, P9120988214173906973.a n = A152813 n

end A152813

/-! ## A152813.P14956687375868274035

`A145923(n)%A181510(n+1)`
-/

namespace A152813.P14956687375868274035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A145923 n) (A181510 (n + 1))

end

end A152813.P14956687375868274035

namespace A152813

/-- `A145923(n)%A181510(n+1)` -/
def P14956687375868274035.Spec : Prop :=
  ∀ n, P14956687375868274035.a n = A152813 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14956687375868274035.correct : P14956687375868274035.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152813] [A152813.P14956687375868274035.a, A152813.P6849465060171849523.a] [A145923, A145923.P7531917158050139915.a, A181510, A181510.P12708566249263007351.a, A014209, A014209.P8391054817103649375.a]

end A152813

/-! ## A152813.P17563998743220693523

`A067726(n+1)%A228318(n+1)`
-/

namespace A152813.P17563998743220693523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A067726 (n + 1)) (A228318 (n + 1))

end

end A152813.P17563998743220693523

namespace A152813

/-- `A067726(n+1)%A228318(n+1)` -/
def P17563998743220693523.Spec : Prop :=
  ∀ n, P17563998743220693523.a n = A152813 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17563998743220693523.correct : P17563998743220693523.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152813] [A152813.P17563998743220693523.a, A152813.P6849465060171849523.a] [A067726, A067726.P5504740399403573179.a, A228318, A228318.P17680154182974769730.a]

end A152813

/-! ## A152813.P9354660364367130201

`A277108(n+1)%A154576(n+1)`
-/

namespace A152813.P9354660364367130201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A277108 (n + 1)) (A154576 (n + 1))

end

end A152813.P9354660364367130201

namespace A152813

/-- `A277108(n+1)%A154576(n+1)` -/
def P9354660364367130201.Spec : Prop :=
  ∀ n, P9354660364367130201.a n = A152813 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9354660364367130201.correct : P9354660364367130201.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152813] [A152813.P9354660364367130201.a, A152813.P6849465060171849523.a] [A154576, A154576.P17742162986823344533.a, A277108, A277108.P10625956043023315339.a]

end A152813

/-! ## A152813.P12009856566622574308

`A277385(n+1)%A181510(n+1)`
-/

namespace A152813.P12009856566622574308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A277385 (n + 1)) (A181510 (n + 1))

end

end A152813.P12009856566622574308

namespace A152813

/-- `A277385(n+1)%A181510(n+1)` -/
def P12009856566622574308.Spec : Prop :=
  ∀ n, P12009856566622574308.a n = A152813 n

end A152813

/-! ## A152813.P874089719653850520

`A372025(n+3)%A158447(n+1)`
-/

namespace A152813.P874089719653850520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A372025 (n + 3)) (A158447 (n + 1))

end

end A152813.P874089719653850520

namespace A152813

/-- `A372025(n+3)%A158447(n+1)` -/
def P874089719653850520.Spec : Prop :=
  ∀ n, P874089719653850520.a n = A152813 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P874089719653850520.correct : P874089719653850520.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152813] [A152813.P874089719653850520.a, A152813.P6849465060171849523.a] [A158447, A158447.P7721528758655696785.a, A372025, A372025.P14305613357520067878.a]

end A152813

/-! ## A152813.P10294534324894012627

`∩[2*n+1, (n+3)*2*n-5]`
-/

namespace A152813.P10294534324894012627
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 3) * (2 * n) : ℤ) - 5

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152813.P10294534324894012627

namespace A152813

/-- `∩[2*n+1, (n+3)*2*n-5]` -/
def P10294534324894012627.Spec : Prop :=
  ∀ n, (P10294534324894012627.a n : ℤ) = A152813 n

end A152813

/-!
# A152815: Triangle T(n,k), read by rows given by [1,0,-1,0,0,0,0,0,0,...] DELTA [0,1,-1,0,0,0,0,0,0,...] where DELTA is the operator defined in A084938.

The programs for A152815, the canonical program `A152815.P5824275937676664892` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152815 has offset 0).

The definition of A152815 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152815.P5824275937676664892

`T(n-1,k)+(1+(-1)^row(n))/2*T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152815

/-- `T(n-1,k)+(1+(-1)^row(n))/2*T(n-1,k-1)` -/
def P5824275937676664892.Spec : Prop :=
  ∀ n, P5824275937676664892.a n = (A152815 n : ℚ)

end A152815

/-! ## A152815.P10841453265518606914

`T(n-2,k)+T(n-2,k-1)` with `a(0)=1, a(1)=1`
-/

namespace A152815.P10841453265518606914
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triUp2 a n + SequenceMachineLib.triUp2Left a n

end

end A152815.P10841453265518606914

namespace A152815

/-- `T(n-2,k)+T(n-2,k-1)` -/
def P10841453265518606914.Spec : Prop :=
  ∀ n, (P10841453265518606914.a n : ℤ) = A152815 n

end A152815

/-! ## A152815.P1806330389386341098

`C(floor(row(n)/2), col(n))`
-/

namespace A152815.P1806330389386341098
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ⌊(SequenceMachineLib.triRow n : ℚ) / 2⌋.toNat (SequenceMachineLib.triCol n)

end

end A152815.P1806330389386341098

namespace A152815

/-- `C(floor(row(n)/2), col(n))` -/
def P1806330389386341098.Spec : Prop :=
  ∀ n, (P1806330389386341098.a n : ℤ) = A152815 n

end A152815

/-! ## A152815.P10440417122233982439

`1-floor(1-T(n-2,k)-T(n-2,k-1))` with `a(0)=1, a(1)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A152815.P10440417122233982439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  1 - (1 - SequenceMachineLib.triUp2 a n - SequenceMachineLib.triUp2Left a n)

end

end A152815.P10440417122233982439

namespace A152815

/-- `1-floor(1-T(n-2,k)-T(n-2,k-1))` -/
def P10440417122233982439.Spec : Prop :=
  ∀ n, P10440417122233982439.a n = A152815 n

end A152815

/-! ## A152815.P1163085333874533330

`C(ceil((row(n)-1)/2), col(n))`
-/

namespace A152815.P1163085333874533330
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ⌈((SequenceMachineLib.triRow n : ℤ) - 1 : ℚ) / 2⌉.toNat (SequenceMachineLib.triCol n)

end

end A152815.P1163085333874533330

namespace A152815

/-- `C(ceil((row(n)-1)/2), col(n))` -/
def P1163085333874533330.Spec : Prop :=
  ∀ n, (P1163085333874533330.a n : ℤ) = A152815 n

end A152815

/-! ## A152815.P8709377252890114743

`T(n-1,k)+(row(n)+1)%2*T(n-1,k-1)` with `a(0)=1`
-/

namespace A152815.P8709377252890114743
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (SequenceMachineLib.triRow n + 1) % 2 * SequenceMachineLib.triUpLeft a n

end

end A152815.P8709377252890114743

namespace A152815

/-- `T(n-1,k)+(row(n)+1)%2*T(n-1,k-1)` -/
def P8709377252890114743.Spec : Prop :=
  ∀ n, (P8709377252890114743.a n : ℤ) = A152815 n

end A152815

/-! ## A152815.P14121631872880265472

`gcd(2, row(n))*T(n-1,k-1)-(T(n-1,k-1)-T(n-1,k))` with `a(0)=1`
-/

namespace A152815.P14121631872880265472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Nat.gcd 2 (SequenceMachineLib.triRow n) : ℤ) * SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n)

end

end A152815.P14121631872880265472

namespace A152815

/-- `gcd(2, row(n))*T(n-1,k-1)-(T(n-1,k-1)-T(n-1,k))` -/
def P14121631872880265472.Spec : Prop :=
  ∀ n, P14121631872880265472.a n = A152815 n

end A152815

/-! ## A152815.P17296636573492142753

`C(∑[(1+T(n-1,k))*T(n-2,k)]-1, col(n))` with `a(0)=1, a(1)=0, a(2)=0, a(3)=1`
-/

namespace A152815.P17296636573492142753
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0, 1] fun n f1 =>
  (1 + SequenceMachineLib.triUp f1 n) * SequenceMachineLib.triUp2 f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1).toNat (SequenceMachineLib.triCol n)

end

end A152815.P17296636573492142753

namespace A152815

/-- `C(∑[(1+T(n-1,k))*T(n-2,k)]-1, col(n))` -/
def P17296636573492142753.Spec : Prop :=
  ∀ n, (P17296636573492142753.a n : ℤ) = A152815 n

end A152815

/-! ## A152815.P10593260720202483612

`(row(n)+1-2*col(n))*T(n-1,k-1)+(1-2*col(n))*T(n-1,k)` with `a(0)=1`
-/

namespace A152815.P10593260720202483612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((SequenceMachineLib.triRow n + 1 : ℤ) - (2 * SequenceMachineLib.triCol n : ℤ)) * SequenceMachineLib.triUpLeft a n + (1 - (2 * SequenceMachineLib.triCol n : ℤ)) * SequenceMachineLib.triUp a n

end

end A152815.P10593260720202483612

namespace A152815

/-- `(row(n)+1-2*col(n))*T(n-1,k-1)+(1-2*col(n))*T(n-1,k)` -/
def P10593260720202483612.Spec : Prop :=
  ∀ n, P10593260720202483612.a n = A152815 n

end A152815

/-! ## A152815.P1452334512148854598

`C(A004526(row(n)), col(n))`
-/

namespace A152815.P1452334512148854598
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A004526 (SequenceMachineLib.triRow n)).toNat (SequenceMachineLib.triCol n)

end

end A152815.P1452334512148854598

namespace A152815

/-- `C(A004526(row(n)), col(n))` -/
def P1452334512148854598.Spec : Prop :=
  ∀ n, (P1452334512148854598.a n : ℤ) = A152815 n

end A152815

/-! ## A152815.P5566439542825391343

`C(A004526(A003056(n)), A002262(n))`
-/

namespace A152815.P5566439542825391343
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A004526 (A003056 n).toNat).toNat (A002262 n).toNat

end

end A152815.P5566439542825391343

namespace A152815

/-- `C(A004526(A003056(n)), A002262(n))` -/
def P5566439542825391343.Spec : Prop :=
  ∀ n, (P5566439542825391343.a n : ℤ) = A152815 n

end A152815

/-! ## A152815.P15107209291170988268

`A103633(A116941(n)+A025581(n))`
-/

namespace A152815.P15107209291170988268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103633 (A116941 n + A025581 n).toNat

end

end A152815.P15107209291170988268

namespace A152815

/-- `A103633(A116941(n)+A025581(n))` -/
def P15107209291170988268.Spec : Prop :=
  ∀ n, P15107209291170988268.a n = A152815 n

end A152815

/-! ## A152815.P6704625000070243182

`A103633(A061579(n))`
-/

namespace A152815.P6704625000070243182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103633 (A061579 n).toNat

end

end A152815.P6704625000070243182

namespace A152815

/-- `A103633(A061579(n))` -/
def P6704625000070243182.Spec : Prop :=
  ∀ n, P6704625000070243182.a n = A152815 n

end A152815

/-! ## A152815.P13047357263214458494

`A204293(A056023(n+1)-A092543(n+1))`
-/

namespace A152815.P13047357263214458494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204293 (A056023 (n + 1) - A092543 (n + 1)).toNat

end

end A152815.P13047357263214458494

namespace A152815

/-- `A204293(A056023(n+1)-A092543(n+1))` -/
def P13047357263214458494.Spec : Prop :=
  ∀ n, P13047357263214458494.a n = A152815 n

end A152815

/-! ## A152815.P9442469195330479136

`A178112(A181940(n)+A057944(n))`
-/

namespace A152815.P9442469195330479136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178112 (A181940 n + A057944 n).toNat

end

end A152815.P9442469195330479136

namespace A152815

/-- `A178112(A181940(n)+A057944(n))` -/
def P9442469195330479136.Spec : Prop :=
  ∀ n, P9442469195330479136.a n = A152815 n

end A152815

/-!
# A152818: Array read by antidiagonals: A(n,k) = (k+1)^n*(n+k)!/n!.

The programs for A152818, the canonical program `A152818.P15456750233253594481` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152818 has offset 0).

The definition of A152818 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152818.P15456750233253594481

`(col(n)+1)^(row(n)-col(n))*col(n)!*C(row(n), col(n))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152818

/-- `(col(n)+1)^(row(n)-col(n))*col(n)!*C(row(n), col(n))` -/
def P15456750233253594481.Spec : Prop :=
  ∀ n, P15456750233253594481.a n = (A152818 n : ℚ)

end A152818

/-! ## A152818.P2518510121017821077

`(col(n)+1)^(row(n)-col(n))*(row(n)-col(n)+col(n))!/(row(n)-col(n))!`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A152818.P2518510121017821077
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n + 1 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) * (Nat.factorial ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + (SequenceMachineLib.triCol n : ℤ)).toNat : ℚ) / (Nat.factorial ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat : ℚ)

end

end A152818.P2518510121017821077

namespace A152818

/-- `(col(n)+1)^(row(n)-col(n))*(row(n)-col(n)+col(n))!/(row(n)-col(n))!` -/
def P2518510121017821077.Spec : Prop :=
  ∀ n, P2518510121017821077.a n = (A152818 n : ℚ)

end A152818

/-! ## A152818.P9120617652408108590

`(n-C(∑[char[∑[n]]], 2))!*A154372(n)`
-/

namespace A152818.P9120617652408108590
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ)).toNat : ℤ) * A154372 n

end

end A152818.P9120617652408108590

namespace A152818

/-- `(n-C(∑[char[∑[n]]], 2))!*A154372(n)` -/
def P9120617652408108590.Spec : Prop :=
  ∀ n, P9120617652408108590.a n = A152818 n

end A152818

/-! ## A152818.P12812321603079016799

`A008279(n)*A009998(n)`
-/

namespace A152818.P12812321603079016799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008279 n * A009998 n

end

end A152818.P12812321603079016799

namespace A152818

/-- `A008279(n)*A009998(n)` -/
def P12812321603079016799.Spec : Prop :=
  ∀ n, P12812321603079016799.a n = A152818 n

end A152818

/-! ## A152818.P7064749149993052388

`A154372(n)*A233543(n)`
-/

namespace A152818.P7064749149993052388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154372 n * A233543 n

end

end A152818.P7064749149993052388

namespace A152818

/-- `A154372(n)*A233543(n)` -/
def P7064749149993052388.Spec : Prop :=
  ∀ n, P7064749149993052388.a n = A152818 n

end A152818

/-! ## A152818.P13065595961683149709

`A199673(n+1)/∑[char[∑[n]]]`
-/

namespace A152818.P13065595961683149709
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A199673 (n + 1) : ℚ) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ)

end

end A152818.P13065595961683149709

namespace A152818

/-- `A199673(n+1)/∑[char[∑[n]]]` -/
def P13065595961683149709.Spec : Prop :=
  ∀ n, P13065595961683149709.a n = (A152818 n : ℚ)

end A152818

/-! ## A152818.P9731698074731127680

`1/A002024(n+1)*A199673(n+1)`
-/

namespace A152818.P9731698074731127680
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (A002024 (n + 1) : ℚ) * (A199673 (n + 1) : ℚ)

end

end A152818.P9731698074731127680

namespace A152818

/-- `1/A002024(n+1)*A199673(n+1)` -/
def P9731698074731127680.Spec : Prop :=
  ∀ n, P9731698074731127680.a n = (A152818 n : ℚ)

end A152818

/-! ## A152818.P606138673488802756

`A007318(n)*A299504(n)`
-/

namespace A152818.P606138673488802756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A299504 n

end

end A152818.P606138673488802756

namespace A152818

/-- `A007318(n)*A299504(n)` -/
def P606138673488802756.Spec : Prop :=
  ∀ n, P606138673488802756.a n = A152818 n

end A152818

/-! ## A152818.P5192562112636101921

`A154120(n)/(C(comp[∑[n]]-n, 2)-(n+1))!`
-/

namespace A152818.P5192562112636101921
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A154120 n : ℚ) / (Nat.factorial ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n + 1 : ℤ)).toNat : ℚ)

end

end A152818.P5192562112636101921

namespace A152818

/-- `A154120(n)/(C(comp[∑[n]]-n, 2)-(n+1))!` -/
def P5192562112636101921.Spec : Prop :=
  ∀ n, P5192562112636101921.a n = (A152818 n : ℚ)

end A152818

/-! ## A152818.P168915784456772894

`A154120(n)/A119502(n)`
-/

namespace A152818.P168915784456772894
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A154120 n : ℚ) / (A119502 n : ℚ)

end

end A152818.P168915784456772894

namespace A152818

/-- `A154120(n)/A119502(n)` -/
def P168915784456772894.Spec : Prop :=
  ∀ n, P168915784456772894.a n = (A152818 n : ℚ)

end A152818

/-!
# A152819: "Upper primes" (see A152754).

The programs for A152819, the canonical program `A152819.P3265448876497624130` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152819 has offset 1).

The definition of A152819 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 917 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A152819.P13520250364538292174

`p?[lt[A292371(n), A292372(n)]]`
-/

namespace A152819.P13520250364538292174
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292371 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292372 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A152819.P13520250364538292174

namespace A152819

/-- `p?[lt[A292371(n), A292372(n)]]` -/
def P13520250364538292174.Spec : Prop :=
  ∀ n, (P13520250364538292174.a n : ℤ) = A152819 (n + 1)

end A152819

/-! ## A152819.P3265448876497624130

`p?[A152754(n+1)]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A152819

/-- `p?[A152754(n+1)]` -/
def P3265448876497624130.Spec : Prop :=
  ∀ n, P3265448876497624130.a n = A152819 (n + 1)

theorem P3265448876497624130.correct : P3265448876497624130.Spec := by
  intro n
  simp only [A152819, Nat.add_sub_cancel]

end A152819

/-! ## A152819.P8047063681338961685

`p?[record[A152754(A329048(n))]]`
-/

namespace A152819.P8047063681338961685
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152754 (A329048 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A152819.P8047063681338961685

namespace A152819

/-- `p?[record[A152754(A329048(n))]]` -/
def P8047063681338961685.Spec : Prop :=
  ∀ n, P8047063681338961685.a n = A152819 (n + 1)

end A152819

/-! ## A152819.P8289023849184025031

`record[A020639(A152754(n+4))]`
-/

namespace A152819.P8289023849184025031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A152754 (n + 4)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A152819.P8289023849184025031

namespace A152819

/-- `record[A020639(A152754(n+4))]` -/
def P8289023849184025031.Spec : Prop :=
  ∀ n, P8289023849184025031.a n = A152819 (n + 1)

end A152819

/-! ## A152819.P6657883187591169822

`filter[A152754(n+1), A010051(#)]`
-/

namespace A152819.P6657883187591169822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152754 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A152819.P6657883187591169822

namespace A152819

/-- `filter[A152754(n+1), A010051(#)]` -/
def P6657883187591169822.Spec : Prop :=
  ∀ n, P6657883187591169822.a n = A152819 (n + 1)

end A152819

/-! ## A152819.P16255475236237186575

`filter[A152754(n+1), A323153(#)]`
-/

namespace A152819.P16255475236237186575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152754 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A152819.P16255475236237186575

namespace A152819

/-- `filter[A152754(n+1), A323153(#)]` -/
def P16255475236237186575.Spec : Prop :=
  ∀ n, P16255475236237186575.a n = A152819 (n + 1)

end A152819

/-! ## A152819.P7767878905338901914

`∩[A000040(n+1), A152754(n+1)]`
-/

namespace A152819.P7767878905338901914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152754 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152819.P7767878905338901914

namespace A152819

/-- `∩[A000040(n+1), A152754(n+1)]` -/
def P7767878905338901914.Spec : Prop :=
  ∀ n, (P7767878905338901914.a n : ℤ) = A152819 (n + 1)

end A152819

/-! ## A152819.P11067809652460373011

`∩[A008578(n+1), A152754(n+1)]`
-/

namespace A152819.P11067809652460373011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152754 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152819.P11067809652460373011

namespace A152819

/-- `∩[A008578(n+1), A152754(n+1)]` -/
def P11067809652460373011.Spec : Prop :=
  ∀ n, (P11067809652460373011.a n : ℤ) = A152819 (n + 1)

end A152819

/-! ## A152819.P4254510583743605284

`∩[A045319(n+1), A152754(n+1)]`
-/

namespace A152819.P4254510583743605284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152754 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152819.P4254510583743605284

namespace A152819

/-- `∩[A045319(n+1), A152754(n+1)]` -/
def P4254510583743605284.Spec : Prop :=
  ∀ n, (P4254510583743605284.a n : ℤ) = A152819 (n + 1)

end A152819

/-! ## A152819.P11793317093045787907

`∩[A045344(n+1), A152754(n+1)]`
-/

namespace A152819.P11793317093045787907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152754 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152819.P11793317093045787907

namespace A152819

/-- `∩[A045344(n+1), A152754(n+1)]` -/
def P11793317093045787907.Spec : Prop :=
  ∀ n, (P11793317093045787907.a n : ℤ) = A152819 (n + 1)

end A152819

/-! ## A152819.P2818565923799555237

`∩[A046022(n+1), A152754(n+1)]`
-/

namespace A152819.P2818565923799555237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152754 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152819.P2818565923799555237

namespace A152819

/-- `∩[A046022(n+1), A152754(n+1)]` -/
def P2818565923799555237.Spec : Prop :=
  ∀ n, (P2818565923799555237.a n : ℤ) = A152819 (n + 1)

end A152819

/-! ## A152819.P16912172642674288683

`∩[A051948(n+1), A152754(n+1)]`
-/

namespace A152819.P16912172642674288683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152754 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152819.P16912172642674288683

namespace A152819

/-- `∩[A051948(n+1), A152754(n+1)]` -/
def P16912172642674288683.Spec : Prop :=
  ∀ n, (P16912172642674288683.a n : ℤ) = A152819 (n + 1)

end A152819

/-! ## A152819.P8371366585372910922

`∩[A053813(n+1), A152754(n+1)]`
-/

namespace A152819.P8371366585372910922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152754 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152819.P8371366585372910922

namespace A152819

/-- `∩[A053813(n+1), A152754(n+1)]` -/
def P8371366585372910922.Spec : Prop :=
  ∀ n, (P8371366585372910922.a n : ℤ) = A152819 (n + 1)

end A152819

/-! ## A152819.P16370512225807440437

`∩[A116974(n+1), A152754(n+1)]`
-/

namespace A152819.P16370512225807440437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152754 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152819.P16370512225807440437

namespace A152819

/-- `∩[A116974(n+1), A152754(n+1)]` -/
def P16370512225807440437.Spec : Prop :=
  ∀ n, (P16370512225807440437.a n : ℤ) = A152819 (n + 1)

end A152819

/-! ## A152819.P7578668734847734887

`∩[A138837(n+1), A152754(n+1)]`
-/

namespace A152819.P7578668734847734887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138837 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152754 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152819.P7578668734847734887

namespace A152819

/-- `∩[A138837(n+1), A152754(n+1)]` -/
def P7578668734847734887.Spec : Prop :=
  ∀ n, (P7578668734847734887.a n : ℤ) = A152819 (n + 1)

end A152819

/-! ## A152819.P15663147393107706156

`∩[A152754(n+1), A158611(n+1)]`
-/

namespace A152819.P15663147393107706156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152754 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152819.P15663147393107706156

namespace A152819

/-- `∩[A152754(n+1), A158611(n+1)]` -/
def P15663147393107706156.Spec : Prop :=
  ∀ n, (P15663147393107706156.a n : ℤ) = A152819 (n + 1)

end A152819

/-! ## A152819.P3838013785149630485

`∩[A152754(n+1), A175787(n+1)]`
-/

namespace A152819.P3838013785149630485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152754 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175787 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152819.P3838013785149630485

namespace A152819

/-- `∩[A152754(n+1), A175787(n+1)]` -/
def P3838013785149630485.Spec : Prop :=
  ∀ n, (P3838013785149630485.a n : ℤ) = A152819 (n + 1)

end A152819

/-! ## A152819.P16131654450198533935

`∩[A152754(n+1), A182986(n+1)]`
-/

namespace A152819.P16131654450198533935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152754 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152819.P16131654450198533935

namespace A152819

/-- `∩[A152754(n+1), A182986(n+1)]` -/
def P16131654450198533935.Spec : Prop :=
  ∀ n, (P16131654450198533935.a n : ℤ) = A152819 (n + 1)

end A152819

/-! ## A152819.P4130339154653853717

`∩[A207039(n+1), A152754(n+1)]`
-/

namespace A152819.P4130339154653853717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207039 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152754 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152819.P4130339154653853717

namespace A152819

/-- `∩[A207039(n+1), A152754(n+1)]` -/
def P4130339154653853717.Spec : Prop :=
  ∀ n, (P4130339154653853717.a n : ℤ) = A152819 (n + 1)

end A152819

/-! ## A152819.P12090880709503657395

`∩[A152754(n+1), A284696(n+1)]`
-/

namespace A152819.P12090880709503657395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152754 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284696 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152819.P12090880709503657395

namespace A152819

/-- `∩[A152754(n+1), A284696(n+1)]` -/
def P12090880709503657395.Spec : Prop :=
  ∀ n, (P12090880709503657395.a n : ℤ) = A152819 (n + 1)

end A152819

/-!
# A152820: Non-upper primes (see A152754).

The programs for A152820, the canonical program `A152820.P7903336391829346001` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152820 has offset 1).

The definition of A152820 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 983 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A152820.P3264705528409976711

`p?[lt[A292372(n), A292371(n)+1]]`
-/

namespace A152820.P3264705528409976711
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292372 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292371 n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A152820.P3264705528409976711

namespace A152820

/-- `p?[lt[A292372(n), A292371(n)+1]]` -/
def P3264705528409976711.Spec : Prop :=
  ∀ n, (P3264705528409976711.a n : ℤ) = A152820 (n + 1)

end A152820

/-! ## A152820.P7903336391829346001

`p?[comp[A152754(n+1)]]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A152820

/-- `p?[comp[A152754(n+1)]]` -/
def P7903336391829346001.Spec : Prop :=
  ∀ n, (P7903336391829346001.a n : ℤ) = A152820 (n + 1)

theorem P7903336391829346001.correct : P7903336391829346001.Spec := by
  intro n
  simp only [A152820, Nat.add_sub_cancel]

end A152820

/-! ## A152820.P9504950700408764118

`record[p?[n%A057300(n+1)+1]]`
-/

namespace A152820.P9504950700408764118
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A057300 (n + 1)) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A152820.P9504950700408764118

namespace A152820

/-- `record[p?[n%A057300(n+1)+1]]` -/
def P9504950700408764118.Spec : Prop :=
  ∀ n, P9504950700408764118.a n = A152820 (n + 1)

end A152820

/-! ## A152820.P4187566139471022878

`p?[comp[A152819(n+1)]]`
-/

namespace A152820.P4187566139471022878
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152819 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A152820.P4187566139471022878

namespace A152820

/-- `p?[comp[A152819(n+1)]]` -/
def P4187566139471022878.Spec : Prop :=
  ∀ n, (P4187566139471022878.a n : ℤ) = A152820 (n + 1)

end A152820

/-! ## A152820.P14043777998017875393

`p?[lt[A059906(n), A059905(n)+1]]`
-/

namespace A152820.P14043777998017875393
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059906 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059905 n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A152820.P14043777998017875393

namespace A152820

/-- `p?[lt[A059906(n), A059905(n)+1]]` -/
def P14043777998017875393.Spec : Prop :=
  ∀ n, (P14043777998017875393.a n : ℤ) = A152820 (n + 1)

end A152820

/-!
# A152821: Decimal expansion of log_20 (2).

The programs for A152821, there is no canonical definition to state claims against.
-/

/-! ## A152821.P13380868875203217666

`9-A154170(n)`
-/

namespace A152821.P13380868875203217666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A154170 n

end

end A152821.P13380868875203217666

/-!
# A152822: Periodic sequence [1,1,0,1] of length 4.

The programs for A152822, the canonical program `A152822.P16322060659010648271` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152822 has offset 0).

The definition of A152822 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152822.P16322060659010648271

`A166486(2+n)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A152822

/-- `A166486(2+n)` -/
def P16322060659010648271.Spec : Prop :=
  ∀ n, P16322060659010648271.a n = A152822 n

theorem P16322060659010648271.correct : P16322060659010648271.Spec := by
  intro n
  simp only [A152822]

end A152822

/-! ## A152822.P3329247636496684992

`ceil(cot(gcd(4, n)))`
-/

namespace A152822.P3329247636496684992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cot (Nat.gcd 4 n : ℝ)⌉

end

end A152822.P3329247636496684992

namespace A152822

/-- `ceil(cot(gcd(4, n)))` -/
def P3329247636496684992.Spec : Prop :=
  ∀ n, P3329247636496684992.a n = A152822 n

end A152822

/-!
# A152823: Largest divisor < n of n^2 + 1, a(1) = 1.

The programs for A152823, there is no canonical definition to state claims against.
-/

/-! ## A152823.P10113210725414320576

`(1+(n+1)²)/A259036(n+1)`
-/

namespace A152823.P10113210725414320576
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + (n + 1) ^ 2 : ℚ) / (A259036 (n + 1) : ℚ)

end

end A152823.P10113210725414320576

/-! ## A152823.P8904288405083020274

`A259036(n+1)-A285122(n+1)`
-/

namespace A152823.P8904288405083020274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259036 (n + 1) - A285122 (n + 1)

end

end A152823.P8904288405083020274

/-! ## A152823.P3674522739936058427

`floor(A007491(n+1)/A259036(n+1))`
-/

namespace A152823.P3674522739936058427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A007491 (n + 1) : ℚ) / (A259036 (n + 1) : ℚ)⌋

end

end A152823.P3674522739936058427

/-! ## A152823.P10570873488672361487

`1/A259036(n+1)*A002522(n+1)`
-/

namespace A152823.P10570873488672361487
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (A259036 (n + 1) : ℚ) * (A002522 (n + 1) : ℚ)

end

end A152823.P10570873488672361487

/-! ## A152823.P12798211167899647142

`A001281(A005893(n+1)/A259036(n+1))`
-/

namespace A152823.P12798211167899647142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (SequenceMachineLib.roundAway ((A005893 (n + 1) : ℚ) / (A259036 (n + 1) : ℚ))).toNat

end

end A152823.P12798211167899647142

/-! ## A152823.P6210950317349311789

`A004526(A005893(n+1)/A259036(n+1))`
-/

namespace A152823.P6210950317349311789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (SequenceMachineLib.roundAway ((A005893 (n + 1) : ℚ) / (A259036 (n + 1) : ℚ))).toNat

end

end A152823.P6210950317349311789

/-! ## A152823.P4045558108589969337

`A033676((n+1)²+1)`
-/

namespace A152823.P4045558108589969337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 ((n + 1) ^ 2 + 1)

end

end A152823.P4045558108589969337

/-! ## A152823.P14666079758472078850

`A060775((n+1)²+1)`
-/

namespace A152823.P14666079758472078850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060775 ((n + 1) ^ 2 + 1)

end

end A152823.P14666079758472078850

/-! ## A152823.P16843469270211988363

`A162348(A058331(n+1))`
-/

namespace A152823.P16843469270211988363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162348 (A058331 (n + 1)).toNat

end

end A152823.P16843469270211988363

/-! ## A152823.P16375758624434430307

`A207375(A130883(n+1))`
-/

namespace A152823.P16375758624434430307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207375 (A130883 (n + 1)).toNat

end

end A152823.P16375758624434430307

/-!
# A152827: Partial products of PartitionsQ numbers (A000009).

The programs for A152827, there is no canonical definition to state claims against.
-/

/-! ## A152827.P13450241281418902706

`∏[A000009(n)]`
-/

namespace A152827.P13450241281418902706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A152827.P13450241281418902706

/-! ## A152827.P6386357324704419015

`∏[abs(A081360(n))]`
-/

namespace A152827.P6386357324704419015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A081360 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A152827.P6386357324704419015

/-! ## A152827.P15245438389754245995

`∏[sqrt(A304990(n))]`
-/

namespace A152827.P15245438389754245995
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A304990 n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A152827.P15245438389754245995

/-! ## A152827.P3136257235335599747

`∏[A054242(∑[n])]`
-/

namespace A152827.P3136257235335599747
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054242 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A152827.P3136257235335599747

/-! ## A152827.P4091093035641014438

`∏[∑[A087897(n)]]`
-/

namespace A152827.P4091093035641014438
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087897 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A152827.P4091093035641014438

/-! ## A152827.P17869549931157026088

`∏[A201377(∑[n])]`
-/

namespace A152827.P17869549931157026088
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201377 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A152827.P17869549931157026088

/-! ## A152827.P5355079994463839847

`∏[A264405(∑[n])]`
-/

namespace A152827.P5355079994463839847
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264405 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A152827.P5355079994463839847

/-! ## A152827.P14160000714509977424

`∏[A284593(∑[n])]`
-/

namespace A152827.P14160000714509977424
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284593 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A152827.P14160000714509977424

/-! ## A152827.P7803601908118881317

`∏[A339737(∑[n])]`
-/

namespace A152827.P7803601908118881317
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339737 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A152827.P7803601908118881317

/-! ## A152827.P3649803154630888947

`∏[A360634(∑[n])]`
-/

namespace A152827.P3649803154630888947
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360634 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A152827.P3649803154630888947

/-!
# A152828: Triangle read by rows, A007318 rows repeated three times.

The programs for A152828, the canonical program `A152828.P13098976355138047840` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152828 has offset 0).

The definition of A152828 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7515 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A152828.P13098976355138047840

`A152830(lt[n, A056011(1+n)])`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A152828

/-- `A152830(lt[n, A056011(1+n)])` -/
def P13098976355138047840.Spec : Prop :=
  ∀ n, P13098976355138047840.a n = A152828 n

theorem P13098976355138047840.correct : P13098976355138047840.Spec := by
  intro n
  simp only [A152828]

end A152828

/-! ## A152828.P15510056193296522906

`A152830(lt[0, A057270(1+n)])`
-/

namespace A152828.P15510056193296522906
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057270 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152830 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A152828.P15510056193296522906

namespace A152828

/-- `A152830(lt[0, A057270(1+n)])` -/
def P15510056193296522906.Spec : Prop :=
  ∀ n, P15510056193296522906.a n = A152828 n

end A152828

/-! ## A152828.P11928467233382732549

`A152831(lt[A220313(n+1), A220369(n+2)])`
-/

namespace A152828.P11928467233382732549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220313 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220369 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152831 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A152828.P11928467233382732549

namespace A152828

/-- `A152831(lt[A220313(n+1), A220369(n+2)])` -/
def P11928467233382732549.Spec : Prop :=
  ∀ n, P11928467233382732549.a n = A152828 n

end A152828

/-! ## A152828.P15764187925813700329

`A115573(A168286(n+1)+A115572(n+1))`
-/

namespace A152828.P15764187925813700329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115573 (A168286 (n + 1) + A115572 (n + 1)).toNat

end

end A152828.P15764187925813700329

namespace A152828

/-- `A115573(A168286(n+1)+A115572(n+1))` -/
def P15764187925813700329.Spec : Prop :=
  ∀ n, P15764187925813700329.a n = A152828 n

end A152828

/-! ## A152828.P1165285549953003410

`A115573(A109795(n+1))`
-/

namespace A152828.P1165285549953003410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115573 (A109795 (n + 1)).toNat

end

end A152828.P1165285549953003410

namespace A152828

/-- `A115573(A109795(n+1))` -/
def P1165285549953003410.Spec : Prop :=
  ∀ n, P1165285549953003410.a n = A152828 n

end A152828

/-!
# A152829: Numbers k whose squares can be written in exactly one way as a sum of three squares: k^2 = a^2 + b^2 + c^2 with 1 <= a <= b <= c.

The programs for A152829, the canonical program `A152829.P6683998897142674797` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152829 has offset 1).

The definition of A152829 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152829.P6683998897142674797

`ogf((3+6x+7x^2+6x^3+x^4)/(1-2x^3))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152829

/-- `ogf((3+6x+7x^2+6x^3+x^4)/(1-2x^3))` -/
def P6683998897142674797.Spec : Prop :=
  ∀ n, P6683998897142674797.a n = A152829 (n + 1)

theorem P6683998897142674797.correct : P6683998897142674797.Spec := by
  intro n
  simp only [A152829, Nat.add_sub_cancel]

end A152829

/-! ## A152829.P1632755838612136929

`2*a(n-3)` with `a(0)=3, a(1)=6, a(2)=7, a(3)=12, a(4)=13`
-/

namespace A152829.P1632755838612136929
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 6, 7, 12, 13] fun n a =>
  2 * a (n - 3)

end

end A152829.P1632755838612136929

namespace A152829

/-- `2*a(n-3)` -/
def P1632755838612136929.Spec : Prop :=
  ∀ n, (P1632755838612136929.a n : ℤ) = A152829 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1632755838612136929.correct : P1632755838612136929.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152829, Nat.add_sub_cancel, A152829.P1632755838612136929.a, A152829.P6683998897142674797.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A152829

/-! ## A152829.P5785389157490156823

`a(n-3)+a(n-3)` with `a(0)=3, a(1)=6, a(2)=7, a(3)=12, a(4)=13`
-/

namespace A152829.P5785389157490156823
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 6, 7, 12, 13] fun n a =>
  a (n - 3) + a (n - 3)

end

end A152829.P5785389157490156823

namespace A152829

/-- `a(n-3)+a(n-3)` -/
def P5785389157490156823.Spec : Prop :=
  ∀ n, (P5785389157490156823.a n : ℤ) = A152829 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5785389157490156823.correct : P5785389157490156823.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152829, Nat.add_sub_cancel, A152829.P5785389157490156823.a, A152829.P6683998897142674797.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A152829

/-! ## A152829.P10336843519876668185

`record[or(A130128(n+1), A173786(n))]`
-/

namespace A152829.P10336843519876668185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A130128 (n + 1)) (A173786 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A152829.P10336843519876668185

namespace A152829

/-- `record[or(A130128(n+1), A173786(n))]` -/
def P10336843519876668185.Spec : Prop :=
  ∀ n, P10336843519876668185.a n = A152829 (n + 1)

end A152829

/-! ## A152829.P18130400384175759358

`A320674(n+1)+A300724(A320674(n+1))`
-/

namespace A152829.P18130400384175759358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320674 (n + 1) + A300724 (A320674 (n + 1)).toNat

end

end A152829.P18130400384175759358

namespace A152829

/-- `A320674(n+1)+A300724(A320674(n+1))` -/
def P18130400384175759358.Spec : Prop :=
  ∀ n, P18130400384175759358.a n = A152829 (n + 1)

end A152829

/-!
# A152830: Triangle read by rows, A007318 rows repeated four times .

The programs for A152830, the canonical program `A152830.P15574207938550705769` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152830 has offset 0).

The definition of A152830 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A152830.P13857000158558779062

`A051159(n-(row(n)-col(n)))`
-/

namespace A152830.P13857000158558779062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051159 ((n : ℤ) - ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))).toNat

end

end A152830.P13857000158558779062

namespace A152830

/-- `A051159(n-(row(n)-col(n)))` -/
def P13857000158558779062.Spec : Prop :=
  ∀ n, P13857000158558779062.a n = A152830 n

end A152830

/-! ## A152830.P5377309150228937654

`A046854(A379777(n))`
-/

namespace A152830.P5377309150228937654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046854 (A379777 n).toNat

end

end A152830.P5377309150228937654

namespace A152830

/-- `A046854(A379777(n))` -/
def P5377309150228937654.Spec : Prop :=
  ∀ n, P5377309150228937654.a n = A152830 n

end A152830

/-! ## A152830.P15574207938550705769

`A119963(n-A025581(n))`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A152830

/-- `A119963(n-A025581(n))` -/
def P15574207938550705769.Spec : Prop :=
  ∀ n, P15574207938550705769.a n = A152830 n

theorem P15574207938550705769.correct : P15574207938550705769.Spec := by
  intro n
  simp only [A152830]

end A152830

/-! ## A152830.P4575766771817694345

`A211226(n-A025581(n))`
-/

namespace A152830.P4575766771817694345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211226 ((n : ℤ) - A025581 n).toNat

end

end A152830.P4575766771817694345

namespace A152830

/-- `A211226(n-A025581(n))` -/
def P4575766771817694345.Spec : Prop :=
  ∀ n, P4575766771817694345.a n = A152830 n

end A152830

/-! ## A152830.P14987955815044816726

`A119963(n+1+col(n))`
-/

namespace A152830.P14987955815044816726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119963 (n + 1 + SequenceMachineLib.triCol n)

end

end A152830.P14987955815044816726

namespace A152830

/-- `A119963(n+1+col(n))` -/
def P14987955815044816726.Spec : Prop :=
  ∀ n, P14987955815044816726.a n = A152830 n

end A152830

/-! ## A152830.P1904929503883752318

`A152846(A128217(n+1))`
-/

namespace A152830.P1904929503883752318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152846 (A128217 (n + 1)).toNat

end

end A152830.P1904929503883752318

namespace A152830

/-- `A152846(A128217(n+1))` -/
def P1904929503883752318.Spec : Prop :=
  ∀ n, P1904929503883752318.a n = A152830 n

end A152830

/-!
# A152831: Triangle read by rows, A007318 repeated five times .

The programs for A152831, there is no canonical definition to state claims against.
-/

/-! ## A152831.P5420135948472334913

`A152848(A167384(n)+1)`
-/

namespace A152831.P5420135948472334913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152848 (A167384 n + 1).toNat

end

end A152831.P5420135948472334913

/-! ## A152831.P13200427808895240401

`A152848(A167384(1+n))`
-/

namespace A152831.P13200427808895240401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152848 (A167384 (1 + n)).toNat

end

end A152831.P13200427808895240401

/-! ## A152831.P18156566545247552489

`A152844(lt[A324384(3*(n+1)), A360007(n+4)])`
-/

namespace A152831.P18156566545247552489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324384 (3 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360007 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152844 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A152831.P18156566545247552489

/-! ## A152831.P13190471632695665270

`A152846(lt[A112952(n+4), A024816(n+1)])`
-/

namespace A152831.P13190471632695665270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112952 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024816 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152846 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A152831.P13190471632695665270

/-! ## A152831.P10906476370386898384

`A152845(lt[A303555(n+1), A355392(n+1)])`
-/

namespace A152831.P10906476370386898384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303555 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355392 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152845 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A152831.P10906476370386898384

/-!
# A152832: a(0) = -2; a(n) = n - a(n-1) for n > 0.

The programs for A152832, the canonical program `A152832.P6966607338528358032` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152832 has offset 0).

The definition of A152832 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n-a(n-1)` (program `A152832.P6966607338528358032`, by `A152832.P6966607338528358032.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A152832.P6966607338528358032

`n-a(n-1)` with `a(0)=-2`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152832

/-- `n-a(n-1)` -/
def P6966607338528358032.Spec : Prop :=
  ∀ n, P6966607338528358032.a n = A152832 n

theorem P6966607338528358032.correct : P6966607338528358032.Spec := by
  intro n
  simp only [A152832]

end A152832

/-! ## A152832.P10454743083545970065

`ogf((-2+5x-2x^2)/(1-x-x^2+x^3))`
-/

namespace A152832.P10454743083545970065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-2, 5, -2] [1, -1, -1, 1] n

end

end A152832.P10454743083545970065

namespace A152832

/-- `ogf((-2+5x-2x^2)/(1-x-x^2+x^3))` -/
def P10454743083545970065.Spec : Prop :=
  ∀ n, P10454743083545970065.a n = A152832 n

/-- Found by the tactic `generating_function`. -/
theorem P10454743083545970065.correct : P10454743083545970065.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152832, Nat.add_sub_cancel, A152832.P10454743083545970065.a, A152832.P6966607338528358032.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A152832

/-! ## A152832.P141750766507467925

`(n+1)/2-(9*(-1)^n+1)/4`
-/

namespace A152832.P141750766507467925
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 2 - (9 * (-1) ^ n + 1 : ℚ) / 4

end

end A152832.P141750766507467925

namespace A152832

/-- `(n+1)/2-(9*(-1)^n+1)/4` -/
def P141750766507467925.Spec : Prop :=
  ∀ n, P141750766507467925.a n = (A152832 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P141750766507467925.correct : P141750766507467925.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A152832, Nat.add_sub_cancel, A152832.P141750766507467925.a, A152832.P6966607338528358032.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A152832, Nat.add_sub_cancel, A152832.P141750766507467925.a, A152832.P6966607338528358032.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A152832

/-! ## A152832.P5203704758908353605

`ceil(tan(gcd(2, n))+n/2)`
-/

namespace A152832.P5203704758908353605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.tan (Nat.gcd 2 n : ℝ) + ((n : ℚ) / 2 : ℝ)⌉

end

end A152832.P5203704758908353605

namespace A152832

/-- `ceil(tan(gcd(2, n))+n/2)` -/
def P5203704758908353605.Spec : Prop :=
  ∀ n, P5203704758908353605.a n = A152832 n

end A152832

/-! ## A152832.P7091298368663911675

`∑[ogf((2-5x+2x^2)/(-1+x^2))]`
-/

namespace A152832.P7091298368663911675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-2, 5, -2] [1, 0, -1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152832.P7091298368663911675

namespace A152832

/-- `∑[ogf((2-5x+2x^2)/(-1+x^2))]` -/
def P7091298368663911675.Spec : Prop :=
  ∀ n, P7091298368663911675.a n = A152832 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7091298368663911675.correct : P7091298368663911675.Spec := by
  sequence_tactic Tactics.keepers_merged [A152832] [A152832.P7091298368663911675.f1, A152832.P7091298368663911675.a, A152832.P6966607338528358032.a] []

end A152832

/-! ## A152832.P11647585356276708608

`floor(4*and(1, n)+(n-3)/2)`
-/

namespace A152832.P11647585356276708608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(4 * Nat.land 1 n : ℚ) + ((n : ℤ) - 3 : ℚ) / 2⌋

end

end A152832.P11647585356276708608

namespace A152832

/-- `floor(4*and(1, n)+(n-3)/2)` -/
def P11647585356276708608.Spec : Prop :=
  ∀ n, P11647585356276708608.a n = A152832 n

end A152832

/-! ## A152832.P5478933948296107315

`A194522(A063289(n+3))`
-/

namespace A152832.P5478933948296107315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194522 (A063289 (n + 3)).toNat

end

end A152832.P5478933948296107315

namespace A152832

/-- `A194522(A063289(n+3))` -/
def P5478933948296107315.Spec : Prop :=
  ∀ n, P5478933948296107315.a n = A152832 n

end A152832

/-! ## A152832.P915290955077598984

`A194518(A090771(n+1))`
-/

namespace A152832.P915290955077598984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194518 (A090771 (n + 1)).toNat

end

end A152832.P915290955077598984

namespace A152832

/-- `A194518(A090771(n+1))` -/
def P915290955077598984.Spec : Prop :=
  ∀ n, P915290955077598984.a n = A152832 n

end A152832

/-! ## A152832.P13451969778249673950

`A194527(A299647(n+1))`
-/

namespace A152832.P13451969778249673950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194527 (A299647 (n + 1)).toNat

end

end A152832.P13451969778249673950

namespace A152832

/-- `A194527(A299647(n+1))` -/
def P13451969778249673950.Spec : Prop :=
  ∀ n, P13451969778249673950.a n = A152832 n

end A152832

/-! ## A152832.P13206679206676672983

`A194529(A092464(n+1))`
-/

namespace A152832.P13206679206676672983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194529 (A092464 (n + 1)).toNat

end

end A152832.P13206679206676672983

namespace A152832

/-- `A194529(A092464(n+1))` -/
def P13206679206676672983.Spec : Prop :=
  ∀ n, P13206679206676672983.a n = A152832 n

end A152832

/-!
# A152833: a(0) = -3; a(n) = n-a(n-1).

The programs for A152833, the canonical program `A152833.P10792130960915510510` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152833 has offset 0).

The definition of A152833 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n-a(n-1)` (program `A152833.P10792130960915510510`, by `A152833.P10792130960915510510.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A152833.P10792130960915510510

`n-a(n-1)` with `a(0)=-3`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152833

/-- `n-a(n-1)` -/
def P10792130960915510510.Spec : Prop :=
  ∀ n, P10792130960915510510.a n = A152833 n

theorem P10792130960915510510.correct : P10792130960915510510.Spec := by
  intro n
  simp only [A152833]

end A152833

/-! ## A152833.P5902051468056287322

`ogf((-3+7x-3x^2)/(1-x-x^2+x^3))`
-/

namespace A152833.P5902051468056287322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-3, 7, -3] [1, -1, -1, 1] n

end

end A152833.P5902051468056287322

namespace A152833

/-- `ogf((-3+7x-3x^2)/(1-x-x^2+x^3))` -/
def P5902051468056287322.Spec : Prop :=
  ∀ n, P5902051468056287322.a n = A152833 n

/-- Found by the tactic `generating_function`. -/
theorem P5902051468056287322.correct : P5902051468056287322.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152833, Nat.add_sub_cancel, A152833.P5902051468056287322.a, A152833.P10792130960915510510.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A152833

/-! ## A152833.P17710185990290412055

`(2*n+1-13*(-1)^n)/4`
-/

namespace A152833.P17710185990290412055
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1 : ℤ) - 13 * (-1) ^ n : ℚ) / 4

end

end A152833.P17710185990290412055

namespace A152833

/-- `(2*n+1-13*(-1)^n)/4` -/
def P17710185990290412055.Spec : Prop :=
  ∀ n, P17710185990290412055.a n = (A152833 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P17710185990290412055.correct : P17710185990290412055.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A152833, Nat.add_sub_cancel, A152833.P17710185990290412055.a, A152833.P10792130960915510510.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A152833, Nat.add_sub_cancel, A152833.P17710185990290412055.a, A152833.P10792130960915510510.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A152833

/-! ## A152833.P18418540134455613358

`∑[ogf((3-7x+3x^2)/(-1+x^2))]`
-/

namespace A152833.P18418540134455613358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-3, 7, -3] [1, 0, -1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152833.P18418540134455613358

namespace A152833

/-- `∑[ogf((3-7x+3x^2)/(-1+x^2))]` -/
def P18418540134455613358.Spec : Prop :=
  ∀ n, P18418540134455613358.a n = A152833 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18418540134455613358.correct : P18418540134455613358.Spec := by
  sequence_tactic Tactics.keepers_merged [A152833] [A152833.P18418540134455613358.f1, A152833.P18418540134455613358.a, A152833.P10792130960915510510.a] []

end A152833

/-! ## A152833.P1418719280275918936

`∑[n%2]-(-1)^n*3`
-/

namespace A152833.P1418719280275918936
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (-1) ^ n * 3

end

end A152833.P1418719280275918936

namespace A152833

/-- `∑[n%2]-(-1)^n*3` -/
def P1418719280275918936.Spec : Prop :=
  ∀ n, P1418719280275918936.a n = A152833 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1418719280275918936.correct : P1418719280275918936.Spec := by
  sequence_tactic Tactics.keepers_merged [A152833] [A152833.P1418719280275918936.f1, A152833.P1418719280275918936.a, A152833.P10792130960915510510.a] []

end A152833

/-! ## A152833.P2885871365045989524

`3-∑[xor(6, (n+1)%2-1)]`
-/

namespace A152833.P2885871365045989524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 6 ((((n + 1) % 2 : ℕ) : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152833.P2885871365045989524

namespace A152833

/-- `3-∑[xor(6, (n+1)%2-1)]` -/
def P2885871365045989524.Spec : Prop :=
  ∀ n, P2885871365045989524.a n = A152833 n

end A152833

/-! ## A152833.P4780206456316671131

`2*(n+2)-A147677(n+1)`
-/

namespace A152833.P4780206456316671131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 2) : ℤ) - A147677 (n + 1)

end

end A152833.P4780206456316671131

namespace A152833

/-- `2*(n+2)-A147677(n+1)` -/
def P4780206456316671131.Spec : Prop :=
  ∀ n, P4780206456316671131.a n = A152833 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4780206456316671131.correct : P4780206456316671131.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152833] [A152833.P4780206456316671131.a, A152833.P10792130960915510510.a] [A147677, A147677.P10537898276245892805.a]

end A152833

/-! ## A152833.P10657348424067177533

`A152832(n)-A033999(n)`
-/

namespace A152833.P10657348424067177533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152832 n - A033999 n

end

end A152833.P10657348424067177533

namespace A152833

/-- `A152832(n)-A033999(n)` -/
def P10657348424067177533.Spec : Prop :=
  ∀ n, P10657348424067177533.a n = A152833 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10657348424067177533.correct : P10657348424067177533.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152833] [A152833.P10657348424067177533.a, A152833.P10792130960915510510.a] [A033999, A033999.P17703899380244199787.a, A152832, A152832.P6966607338528358032.a]

end A152833

/-! ## A152833.P9586383092924045462

`A110654(n)-A174971(n)`
-/

namespace A152833.P9586383092924045462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 n - A174971 n

end

end A152833.P9586383092924045462

namespace A152833

/-- `A110654(n)-A174971(n)` -/
def P9586383092924045462.Spec : Prop :=
  ∀ n, P9586383092924045462.a n = A152833 n

end A152833

/-! ## A152833.P1824388809375032567

`A008619(n)-A168309(n+1)`
-/

namespace A152833.P1824388809375032567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n - A168309 (n + 1)

end

end A152833.P1824388809375032567

namespace A152833

/-- `A008619(n)-A168309(n+1)` -/
def P1824388809375032567.Spec : Prop :=
  ∀ n, P1824388809375032567.a n = A152833 n

end A152833

/-! ## A152833.P14066197921272743799

`A168321(n+1)-A010702(n)`
-/

namespace A152833.P14066197921272743799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168321 (n + 1) - A010702 n

end

end A152833.P14066197921272743799

namespace A152833

/-- `A168321(n+1)-A010702(n)` -/
def P14066197921272743799.Spec : Prop :=
  ∀ n, P14066197921272743799.a n = A152833 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14066197921272743799.correct : P14066197921272743799.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152833] [A152833.P14066197921272743799.a, A152833.P10792130960915510510.a] [A010702, A010702.P17030898990559455855.a, A168321, A168321.P10871640937552438883.a]

end A152833

/-! ## A152833.P2850164705733558284

`A047382(n+1)-A136320(n)`
-/

namespace A152833.P2850164705733558284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047382 (n + 1) - A136320 n

end

end A152833.P2850164705733558284

namespace A152833

/-- `A047382(n+1)-A136320(n)` -/
def P2850164705733558284.Spec : Prop :=
  ∀ n, P2850164705733558284.a n = A152833 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2850164705733558284.correct : P2850164705733558284.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152833] [A152833.P2850164705733558284.a, A152833.P10792130960915510510.a] [A047382, A047382.P7666088455482329540.a, A136320, A136320.P5739439095486049709.a]

end A152833

/-! ## A152833.P9637973949108175172

`A030451(n)-A168330(n+1)`
-/

namespace A152833.P9637973949108175172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030451 n - A168330 (n + 1)

end

end A152833.P9637973949108175172

namespace A152833

/-- `A030451(n)-A168330(n+1)` -/
def P9637973949108175172.Spec : Prop :=
  ∀ n, P9637973949108175172.a n = A152833 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9637973949108175172.correct : P9637973949108175172.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152833] [A152833.P9637973949108175172.a, A152833.P10792130960915510510.a] [A030451, A030451.P7052687886994460928.a, A168330, A168330.P12624263236727194726.a]

end A152833

/-! ## A152833.P15459823758879938412

`A092464(n+1)-A166639(n)`
-/

namespace A152833.P15459823758879938412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092464 (n + 1) - A166639 n

end

end A152833.P15459823758879938412

namespace A152833

/-- `A092464(n+1)-A166639(n)` -/
def P15459823758879938412.Spec : Prop :=
  ∀ n, P15459823758879938412.a n = A152833 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15459823758879938412.correct : P15459823758879938412.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152833] [A152833.P15459823758879938412.a, A152833.P10792130960915510510.a] [A092464, A092464.P7384020709784046838.a, A166639, A166639.P10890832771845589303.a]

end A152833

/-! ## A152833.P2952836192783139505

`A168284(n+1)-A166519(n)`
-/

namespace A152833.P2952836192783139505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168284 (n + 1) - A166519 n

end

end A152833.P2952836192783139505

namespace A152833

/-- `A168284(n+1)-A166519(n)` -/
def P2952836192783139505.Spec : Prop :=
  ∀ n, P2952836192783139505.a n = A152833 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2952836192783139505.correct : P2952836192783139505.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152833] [A152833.P2952836192783139505.a, A152833.P10792130960915510510.a] [A166519, A166519.P18113735301093986505.a, A168284, A168284.P593276418060880336.a]

end A152833

/-! ## A152833.P1201542265501305086

`A168461(n+1)-A016051(n+1)`
-/

namespace A152833.P1201542265501305086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168461 (n + 1) - A016051 (n + 1)

end

end A152833.P1201542265501305086

namespace A152833

/-- `A168461(n+1)-A016051(n+1)` -/
def P1201542265501305086.Spec : Prop :=
  ∀ n, P1201542265501305086.a n = A152833 n

end A152833

/-! ## A152833.P5676228658139628769

`A113801(n+1)-A092464(n+1)`
-/

namespace A152833.P5676228658139628769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113801 (n + 1) - A092464 (n + 1)

end

end A152833.P5676228658139628769

namespace A152833

/-- `A113801(n+1)-A092464(n+1)` -/
def P5676228658139628769.Spec : Prop :=
  ∀ n, P5676228658139628769.a n = A152833 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5676228658139628769.correct : P5676228658139628769.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152833] [A152833.P5676228658139628769.a, A152833.P10792130960915510510.a] [A092464, A092464.P7384020709784046838.a, A113801, A113801.P11387318838671763722.a]

end A152833

/-! ## A152833.P6479330856580486148

`A168381(n+1)-A047319(n+1)`
-/

namespace A152833.P6479330856580486148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168381 (n + 1) - A047319 (n + 1)

end

end A152833.P6479330856580486148

namespace A152833

/-- `A168381(n+1)-A047319(n+1)` -/
def P6479330856580486148.Spec : Prop :=
  ∀ n, P6479330856580486148.a n = A152833 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6479330856580486148.correct : P6479330856580486148.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152833] [A152833.P6479330856580486148.a, A152833.P10792130960915510510.a] [A047319, A047319.P1316057527686454446.a, A168381, A168381.P16988050873759278270.a]

end A152833

/-! ## A152833.P4837385835582523260

`A168397(n+1)-A047341(n+1)`
-/

namespace A152833.P4837385835582523260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168397 (n + 1) - A047341 (n + 1)

end

end A152833.P4837385835582523260

namespace A152833

/-- `A168397(n+1)-A047341(n+1)` -/
def P4837385835582523260.Spec : Prop :=
  ∀ n, P4837385835582523260.a n = A152833 n

end A152833

/-! ## A152833.P1717498520252181397

`A168390(n+1)-A047374(n+1)`
-/

namespace A152833.P1717498520252181397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168390 (n + 1) - A047374 (n + 1)

end

end A152833.P1717498520252181397

namespace A152833

/-- `A168390(n+1)-A047374(n+1)` -/
def P1717498520252181397.Spec : Prop :=
  ∀ n, P1717498520252181397.a n = A152833 n

end A152833

/-!
# A152834: Numbers of the form 6*k+1 that use only digits 2 and 3.

The programs for A152834, there is no canonical definition to state claims against.
-/

/-! ## A152834.P17621011717141106847

`∩[A152824(n+1), A344892(n)]`
-/

namespace A152834.P17621011717141106847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152824 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344892 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152834.P17621011717141106847

/-! ## A152834.P2656824547539515471

`∩[A032810(n+1), A152824(n+1)]`
-/

namespace A152834.P2656824547539515471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032810 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152824 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152834.P2656824547539515471

/-! ## A152834.P16815734706465551751

`∩[A046034(2*(n+1)), A084544(3*n+1)]`
-/

namespace A152834.P16815734706465551751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046034 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084544 (3 * n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152834.P16815734706465551751

/-! ## A152834.P965472231453799255

`∩[A046034(4*n+2), A007090(3*n+4)]`
-/

namespace A152834.P965472231453799255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046034 (4 * n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007090 (3 * n + 4)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152834.P965472231453799255

/-! ## A152834.P13722821620097454889

`∩[A007091(A039565(n+1)), A152824(n+1)]`
-/

namespace A152834.P13722821620097454889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007091 (A039565 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152824 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152834.P13722821620097454889

/-!
# A152835: a(0) = -22; a(n) = n-a(n-1).

The programs for A152835, the canonical program `A152835.P12211006351286185030` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152835 has offset 0).

The definition of A152835 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n-a(n-1)` (program `A152835.P12211006351286185030`, by `A152835.P12211006351286185030.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A152835.P12211006351286185030

`n-a(n-1)` with `a(0)=-22`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152835

/-- `n-a(n-1)` -/
def P12211006351286185030.Spec : Prop :=
  ∀ n, P12211006351286185030.a n = A152835 n

theorem P12211006351286185030.correct : P12211006351286185030.Spec := by
  intro n
  simp only [A152835]

end A152835

/-! ## A152835.P13616171194393884688

`ogf((-22+45x-22x^2)/(1-x-x^2+x^3))`
-/

namespace A152835.P13616171194393884688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-22, 45, -22] [1, -1, -1, 1] n

end

end A152835.P13616171194393884688

namespace A152835

/-- `ogf((-22+45x-22x^2)/(1-x-x^2+x^3))` -/
def P13616171194393884688.Spec : Prop :=
  ∀ n, P13616171194393884688.a n = A152835 n

/-- Found by the tactic `generating_function`. -/
theorem P13616171194393884688.correct : P13616171194393884688.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152835, Nat.add_sub_cancel, A152835.P13616171194393884688.a, A152835.P12211006351286185030.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A152835

/-! ## A152835.P12157822582720554951

`(1-89*(-1)^n+2*n)/4`
-/

namespace A152835.P12157822582720554951
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 - 89 * (-1) ^ n + (2 * n : ℤ) : ℚ) / 4

end

end A152835.P12157822582720554951

namespace A152835

/-- `(1-89*(-1)^n+2*n)/4` -/
def P12157822582720554951.Spec : Prop :=
  ∀ n, P12157822582720554951.a n = (A152835 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P12157822582720554951.correct : P12157822582720554951.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A152835, Nat.add_sub_cancel, A152835.P12157822582720554951.a, A152835.P12211006351286185030.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A152835, Nat.add_sub_cancel, A152835.P12157822582720554951.a, A152835.P12211006351286185030.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A152835

/-! ## A152835.P7299370186778323373

`ceil(xor(1, n)/2)-23*(-1)^n`
-/

namespace A152835.P7299370186778323373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.xor 1 n : ℚ) / 2⌉ - 23 * (-1) ^ n

end

end A152835.P7299370186778323373

namespace A152835

/-- `ceil(xor(1, n)/2)-23*(-1)^n` -/
def P7299370186778323373.Spec : Prop :=
  ∀ n, P7299370186778323373.a n = A152835 n

end A152835

/-! ## A152835.P11202871466895193792

`A110654(n)-22*A033999(n)`
-/

namespace A152835.P11202871466895193792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 n - 22 * A033999 n

end

end A152835.P11202871466895193792

namespace A152835

/-- `A110654(n)-22*A033999(n)` -/
def P11202871466895193792.Spec : Prop :=
  ∀ n, P11202871466895193792.a n = A152835 n

end A152835

/-! ## A152835.P17108086242375576628

`Δ[A004652(n)-A010685(n)!]`
-/

namespace A152835.P17108086242375576628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004652 n - (Nat.factorial (A010685 n).toNat : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A152835.P17108086242375576628

namespace A152835

/-- `Δ[A004652(n)-A010685(n)!]` -/
def P17108086242375576628.Spec : Prop :=
  ∀ n, P17108086242375576628.a n = A152835 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17108086242375576628.correct : P17108086242375576628.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152835] [A152835.P17108086242375576628.f1, A152835.P17108086242375576628.a, A152835.P12211006351286185030.a] [A004652, A004652.P6529953097953943564.a, A010685, A010685.P2143068417057673313.a]

end A152835

/-! ## A152835.P14737684641289219507

`Δ[A033638(n)-A010218(2*(n+1))]`
-/

namespace A152835.P14737684641289219507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033638 n - A010218 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A152835.P14737684641289219507

namespace A152835

/-- `Δ[A033638(n)-A010218(2*(n+1))]` -/
def P14737684641289219507.Spec : Prop :=
  ∀ n, P14737684641289219507.a n = A152835 n

end A152835

/-!
# A152836: a(0)=-1; a(n)=n^a(n-1)-a(n-1)^n.

The programs for A152836, the canonical program `A152836.P1769936261938998788` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152836 has offset 0).

The definition of A152836 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152836.P1769936261938998788

`n^a(n-1)-a(n-1)^n` with `a(0)=-1`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152836

/-- `n^a(n-1)-a(n-1)^n` -/
def P1769936261938998788.Spec : Prop :=
  ∀ n, P1769936261938998788.a n = (A152836 n : ℝ)

end A152836

/-! ## A152836.P15300685687250803409

`floor(n^a(n-1)-a(n-1)^n)` with `a(0)=-1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A152836.P15300685687250803409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n a =>
  ⌊(n : ℚ) ^ (a (n - 1) : ℤ) - (a (n - 1) ^ n : ℚ)⌋

end

end A152836.P15300685687250803409

namespace A152836

/-- `floor(n^a(n-1)-a(n-1)^n)` -/
def P15300685687250803409.Spec : Prop :=
  ∀ n, P15300685687250803409.a n = A152836 n

end A152836

/-!
# A152838: a(n) = floor(b(n)), where b(0) = 1 and b(n) = b(n-1)^n-n^b(n-1).

The programs for A152838, there is no canonical definition to state claims against.
-/

/-! ## A152838.P2979546227428658242

`A147449(∑[n+1])-n`
-/

namespace A152838.P2979546227428658242
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147449 (∑ j ∈ Finset.range (n + 1), f1 j) - (n : ℤ)

end

end A152838.P2979546227428658242

/-!
# A152842: Triangle T(n,k), 0 <= k <= n, read by rows, given by [1,0,-1,0,0,0,0,0,0,...] DELTA [3,-2,-1,0,0,0,0,0,0,...] where DELTA is the operator defined in A084938.

The programs for A152842, the canonical program `A152842.P9435492075601228851` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152842 has offset 0).

The definition of A152842 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152842.P9435492075601228851

`T(n-1,k)+(2-(-1)^row(n))*T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152842

/-- `T(n-1,k)+(2-(-1)^row(n))*T(n-1,k-1)` -/
def P9435492075601228851.Spec : Prop :=
  ∀ n, P9435492075601228851.a n = A152842 n

theorem P9435492075601228851.correct : P9435492075601228851.Spec := by
  intro n
  simp only [A152842]

end A152842

/-! ## A152842.P13519784822793671224

`T(n-2,k)+4*T(n-2,k-1)+3*T(row(n)-2, col(n)-2)` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A152842.P13519784822793671224
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  SequenceMachineLib.triUp2 a n + 4 * SequenceMachineLib.triUp2Left a n + 3 * SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2)

end

end A152842.P13519784822793671224

namespace A152842

/-- `T(n-2,k)+4*T(n-2,k-1)+3*T(row(n)-2, col(n)-2)` -/
def P13519784822793671224.Spec : Prop :=
  ∀ n, (P13519784822793671224.a n : ℤ) = A152842 n

end A152842

/-! ## A152842.P5869105336018415574

`C(row(n)%2+2, 2)*T(n-1,k-1)+T(n-1,k)` with `a(0)=1`
-/

namespace A152842.P5869105336018415574
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose (SequenceMachineLib.triRow n % 2 + 2) 2 * SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n

end

end A152842.P5869105336018415574

namespace A152842

/-- `C(row(n)%2+2, 2)*T(n-1,k-1)+T(n-1,k)` -/
def P5869105336018415574.Spec : Prop :=
  ∀ n, (P5869105336018415574.a n : ℤ) = A152842 n

end A152842

/-! ## A152842.P7402396690683873210

`gcd(3, A326055(A003022(2*n+5)+1))*T(n-1,k-1)+T(n-1,k)` with `a(0)=1`
-/

namespace A152842.P7402396690683873210
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.gcd 3 (A326055 (A003022 (2 * n + 5) + 1).toNat) * SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n

end

end A152842.P7402396690683873210

namespace A152842

/-- `gcd(3, A326055(A003022(2*n+5)+1))*T(n-1,k-1)+T(n-1,k)` -/
def P7402396690683873210.Spec : Prop :=
  ∀ n, (P7402396690683873210.a n : ℤ) = A152842 n

end A152842

/-! ## A152842.P3257717690309832753

`A180063(n)%A059159(A343277(n))`
-/

namespace A152842.P3257717690309832753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A180063 n) (A059159 (A343277 n).toNat)

end

end A152842.P3257717690309832753

namespace A152842

/-- `A180063(n)%A059159(A343277(n))` -/
def P3257717690309832753.Spec : Prop :=
  ∀ n, P3257717690309832753.a n = A152842 n

end A152842

/-!
# A152843: Numbers n such that both 2n+3 and 4n+7 are prime.

The programs for A152843, the canonical program `A152843.P3860373774675927936` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152843 has offset 1).

The definition of A152843 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A152843.P3860373774675927936

`A124485(1+n)-2`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A152843

/-- `A124485(1+n)-2` -/
def P3860373774675927936.Spec : Prop :=
  ∀ n, P3860373774675927936.a n = A152843 (n + 1)

theorem P3860373774675927936.correct : P3860373774675927936.Spec := by
  intro n
  simp only [A152843, Nat.add_sub_cancel]

end A152843

/-! ## A152843.P6109646901762915439

`(A005384(2+n)-3)/2`
-/

namespace A152843.P6109646901762915439
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005384 (2 + n) - 3 : ℚ) / 2

end

end A152843.P6109646901762915439

namespace A152843

/-- `(A005384(2+n)-3)/2` -/
def P6109646901762915439.Spec : Prop :=
  ∀ n, P6109646901762915439.a n = (A152843 (n + 1) : ℚ)

end A152843

/-! ## A152843.P7931060780792121762

`∑[A004526(Δ[A005384(n+1)])]`
-/

namespace A152843.P7931060780792121762
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005384 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152843.P7931060780792121762

namespace A152843

/-- `∑[A004526(Δ[A005384(n+1)])]` -/
def P7931060780792121762.Spec : Prop :=
  ∀ n, P7931060780792121762.a n = A152843 (n + 1)

end A152843

/-! ## A152843.P5743235297368508723

`∑[A025480(Δ[A005384(n+1)])]`
-/

namespace A152843.P5743235297368508723
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005384 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152843.P5743235297368508723

namespace A152843

/-- `∑[A025480(Δ[A005384(n+1)])]` -/
def P5743235297368508723.Spec : Prop :=
  ∀ n, P5743235297368508723.a n = A152843 (n + 1)

end A152843

/-! ## A152843.P3275562112511189037

`∑[A060681(Δ[A005384(n+1)])]`
-/

namespace A152843.P3275562112511189037
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005384 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060681 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152843.P3275562112511189037

namespace A152843

/-- `∑[A060681(Δ[A005384(n+1)])]` -/
def P3275562112511189037.Spec : Prop :=
  ∀ n, P3275562112511189037.a n = A152843 (n + 1)

end A152843

/-! ## A152843.P9155879459607554065

`∑[A142150(Δ[A005384(n+1)])]`
-/

namespace A152843.P9155879459607554065
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005384 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152843.P9155879459607554065

namespace A152843

/-- `∑[A142150(Δ[A005384(n+1)])]` -/
def P9155879459607554065.Spec : Prop :=
  ∀ n, P9155879459607554065.a n = A152843 (n + 1)

end A152843

/-! ## A152843.P10274250226985110447

`∑[A014682(Δ[A005384(n+1)])]-2`
-/

namespace A152843.P10274250226985110447
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005384 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A152843.P10274250226985110447

namespace A152843

/-- `∑[A014682(Δ[A005384(n+1)])]-2` -/
def P10274250226985110447.Spec : Prop :=
  ∀ n, P10274250226985110447.a n = A152843 (n + 1)

end A152843

/-! ## A152843.P6243398878354602698

`∑[A160413(Δ[A005384(n+1)])]-2`
-/

namespace A152843.P6243398878354602698
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005384 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160413 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A152843.P6243398878354602698

namespace A152843

/-- `∑[A160413(Δ[A005384(n+1)])]-2` -/
def P6243398878354602698.Spec : Prop :=
  ∀ n, P6243398878354602698.a n = A152843 (n + 1)

end A152843

/-! ## A152843.P17454884495737439185

`∑[A004526(A005384(n+2)-A005384(n+1))]`
-/

namespace A152843.P17454884495737439185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A005384 (n + 2) - A005384 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152843.P17454884495737439185

namespace A152843

/-- `∑[A004526(A005384(n+2)-A005384(n+1))]` -/
def P17454884495737439185.Spec : Prop :=
  ∀ n, P17454884495737439185.a n = A152843 (n + 1)

end A152843

/-! ## A152843.P4216943135868294269

`A176045(n+2)/2-2`
-/

namespace A152843.P4216943135868294269
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A176045 (n + 2) : ℚ) / 2 - 2

end

end A152843.P4216943135868294269

namespace A152843

/-- `A176045(n+2)/2-2` -/
def P4216943135868294269.Spec : Prop :=
  ∀ n, P4216943135868294269.a n = (A152843 (n + 1) : ℚ)

end A152843

/-! ## A152843.P6693065306485033997

`A111333(A072192(n+2))-2`
-/

namespace A152843.P6693065306485033997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111333 (A072192 (n + 2)).toNat - 2

end

end A152843.P6693065306485033997

namespace A152843

/-- `A111333(A072192(n+2))-2` -/
def P6693065306485033997.Spec : Prop :=
  ∀ n, P6693065306485033997.a n = A152843 (n + 1)

end A152843

/-! ## A152843.P12709635847069461877

`∩[A067076(n+1), A089986(n+1)]`
-/

namespace A152843.P12709635847069461877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152843.P12709635847069461877

namespace A152843

/-- `∩[A067076(n+1), A089986(n+1)]` -/
def P12709635847069461877.Spec : Prop :=
  ∀ n, (P12709635847069461877.a n : ℤ) = A152843 (n + 1)

end A152843

/-! ## A152843.P6139205569645411729

`∩[A005099(n+1), A006254(n+1)]-2`
-/

namespace A152843.P6139205569645411729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005099 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006254 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 2

end

end A152843.P6139205569645411729

namespace A152843

/-- `∩[A005099(n+1), A006254(n+1)]-2` -/
def P6139205569645411729.Spec : Prop :=
  ∀ n, P6139205569645411729.a n = A152843 (n + 1)

end A152843

/-! ## A152843.P13465356631608464124

`lt[A305985(2*n+3), 3]`
-/

namespace A152843.P13465356631608464124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305985 (2 * n + 3)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A152843.P13465356631608464124

namespace A152843

/-- `lt[A305985(2*n+3), 3]` -/
def P13465356631608464124.Spec : Prop :=
  ∀ n, (P13465356631608464124.a n : ℤ) = A152843 (n + 1)

end A152843

/-! ## A152843.P16387142591969495243

`eq[2, A305978(2*n+1)]-1`
-/

namespace A152843.P16387142591969495243
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305978 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - 1

end

end A152843.P16387142591969495243

namespace A152843

/-- `eq[2, A305978(2*n+1)]-1` -/
def P16387142591969495243.Spec : Prop :=
  ∀ n, P16387142591969495243.a n = A152843 (n + 1)

end A152843

/-! ## A152843.P4412758251906518289

`A024698(A266400(n+2))-2`
-/

namespace A152843.P4412758251906518289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024698 (A266400 (n + 2)).toNat - 2

end

end A152843.P4412758251906518289

namespace A152843

/-- `A024698(A266400(n+2))-2` -/
def P4412758251906518289.Spec : Prop :=
  ∀ n, P4412758251906518289.a n = A152843 (n + 1)

end A152843

/-! ## A152843.P17215174801293367350

`A000203(A005385(n+2))/4-2`
-/

namespace A152843.P17215174801293367350
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (A005385 (n + 2)).toNat : ℚ) / 4 - 2

end

end A152843.P17215174801293367350

namespace A152843

/-- `A000203(A005385(n+2))/4-2` -/
def P17215174801293367350.Spec : Prop :=
  ∀ n, P17215174801293367350.a n = (A152843 (n + 1) : ℚ)

end A152843

/-! ## A152843.P7930478485270996653

`eq[A001222(2*n+1), A101264(2*n+1)]-1`
-/

namespace A152843.P7930478485270996653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101264 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℤ) - 1

end

end A152843.P7930478485270996653

namespace A152843

/-- `eq[A001222(2*n+1), A101264(2*n+1)]-1` -/
def P7930478485270996653.Spec : Prop :=
  ∀ n, P7930478485270996653.a n = A152843 (n + 1)

end A152843

/-! ## A152843.P9638902017438340279

`eq[2, A001222(A000010(2*(n+3)+2*n+1))]`
-/

namespace A152843.P9638902017438340279
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A000010 (2 * (n + 3) + (2 * n + 1))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A152843.P9638902017438340279

namespace A152843

/-- `eq[2, A001222(A000010(2*(n+3)+2*n+1))]` -/
def P9638902017438340279.Spec : Prop :=
  ∀ n, (P9638902017438340279.a n : ℤ) = A152843 (n + 1)

end A152843

/-! ## A152843.P7331845183817570743

`comp[A152854(n+1)]`
-/

namespace A152843.P7331845183817570743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152854 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A152843.P7331845183817570743

namespace A152843

/-- `comp[A152854(n+1)]` -/
def P7331845183817570743.Spec : Prop :=
  ∀ n, (P7331845183817570743.a n : ℤ) = A152843 (n + 1)

end A152843

/-!
# A152844: Triangle read by rows, A007318 rows repeated six times .

The programs for A152844, there is no canonical definition to state claims against.
-/

/-! ## A152844.P6433272633793006737

`A152851(A396184(n))`
-/

namespace A152844.P6433272633793006737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152851 (A396184 n).toNat

end

end A152844.P6433272633793006737

/-! ## A152844.P3179927459585993694

`A152845(lt[A368517(n+1), A057114(n+5)])`
-/

namespace A152844.P3179927459585993694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368517 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057114 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152845 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A152844.P3179927459585993694

/-! ## A152844.P17679291279397970305

`A152845(lt[A080575(n+2), A117192(n+2)])`
-/

namespace A152844.P17679291279397970305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080575 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117192 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152845 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A152844.P17679291279397970305

/-! ## A152844.P5593708132550794364

`A055642(A115575(n+1)^A151898(n+1))`
-/

namespace A152844.P5593708132550794364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (SequenceMachineLib.roundAway ((A115575 (n + 1) : ℚ) ^ (A151898 (n + 1) : ℤ))).toNat

end

end A152844.P5593708132550794364

/-! ## A152844.P10687637380435287965

`A353741(A029138(n+1))`
-/

namespace A152844.P10687637380435287965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353741 (A029138 (n + 1)).toNat

end

end A152844.P10687637380435287965

/-!
# A152845: Triangle read by rows, A007318 rows repeated seven times .

The programs for A152845, there is no canonical definition to state claims against.
-/

/-! ## A152845.P10288974624311039812

`A152847(A089585(1+n))`
-/

namespace A152845.P10288974624311039812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152847 (A089585 (1 + n)).toNat

end

end A152845.P10288974624311039812

/-! ## A152845.P13352603900846621772

`A152848(lt[A001606(n+1), A035342(n+1)])`
-/

namespace A152845.P13352603900846621772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001606 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035342 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152848 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A152845.P13352603900846621772

/-! ## A152845.P14322927609352547963

`runs[A118549(n+1)+and(2, -n)!]`
-/

namespace A152845.P14322927609352547963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118549 (n + 1) + (Nat.factorial (Int.land 2 (-(n : ℤ))).toNat : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A152845.P14322927609352547963

/-! ## A152845.P14064853794857688513

`Δ[lt[A353923(n+1), (n²-16)/gcd(n²-16, 16*n)]]`
-/

namespace A152845.P14064853794857688513
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353923 (n + 1)

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) - 16 : ℚ) / (Int.gcd ((n ^ 2 : ℤ) - 16) (16 * n : ℤ) : ℚ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℚ) < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A152845.P14064853794857688513

/-! ## A152845.P16460426448809029075

`Δ[lt[A090192(n), A062925(n+1)]]`
-/

namespace A152845.P16460426448809029075
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090192 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062925 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A152845.P16460426448809029075

/-!
# A152846: Triangle read by rows, A007318 rows repeated eight times .

The programs for A152846, there is no canonical definition to state claims against.
-/

/-! ## A152846.P3581583535733139045

`A152847(A127161(2+n))`
-/

namespace A152846.P3581583535733139045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152847 (A127161 (2 + n)).toNat

end

end A152846.P3581583535733139045

/-! ## A152846.P14332425088836533811

`Δ[comp[A322992(A005670(2*n+3))]]`
-/

namespace A152846.P14332425088836533811
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322992 (A005670 (2 * n + 3)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A152846.P14332425088836533811

/-! ## A152846.P7563012022220947243

`Δ[lt[A147654(n+1), A335888(n+1)]]`
-/

namespace A152846.P7563012022220947243
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147654 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335888 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A152846.P7563012022220947243

/-! ## A152846.P18443360431051187422

`A107751(A000124(n+2)*A236841(n+1))`
-/

namespace A152846.P18443360431051187422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107751 (A000124 (n + 2) * A236841 (n + 1)).toNat

end

end A152846.P18443360431051187422

/-!
# A152847: Triangle read by rows, A007318 rows repeated nine times.

The programs for A152847, there is no canonical definition to state claims against.
-/

/-! ## A152847.P17995578309629492684

`ceil(A397751(n+3)/A350845(n+1))`
-/

namespace A152847.P17995578309629492684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A397751 (n + 3) : ℚ) / (A350845 (n + 1) : ℚ)⌉

end

end A152847.P17995578309629492684

/-! ## A152847.P5809402074592082857

`ceil(A343347(3*(n+1))/A140384(n+1))`
-/

namespace A152847.P5809402074592082857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A343347 (3 * (n + 1)) : ℚ) / (A140384 (n + 1) : ℚ)⌉

end

end A152847.P5809402074592082857

/-! ## A152847.P5059276725266947355

`A167966(A078689(n))`
-/

namespace A152847.P5059276725266947355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167966 (A078689 n).toNat

end

end A152847.P5059276725266947355

/-! ## A152847.P2929372343393871915

`2-A016345(A011655(n)+1+n)²`
-/

namespace A152847.P2929372343393871915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A016345 (A011655 n + 1 + (n : ℤ)).toNat ^ 2

end

end A152847.P2929372343393871915

/-! ## A152847.P2019077727116040275

`ceil(A301720(n+2)/A108373(n+1))`
-/

namespace A152847.P2019077727116040275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A301720 (n + 2) : ℚ) / (A108373 (n + 1) : ℚ)⌉

end

end A152847.P2019077727116040275

/-! ## A152847.P1593541711739396162

`runs[dr(A378808(n+2))]`
-/

namespace A152847.P1593541711739396162
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A378808 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A152847.P1593541711739396162

/-! ## A152847.P2563979681751156947

`min(A167966(2*(n+1)), A167966(2*n+3))`
-/

namespace A152847.P2563979681751156947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A167966 (2 * (n + 1))) (A167966 (2 * n + 3))

end

end A152847.P2563979681751156947

/-!
# A152848: Triangle read by rows, A007318 rows repeated ten times .

The programs for A152848, there is no canonical definition to state claims against.
-/

/-! ## A152848.P5111492324994540731

`A152849(lt[A260590(n+1), A317587(n+3)])`
-/

namespace A152848.P5111492324994540731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260590 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317587 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152849 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A152848.P5111492324994540731

/-! ## A152848.P4911548612768414668

`n%3*∑[A011646(n)]+1`
-/

namespace A152848.P4911548612768414668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011646 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n % 3 : ℕ) : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A152848.P4911548612768414668

/-! ## A152848.P11145282631442314873

`A011655(n)+∑[A011646(n)]`
-/

namespace A152848.P11145282631442314873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011646 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011655 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152848.P11145282631442314873

/-! ## A152848.P7821819783309245474

`gcd(Δ[A032513(n)], A011646(n))`
-/

namespace A152848.P7821819783309245474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032513 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A011646 n)

end

end A152848.P7821819783309245474

/-! ## A152848.P8511307773705904054

`A152849(A107834(n+1)+2)`
-/

namespace A152848.P8511307773705904054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152849 (A107834 (n + 1) + 2).toNat

end

end A152848.P8511307773705904054

/-! ## A152848.P5291648741870292238

`A001844(n)%(3-A011646(n))`
-/

namespace A152848.P5291648741870292238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001844 n) (3 - A011646 n)

end

end A152848.P5291648741870292238

/-! ## A152848.P17111051657823920913

`gcd(A000079(A048142(n+2)), A100063(2*n+1))`
-/

namespace A152848.P17111051657823920913
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000079 (A048142 (n + 2)).toNat) (A100063 (2 * n + 1))

end

end A152848.P17111051657823920913

/-! ## A152848.P17892429630325303356

`A167964(A023705(n+1))`
-/

namespace A152848.P17892429630325303356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167964 (A023705 (n + 1)).toNat

end

end A152848.P17892429630325303356

/-!
# A152849: Triangle read by rows, A007318 rows repeated eleven times .

The programs for A152849, there is no canonical definition to state claims against.
-/

/-! ## A152849.P7849385147236771780

`gcd(floor(n^(1/5)), ∑[A352873(n+1)])`
-/

namespace A152849.P7849385147236771780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352873 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ⌊(n : ℝ) ^ ((1 : ℚ) / 5 : ℝ)⌋ (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A152849.P7849385147236771780

/-! ## A152849.P118226279085739801

`A055642(A362813(1+n)-n)`
-/

namespace A152849.P118226279085739801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A362813 (1 + n) - (n : ℤ)).toNat

end

end A152849.P118226279085739801

/-! ## A152849.P2232829543150250236

`gcd(A102283(A293754(n+1)), A178487(n))`
-/

namespace A152849.P2232829543150250236
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A102283 (A293754 (n + 1)).toNat) (A178487 n)

end

end A152849.P2232829543150250236

/-! ## A152849.P4681875223349289534

`A074944(A112073(n+1))`
-/

namespace A152849.P4681875223349289534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074944 (A112073 (n + 1)).toNat

end

end A152849.P4681875223349289534

/-!
# A152850: First differences of A152737.

The programs for A152850, the canonical program `A152850.P6492052329027177028` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152850 has offset 0).

The definition of A152850 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A152850.P6492052329027177028

`Δ[floor(n^ϕ)]`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152850

/-- `Δ[floor(n^ϕ)]` -/
def P6492052329027177028.Spec : Prop :=
  ∀ n, P6492052329027177028.a n = A152850 n

theorem P6492052329027177028.correct : P6492052329027177028.Spec := by
  intro n
  simp only [A152850]

end A152850

/-! ## A152850.P8236534607119052783

`xor(Δ[ceil(n^ϕ)], char[1])`
-/

namespace A152850.P8236534607119052783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) ^ Real.goldenRatio⌉

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (n + 1) - f1 n) ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

end

end A152850.P8236534607119052783

namespace A152850

/-- `xor(Δ[ceil(n^ϕ)], char[1])` -/
def P8236534607119052783.Spec : Prop :=
  ∀ n, P8236534607119052783.a n = A152850 n

end A152850

/-! ## A152850.P15736430080440713228

`or(n, -1)*Δ[ceil(-n^ϕ)]`
-/

namespace A152850.P15736430080440713228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈-((n : ℝ) ^ Real.goldenRatio)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (-1) * (f1 (n + 1) - f1 n)

end

end A152850.P15736430080440713228

namespace A152850

/-- `or(n, -1)*Δ[ceil(-n^ϕ)]` -/
def P15736430080440713228.Spec : Prop :=
  ∀ n, P15736430080440713228.a n = A152850 n

end A152850

/-! ## A152850.P3128466959077689394

`lcm((-1)^n, Δ[ceil(-n^ϕ)])`
-/

namespace A152850.P3128466959077689394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈-((n : ℝ) ^ Real.goldenRatio)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((-1) ^ n) (f1 (n + 1) - f1 n)

end

end A152850.P3128466959077689394

namespace A152850

/-- `lcm((-1)^n, Δ[ceil(-n^ϕ)])` -/
def P3128466959077689394.Spec : Prop :=
  ∀ n, (P3128466959077689394.a n : ℤ) = A152850 n

end A152850

/-! ## A152850.P16198000441830802326

`Δ[ceil(-n^ϕ)]/or(n, -1)`
-/

namespace A152850.P16198000441830802326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈-((n : ℝ) ^ Real.goldenRatio)⌉

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (Int.lor (n : ℤ) (-1) : ℚ)

end

end A152850.P16198000441830802326

namespace A152850

/-- `Δ[ceil(-n^ϕ)]/or(n, -1)` -/
def P16198000441830802326.Spec : Prop :=
  ∀ n, P16198000441830802326.a n = (A152850 n : ℚ)

end A152850

/-! ## A152850.P8928164528611593029

`A152737(n+1)-A152737(n)`
-/

namespace A152850.P8928164528611593029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152737 (n + 1) - A152737 n

end

end A152850.P8928164528611593029

namespace A152850

/-- `A152737(n+1)-A152737(n)` -/
def P8928164528611593029.Spec : Prop :=
  ∀ n, P8928164528611593029.a n = A152850 n

end A152850

/-! ## A152850.P9296630862534059417

`runs[ceil(root(n+1, ϕ))]`
-/

namespace A152850.P9296630862534059417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) ^ (1 / Real.goldenRatio)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A152850.P9296630862534059417

namespace A152850

/-- `runs[ceil(root(n+1, ϕ))]` -/
def P9296630862534059417.Spec : Prop :=
  ∀ n, (P9296630862534059417.a n : ℤ) = A152850 n

end A152850

/-!
# A152851: Triangle read by rows, A007318 rows repeated twelve times .

The programs for A152851, there is no canonical definition to state claims against.
-/

/-! ## A152851.P5114061628175179881

`A000045(gcd(A204551(n+1), A230431(n)))`
-/

namespace A152851.P5114061628175179881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (Int.gcd (A204551 (n + 1)) (A230431 n))

end

end A152851.P5114061628175179881

/-! ## A152851.P547911008171879034

`A052333(n+1)%A055640(A296713(n+1))`
-/

namespace A152851.P547911008171879034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A052333 (n + 1)) (A055640 (A296713 (n + 1)).toNat)

end

end A152851.P547911008171879034

/-! ## A152851.P17869101090321114794

`Δ[A004773(n+1)]^A152489(A004773(n)+1)`
-/

namespace A152851.P17869101090321114794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004773 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) ^ (A152489 (A004773 n + 1).toNat : ℤ)

end

end A152851.P17869101090321114794

/-! ## A152851.P1422235074350457925

`A032545(A167677(n+3)+A005131(n))`
-/

namespace A152851.P1422235074350457925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032545 (A167677 (n + 3) + A005131 n).toNat

end

end A152851.P1422235074350457925

/-! ## A152851.P6686498967385718698

`A354614(A056530(n+1)%A381432(n+1))`
-/

namespace A152851.P6686498967385718698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354614 (Int.tmod (A056530 (n + 1)) (A381432 (n + 1))).toNat

end

end A152851.P6686498967385718698

/-! ## A152851.P2486590719629758942

`gcd(A092593(n+1), A131556(n))`
-/

namespace A152851.P2486590719629758942
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A092593 (n + 1)) (A131556 n)

end

end A152851.P2486590719629758942

/-! ## A152851.P8421964077867716653

`A354902(2*n+1)%A055642(A354904(n+5))`
-/

namespace A152851.P8421964077867716653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A354902 (2 * n + 1)) (A055642 (A354904 (n + 5)).toNat)

end

end A152851.P8421964077867716653

/-! ## A152851.P16839208351352073205

`Δ[lt[A059893(n+1), 57]]`
-/

namespace A152851.P16839208351352073205
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059893 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  57

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A152851.P16839208351352073205

/-!
# A152852: Numbers with all different digits such that each digit leaves the same nonzero remainder when each is divided into the number.

The programs for A152852, there is no canonical definition to state claims against.
-/

/-! ## A152852.P10425982505973741263

`∩[A152824(n+1), A188454(n+1)]`
-/

namespace A152852.P10425982505973741263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152824 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188454 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152852.P10425982505973741263

/-! ## A152852.P11027196671560463959

`filter[A152824(n+1), A178788(#)]`
-/

namespace A152852.P11027196671560463959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152824 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A178788 (f1 j).toNat = 1) n)

end

end A152852.P11027196671560463959

/-!
# A152854: Numbers n such that either 2n+3 is not prime or 4n+7 is not prime.

The programs for A152854, the canonical program `A152854.P5074765278471973526` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152854 has offset 1).

The definition of A152854 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A152854.P5403425340497105970

`comp[A152843(1+n)]`
-/

namespace A152854.P5403425340497105970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152843 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A152854.P5403425340497105970

namespace A152854

/-- `comp[A152843(1+n)]` -/
def P5403425340497105970.Spec : Prop :=
  ∀ n, (P5403425340497105970.a n : ℤ) = A152854 (n + 1)

end A152854

/-! ## A152854.P16349122797312595975

`comp[A124485(1+n)-2]`
-/

namespace A152854.P16349122797312595975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124485 (1 + n) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A152854.P16349122797312595975

namespace A152854

/-- `comp[A124485(1+n)-2]` -/
def P16349122797312595975.Spec : Prop :=
  ∀ n, (P16349122797312595975.a n : ℤ) = A152854 (n + 1)

end A152854

/-! ## A152854.P16266694272068814620

`lt[2, A305985(2*n+3)]`
-/

namespace A152854.P16266694272068814620
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305985 (2 * n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A152854.P16266694272068814620

namespace A152854

/-- `lt[2, A305985(2*n+3)]` -/
def P16266694272068814620.Spec : Prop :=
  ∀ n, (P16266694272068814620.a n : ℤ) = A152854 (n + 1)

end A152854

/-! ## A152854.P11966105020187965650

`lt[2, A305978(2*n+1)]-1`
-/

namespace A152854.P11966105020187965650
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305978 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ) - 1

end

end A152854.P11966105020187965650

namespace A152854

/-- `lt[2, A305978(2*n+1)]-1` -/
def P11966105020187965650.Spec : Prop :=
  ∀ n, P11966105020187965650.a n = A152854 (n + 1)

end A152854

/-! ## A152854.P3313686941755885706

`lt[A339579(2*(n+1)), 2]-1`
-/

namespace A152854.P3313686941755885706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339579 (2 * (n + 1))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n : ℤ) - 1

end

end A152854.P3313686941755885706

namespace A152854

/-- `lt[A339579(2*(n+1)), 2]-1` -/
def P3313686941755885706.Spec : Prop :=
  ∀ n, P3313686941755885706.a n = A152854 (n + 1)

end A152854

/-! ## A152854.P5074765278471973526

`∪[A153086(n+1), A153238(n+1)]`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A152854

/-- `∪[A153086(n+1), A153238(n+1)]` -/
def P5074765278471973526.Spec : Prop :=
  ∀ n, (P5074765278471973526.a n : ℤ) = A152854 (n + 1)

theorem P5074765278471973526.correct : P5074765278471973526.Spec := by
  intro n
  simp only [A152854, Nat.add_sub_cancel]

end A152854

/-! ## A152854.P3667650153843783362

`eq[A010051(2*n+1), A339579(2*(n+1))]-1`
-/

namespace A152854.P3667650153843783362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339579 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℤ) - 1

end

end A152854.P3667650153843783362

namespace A152854

/-- `eq[A010051(2*n+1), A339579(2*(n+1))]-1` -/
def P3667650153843783362.Spec : Prop :=
  ∀ n, P3667650153843783362.a n = A152854 (n + 1)

end A152854

/-! ## A152854.P18270828089626021913

`lt[A067849(n+1), 2]`
-/

namespace A152854.P18270828089626021913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067849 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A152854.P18270828089626021913

namespace A152854

/-- `lt[A067849(n+1), 2]` -/
def P18270828089626021913.Spec : Prop :=
  ∀ n, (P18270828089626021913.a n : ℤ) = A152854 (n + 1)

end A152854

/-! ## A152854.P14871845827946829447

`lt[A006530(A274299(n)), n]-1`
-/

namespace A152854.P14871845827946829447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A274299 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n : ℤ) - 1

end

end A152854.P14871845827946829447

namespace A152854

/-- `lt[A006530(A274299(n)), n]-1` -/
def P14871845827946829447.Spec : Prop :=
  ∀ n, P14871845827946829447.a n = A152854 (n + 1)

end A152854

/-! ## A152854.P12900875428146614118

`lt[A006530(A294673(n)), n]-1`
-/

namespace A152854.P12900875428146614118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A294673 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n : ℤ) - 1

end

end A152854.P12900875428146614118

namespace A152854

/-- `lt[A006530(A294673(n)), n]-1` -/
def P12900875428146614118.Spec : Prop :=
  ∀ n, P12900875428146614118.a n = A152854 (n + 1)

end A152854

/-! ## A152854.P17245610077305985336

`lt[A063377(2*n+3), 2]`
-/

namespace A152854.P17245610077305985336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063377 (2 * n + 3)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A152854.P17245610077305985336

namespace A152854

/-- `lt[A063377(2*n+3), 2]` -/
def P17245610077305985336.Spec : Prop :=
  ∀ n, (P17245610077305985336.a n : ℤ) = A152854 (n + 1)

end A152854

/-! ## A152854.P17627348376682382720

`lt[A101264(n+1), A245203(n+1)+1]`
-/

namespace A152854.P17627348376682382720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101264 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245203 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A152854.P17627348376682382720

namespace A152854

/-- `lt[A101264(n+1), A245203(n+1)+1]` -/
def P17627348376682382720.Spec : Prop :=
  ∀ n, (P17627348376682382720.a n : ℤ) = A152854 (n + 1)

end A152854

/-! ## A152854.P16925328601136186129

`lt[Δ[A090368(A090368(n+1)+1)], 2*n]`
-/

namespace A152854.P16925328601136186129
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090368 (A090368 (n + 1) + 1).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A152854.P16925328601136186129

namespace A152854

/-- `lt[Δ[A090368(A090368(n+1)+1)], 2*n]` -/
def P16925328601136186129.Spec : Prop :=
  ∀ n, (P16925328601136186129.a n : ℤ) = A152854 (n + 1)

end A152854

/-! ## A152854.P975523326929779009

`lt[A090368(A090368(n+2)+1), A090368(n+1)+n]`
-/

namespace A152854.P975523326929779009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090368 (A090368 (n + 2) + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090368 (n + 1) + (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A152854.P975523326929779009

namespace A152854

/-- `lt[A090368(A090368(n+2)+1), A090368(n+1)+n]` -/
def P975523326929779009.Spec : Prop :=
  ∀ n, (P975523326929779009.a n : ℤ) = A152854 (n + 1)

end A152854

/-! ## A152854.P14522191337454719065

`eq[0, A156660(2*n+3)]`
-/

namespace A152854.P14522191337454719065
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156660 (2 * n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A152854.P14522191337454719065

namespace A152854

/-- `eq[0, A156660(2*n+3)]` -/
def P14522191337454719065.Spec : Prop :=
  ∀ n, (P14522191337454719065.a n : ℤ) = A152854 (n + 1)

end A152854

/-! ## A152854.P13204749564711440615

`eq[1, A167520(Δ[A156874(2*(n+1))]+1)]`
-/

namespace A152854.P13204749564711440615
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156874 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167520 (f3 (n + 1) - f3 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A152854.P13204749564711440615

namespace A152854

/-- `eq[1, A167520(Δ[A156874(2*(n+1))]+1)]` -/
def P13204749564711440615.Spec : Prop :=
  ∀ n, (P13204749564711440615.a n : ℤ) = A152854 (n + 1)

end A152854

/-! ## A152854.P12712395939620860435

`lt[A014963(A003570(2*n+3)), A003605(n)]`
-/

namespace A152854.P12712395939620860435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A003570 (2 * n + 3)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003605 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A152854.P12712395939620860435

namespace A152854

/-- `lt[A014963(A003570(2*n+3)), A003605(n)]` -/
def P12712395939620860435.Spec : Prop :=
  ∀ n, (P12712395939620860435.a n : ℤ) = A152854 (n + 1)

end A152854

/-! ## A152854.P7689448449250762130

`lt[A014963(A003570(2*n+3)), A003601(n+1)]`
-/

namespace A152854.P7689448449250762130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A003570 (2 * n + 3)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003601 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A152854.P7689448449250762130

namespace A152854

/-- `lt[A014963(A003570(2*n+3)), A003601(n+1)]` -/
def P7689448449250762130.Spec : Prop :=
  ∀ n, (P7689448449250762130.a n : ℤ) = A152854 (n + 1)

end A152854

/-! ## A152854.P15183253092816256297

`lt[A014963(A003570(2*n+3)), A003619(n+1)]`
-/

namespace A152854.P15183253092816256297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A003570 (2 * n + 3)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003619 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A152854.P15183253092816256297

namespace A152854

/-- `lt[A014963(A003570(2*n+3)), A003619(n+1)]` -/
def P15183253092816256297.Spec : Prop :=
  ∀ n, (P15183253092816256297.a n : ℤ) = A152854 (n + 1)

end A152854

/-! ## A152854.P13010747437856227626

`A233583(eq[A339579(2*(n+1))², A339579(2*(n+1))])`
-/

namespace A152854.P13010747437856227626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339579 (2 * (n + 1)) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339579 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A152854.P13010747437856227626

namespace A152854

/-- `A233583(eq[A339579(2*(n+1))², A339579(2*(n+1))])` -/
def P13010747437856227626.Spec : Prop :=
  ∀ n, P13010747437856227626.a n = A152854 (n + 1)

end A152854

/-!
# A152855: Period 5: Repeat [1, 2, 0, 2, 0].

The programs for A152855, the canonical program `A152855.P1581949868025042566` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152855 has offset 0).

The definition of A152855 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A152855.P1581949868025042566

`∑[gcd(5, n+2)]%3`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152855

/-- `∑[gcd(5, n+2)]%3` -/
def P1581949868025042566.Spec : Prop :=
  ∀ n, (P1581949868025042566.a n : ℤ) = A152855 n

theorem P1581949868025042566.correct : P1581949868025042566.Spec := by
  intro n
  simp only [A152855]

end A152855

/-!
# A152856: Periodic sequence [4,0,4,3,4] of period 5.

The programs for A152856, the canonical program `A152856.P13190029936859652153` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152856 has offset 0).

The definition of A152856 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A152856.P13190029936859652153

`(4+∑[n²])%5`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152856

/-- `(4+∑[n²])%5` -/
def P13190029936859652153.Spec : Prop :=
  ∀ n, (P13190029936859652153.a n : ℤ) = A152856 n

theorem P13190029936859652153.correct : P13190029936859652153.Spec := by
  intro n
  simp only [A152856]

end A152856

/-!
# A152857: Period 5: repeat [0, 2, 3, 0, 0].

The programs for A152857, the canonical program `A152857.P1323192502943747753` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152857 has offset 0).

The definition of A152857 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A152857.P1323192502943747753

`col((12*n)%15)`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152857

/-- `col((12*n)%15)` -/
def P1323192502943747753.Spec : Prop :=
  ∀ n, (P1323192502943747753.a n : ℤ) = A152857 n

theorem P1323192502943747753.correct : P1323192502943747753.Spec := by
  intro n
  simp only [A152857]

end A152857

/-!
# A152858: Decimal expansion of log_22 (2).

The programs for A152858, there is no canonical definition to state claims against.
-/

/-! ## A152858.P5624950876621298434

`9-A154193(n)`
-/

namespace A152858.P5624950876621298434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A154193 n

end

end A152858.P5624950876621298434

/-!
# A152863: Numbers for which A000695(p_n) are primes, where p_n is the n-th prime.

The programs for A152863, there is no canonical definition to state claims against.
-/

/-! ## A152863.P1358518504854236232

`lt[1, A064892(1+n)]+1`
-/

namespace A152863.P1358518504854236232
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064892 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A152863.P1358518504854236232

/-! ## A152863.P5627868532644343508

`A000720(A152079(1+n))`
-/

namespace A152863.P5627868532644343508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A152079 (1 + n)).toNat

end

end A152863.P5627868532644343508

/-! ## A152863.P5162419936771543501

`A056239(A152079(n+1))`
-/

namespace A152863.P5162419936771543501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (A152079 (n + 1)).toNat

end

end A152863.P5162419936771543501

/-! ## A152863.P8625254481300621569

`lt[1, A064892(A028310(n))]`
-/

namespace A152863.P8625254481300621569
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064892 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A152863.P8625254481300621569

/-! ## A152863.P18366018845444327888

`A230980(A152079(n+1)+1)`
-/

namespace A152863.P18366018845444327888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 (A152079 (n + 1) + 1).toNat

end

end A152863.P18366018845444327888

/-! ## A152863.P4157434634367880048

`A036234(A152079(n+1)-1)`
-/

namespace A152863.P4157434634367880048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036234 (A152079 (n + 1) - 1).toNat

end

end A152863.P4157434634367880048

/-! ## A152863.P10903926057875284642

`A003963(2*A152079(n+1))`
-/

namespace A152863.P10903926057875284642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (2 * A152079 (n + 1)).toNat

end

end A152863.P10903926057875284642

/-! ## A152863.P5074688977582796083

`A061395(2*A152079(n+1))`
-/

namespace A152863.P5074688977582796083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (2 * A152079 (n + 1)).toNat

end

end A152863.P5074688977582796083

/-!
# A152864: Deficiency of n, plus the number of proper divisors of n: a(n) = 2n - sigma(n) + d(n) - 1.

The programs for A152864, the canonical program `A152864.P17433297577997831622` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152864 has offset 1).

The definition of A152864 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152864.P17433297577997831622

`A033879(n+1)+A032741(n+1)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A152864

/-- `A033879(n+1)+A032741(n+1)` -/
def P17433297577997831622.Spec : Prop :=
  ∀ n, P17433297577997831622.a n = A152864 (n + 1)

theorem P17433297577997831622.correct : P17433297577997831622.Spec := by
  intro n
  simp only [A152864, Nat.add_sub_cancel]

end A152864

/-! ## A152864.P14540877669570667315

`2*(n+1)-A000203(n+1)+A000005(n+1)-1`
-/

namespace A152864.P14540877669570667315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - A000203 (n + 1) + A000005 (n + 1) - 1

end

end A152864.P14540877669570667315

namespace A152864

/-- `2*(n+1)-A000203(n+1)+A000005(n+1)-1` -/
def P14540877669570667315.Spec : Prop :=
  ∀ n, P14540877669570667315.a n = A152864 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14540877669570667315.correct : P14540877669570667315.Spec := by
  intro n
  simp only [A152864, Nat.add_sub_cancel, A152864.P14540877669570667315.a, A152864.P17433297577997831622.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A033879, A033879.P5965131822542929609.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A152864

/-! ## A152864.P4790180972322556330

`∑{d}[n+1, 1-#]+Δ[n²]`
-/

namespace A152864.P4790180972322556330
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (1 - (d : ℤ)) + ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

end

end A152864.P4790180972322556330

namespace A152864

/-- `∑{d}[n+1, 1-#]+Δ[n²]` -/
def P4790180972322556330.Spec : Prop :=
  ∀ n, P4790180972322556330.a n = A152864 (n + 1)

end A152864

/-! ## A152864.P6704155937745510221

`Δ[n^2]-∑{d}[n+1, #-1]`
-/

namespace A152864.P6704155937745510221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - ∑ d ∈ Nat.divisors (f2 n), ((d : ℤ) - 1)

end

end A152864.P6704155937745510221

namespace A152864

/-- `Δ[n^2]-∑{d}[n+1, #-1]` -/
def P6704155937745510221.Spec : Prop :=
  ∀ n, P6704155937745510221.a n = A152864 (n + 1)

end A152864

/-! ## A152864.P6564927305987322129

`2*n+∑{d}[n+1, 1-#]+1`
-/

namespace A152864.P6564927305987322129
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) + (∑ d ∈ Nat.divisors (f1 n), (1 - (d : ℤ)) + 1)

end

end A152864.P6564927305987322129

namespace A152864

/-- `2*n+∑{d}[n+1, 1-#]+1` -/
def P6564927305987322129.Spec : Prop :=
  ∀ n, P6564927305987322129.a n = A152864 (n + 1)

end A152864

/-! ## A152864.P13738217391906509329

`∑{d}[n+1, 1-#]+1+n+n`
-/

namespace A152864.P13738217391906509329
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (1 - (d : ℤ)) + 1 + (n : ℤ) + (n : ℤ)

end

end A152864.P13738217391906509329

namespace A152864

/-- `∑{d}[n+1, 1-#]+1+n+n` -/
def P13738217391906509329.Spec : Prop :=
  ∀ n, P13738217391906509329.a n = A152864 (n + 1)

end A152864

/-! ## A152864.P7234741730746060726

`1-A152770(n+1)+n`
-/

namespace A152864.P7234741730746060726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A152770 (n + 1) + (n : ℤ)

end

end A152864.P7234741730746060726

namespace A152864

/-- `1-A152770(n+1)+n` -/
def P7234741730746060726.Spec : Prop :=
  ∀ n, P7234741730746060726.a n = A152864 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7234741730746060726.correct : P7234741730746060726.Spec := by
  intro n
  simp only [A152864, Nat.add_sub_cancel, A152864.P7234741730746060726.a, A152864.P17433297577997831622.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A033879, A033879.P5965131822542929609.a, A152770, A152770.P4996422170920482869.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A051731, A051731.P11318043630102858095.a, A062249, A062249.P5473932307129171226.a, A000005, A000005.P16091521709108585461.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A152864

/-! ## A152864.P10122300797469866898

`Δ[n²]-A065608(n+1)`
-/

namespace A152864.P10122300797469866898
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A065608 (n + 1)

end

end A152864.P10122300797469866898

namespace A152864

/-- `Δ[n²]-A065608(n+1)` -/
def P10122300797469866898.Spec : Prop :=
  ∀ n, P10122300797469866898.a n = A152864 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10122300797469866898.correct : P10122300797469866898.Spec := by
  intro n
  simp only [A152864, Nat.add_sub_cancel, A152864.P10122300797469866898.f1, A152864.P10122300797469866898.a, A152864.P17433297577997831622.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A033879, A033879.P5965131822542929609.a, A065608, A065608.P12445239359989980431.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A152864

/-! ## A152864.P8835098096754930669

`2*(n+1)-A158901(n+1)`
-/

namespace A152864.P8835098096754930669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - A158901 (n + 1)

end

end A152864.P8835098096754930669

namespace A152864

/-- `2*(n+1)-A158901(n+1)` -/
def P8835098096754930669.Spec : Prop :=
  ∀ n, P8835098096754930669.a n = A152864 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8835098096754930669.correct : P8835098096754930669.Spec := by
  intro n
  simp only [A152864, Nat.add_sub_cancel, A152864.P8835098096754930669.a, A152864.P17433297577997831622.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A033879, A033879.P5965131822542929609.a, A158901, A158901.P2411227311583190290.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A051731, A051731.P11318043630102858095.a, A065608, A065608.P12445239359989980431.a, A000005, A000005.P16091521709108585461.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A152864

/-! ## A152864.P1628557209941342916

`A016789(n)-A137319(n+1)`
-/

namespace A152864.P1628557209941342916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 n - A137319 (n + 1)

end

end A152864.P1628557209941342916

namespace A152864

/-- `A016789(n)-A137319(n+1)` -/
def P1628557209941342916.Spec : Prop :=
  ∀ n, P1628557209941342916.a n = A152864 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1628557209941342916.correct : P1628557209941342916.Spec := by
  intro n
  simp only [A152864, Nat.add_sub_cancel, A152864.P1628557209941342916.a, A152864.P17433297577997831622.a, A016789, A016789.P8277564872725303677.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A033879, A033879.P5965131822542929609.a, A137319, A137319.P10681023325901659618.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A051731, A051731.P11318043630102858095.a, A065608, A065608.P12445239359989980431.a, A000005, A000005.P16091521709108585461.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A152864

/-! ## A152864.P11485286190101162814

`A344622(n+1)-A161680(n)`
-/

namespace A152864.P11485286190101162814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344622 (n + 1) - A161680 n

end

end A152864.P11485286190101162814

namespace A152864

/-- `A344622(n+1)-A161680(n)` -/
def P11485286190101162814.Spec : Prop :=
  ∀ n, P11485286190101162814.a n = A152864 (n + 1)

end A152864

/-! ## A152864.P6671919343531019532

`Δ[A006218(n)]-A237588(n+1)`
-/

namespace A152864.P6671919343531019532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A237588 (n + 1)

end

end A152864.P6671919343531019532

namespace A152864

/-- `Δ[A006218(n)]-A237588(n+1)` -/
def P6671919343531019532.Spec : Prop :=
  ∀ n, P6671919343531019532.a n = A152864 (n + 1)

end A152864

/-! ## A152864.P5671625302513037712

`A235796(n+1)+A000005(n+1)`
-/

namespace A152864.P5671625302513037712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235796 (n + 1) + A000005 (n + 1)

end

end A152864.P5671625302513037712

namespace A152864

/-- `A235796(n+1)+A000005(n+1)` -/
def P5671625302513037712.Spec : Prop :=
  ∀ n, P5671625302513037712.a n = A152864 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5671625302513037712.correct : P5671625302513037712.Spec := by
  intro n
  simp only [A152864, Nat.add_sub_cancel, A152864.P5671625302513037712.a, A152864.P17433297577997831622.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A033879, A033879.P5965131822542929609.a, A235796, A235796.P5769590272751401819.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A152864

/-! ## A152864.P18118641460212561077

`A033885(n+1)-A062968(n+1)`
-/

namespace A152864.P18118641460212561077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033885 (n + 1) - A062968 (n + 1)

end

end A152864.P18118641460212561077

namespace A152864

/-- `A033885(n+1)-A062968(n+1)` -/
def P18118641460212561077.Spec : Prop :=
  ∀ n, P18118641460212561077.a n = A152864 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18118641460212561077.correct : P18118641460212561077.Spec := by
  intro n
  simp only [A152864, Nat.add_sub_cancel, A152864.P18118641460212561077.a, A152864.P17433297577997831622.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A033879, A033879.P5965131822542929609.a, A033885, A033885.P621255430935931612.a, A062968, A062968.P12745258028289340812.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A049820, A049820.P9428372222244335888.a, A051731, A051731.P11318043630102858095.a, A000005, A000005.P16091521709108585461.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A152864

/-! ## A152864.P18159464204472231531

`A073757(n+1)-A051709(n+1)`
-/

namespace A152864.P18159464204472231531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073757 (n + 1) - A051709 (n + 1)

end

end A152864.P18159464204472231531

namespace A152864

/-- `A073757(n+1)-A051709(n+1)` -/
def P18159464204472231531.Spec : Prop :=
  ∀ n, P18159464204472231531.a n = A152864 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18159464204472231531.correct : P18159464204472231531.Spec := by
  intro n
  simp only [A152864, Nat.add_sub_cancel, A152864.P18159464204472231531.a, A152864.P17433297577997831622.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A033879, A033879.P5965131822542929609.a, A051709, A051709.P8066883811744733228.a, A073757, A073757.P6861480467973211752.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A003557, A003557.P6364735403900941810.a, A048158, A048158.P1757030368331788429.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A152864

/-! ## A152864.P5519188309547801111

`A158907(n+1)-A001065(n+1)`
-/

namespace A152864.P5519188309547801111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158907 (n + 1) - A001065 (n + 1)

end

end A152864.P5519188309547801111

namespace A152864

/-- `A158907(n+1)-A001065(n+1)` -/
def P5519188309547801111.Spec : Prop :=
  ∀ n, P5519188309547801111.a n = A152864 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5519188309547801111.correct : P5519188309547801111.Spec := by
  intro n
  simp only [A152864, Nat.add_sub_cancel, A152864.P5519188309547801111.a, A152864.P17433297577997831622.a, A001065, A001065.P4097147489331274860.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A033879, A033879.P5965131822542929609.a, A158907, A158907.P7286143353781437512.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A152864

/-! ## A152864.P17622751412558733967

`A134871(n+1)-A048050(n+1)`
-/

namespace A152864.P17622751412558733967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134871 (n + 1) - A048050 (n + 1)

end

end A152864.P17622751412558733967

namespace A152864

/-- `A134871(n+1)-A048050(n+1)` -/
def P17622751412558733967.Spec : Prop :=
  ∀ n, P17622751412558733967.a n = A152864 (n + 1)

end A152864

/-! ## A152864.P17838426802840838423

`A039649(n+1)-A153011(n+1)`
-/

namespace A152864.P17838426802840838423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039649 (n + 1) - A153011 (n + 1)

end

end A152864.P17838426802840838423

namespace A152864

/-- `A039649(n+1)-A153011(n+1)` -/
def P17838426802840838423.Spec : Prop :=
  ∀ n, P17838426802840838423.a n = A152864 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17838426802840838423.correct : P17838426802840838423.Spec := by
  intro n
  simp only [A152864, Nat.add_sub_cancel, A152864.P17838426802840838423.a, A152864.P17433297577997831622.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A033879, A033879.P5965131822542929609.a, A039649, A039649.P16717312505280968063.a, A153011, A153011.P18266022580685187752.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A051731, A051731.P11318043630102858095.a, A051953, A051953.P11179276897610979764.a, A152770, A152770.P4996422170920482869.a, A000007, A000007.P6599383543502402472.a, A003557, A003557.P6364735403900941810.a, A048158, A048158.P1757030368331788429.a, A062249, A062249.P5473932307129171226.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A000005, A000005.P16091521709108585461.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A152864

/-! ## A152864.P14795473584780273805

`A140482(n+1)-A088580(n+1)`
-/

namespace A152864.P14795473584780273805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140482 (n + 1) - A088580 (n + 1)

end

end A152864.P14795473584780273805

namespace A152864

/-- `A140482(n+1)-A088580(n+1)` -/
def P14795473584780273805.Spec : Prop :=
  ∀ n, P14795473584780273805.a n = A152864 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14795473584780273805.correct : P14795473584780273805.Spec := by
  intro n
  simp only [A152864, Nat.add_sub_cancel, A152864.P14795473584780273805.a, A152864.P17433297577997831622.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A033879, A033879.P5965131822542929609.a, A088580, A088580.P3089093194242277422.a, A140482, A140482.P11303161972345714232.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A152864

/-! ## A152864.P16343160747859587518

`A000005(n+1)-A237588(n+1)`
-/

namespace A152864.P16343160747859587518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) - A237588 (n + 1)

end

end A152864.P16343160747859587518

namespace A152864

/-- `A000005(n+1)-A237588(n+1)` -/
def P16343160747859587518.Spec : Prop :=
  ∀ n, P16343160747859587518.a n = A152864 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16343160747859587518.correct : P16343160747859587518.Spec := by
  intro n
  simp only [A152864, Nat.add_sub_cancel, A152864.P16343160747859587518.a, A152864.P17433297577997831622.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A033879, A033879.P5965131822542929609.a, A237588, A237588.P10590847318200798620.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A152864

/-!
# A152865: Beginnings of maximal chains of primes with two members (one link).

The programs for A152865, there is no canonical definition to state claims against.
-/

/-! ## A152865.P18357719282819361950

`p?[runs[A105454(n+1)-n]*A152658(n+1)]`
-/

namespace A152865.P18357719282819361950
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105454 (n + 1) - (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n : ℕ) : ℤ) * A152658 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A152865.P18357719282819361950

/-! ## A152865.P4243768313041968706

`A152658(eq[1, A152735(1+n)]+1)`
-/

namespace A152865.P4243768313041968706
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152735 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152658 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A152865.P4243768313041968706

/-! ## A152865.P11849864472013820040

`p?[A152658(n+1)*A152735(n+1)]`
-/

namespace A152865.P11849864472013820040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152658 (n + 1) * A152735 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A152865.P11849864472013820040

/-! ## A152865.P2857864049525762990

`record[A152658(n+3)/A152735(n+3)]`
-/

namespace A152865.P2857864049525762990
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A152658 (n + 3) : ℚ) / (A152735 (n + 3) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A152865.P2857864049525762990

/-! ## A152865.P4028557182736226747

`p?[lcm(A152658(n+2), A152735(n+2))]`
-/

namespace A152865.P4028557182736226747
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A152658 (n + 2)) (A152735 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A152865.P4028557182736226747

/-!
# A152866: Beginnings of maximal chains of primes with three members (two links).

The programs for A152866, there is no canonical definition to state claims against.
-/

/-! ## A152866.P6357902353157227461

`A152658(eq[2, A152735(n+1)]+1)`
-/

namespace A152866.P6357902353157227461
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152735 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152658 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A152866.P6357902353157227461

/-! ## A152866.P4411486396835938187

`p?[(A152735(n+1)-1)*A152658(n+1)]`
-/

namespace A152866.P4411486396835938187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A152735 (n + 1) - 1) * A152658 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A152866.P4411486396835938187

/-!
# A152867: Beginnings of maximal chains of primes with four members (three links).

The programs for A152867, there is no canonical definition to state claims against.
-/

/-! ## A152867.P7427013859568178878

`A152658(eq[3, A152735(1+n)]+1)`
-/

namespace A152867.P7427013859568178878
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152735 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152658 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A152867.P7427013859568178878

/-! ## A152867.P3719996725013804226

`p?[(A152735(n+1)-2)*A152658(n+1)]`
-/

namespace A152867.P3719996725013804226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A152735 (n + 1) - 2) * A152658 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A152867.P3719996725013804226

/-!
# A152868: Beginnings of maximal chains of primes with five members (four links).

The programs for A152868, there is no canonical definition to state claims against.
-/

/-! ## A152868.P9114570360203093306

`A152658(eq[4, A152735(n+1)]+1)`
-/

namespace A152868.P9114570360203093306
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152735 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152658 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A152868.P9114570360203093306

/-!
# A152870: Indices of primes in the Padovan sequence A000931.

The programs for A152870, there is no canonical definition to state claims against.
-/

/-! ## A152870.P13331403698893911728

`A112882(n+1)+5`
-/

namespace A152870.P13331403698893911728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112882 (n + 1) + 5

end

end A152870.P13331403698893911728

/-! ## A152870.P12613449768675183925

`A242963(A112882(n+1))`
-/

namespace A152870.P12613449768675183925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242963 (A112882 (n + 1)).toNat

end

end A152870.P12613449768675183925

/-! ## A152870.P5005246874499665865

`A020710(A112882(n+1))`
-/

namespace A152870.P5005246874499665865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020710 (A112882 (n + 1)).toNat

end

end A152870.P5005246874499665865

/-! ## A152870.P15353589584852815431

`eq[1, ∑{e}[a(n-2)+a(n-3), #]]` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A152870.P15353589584852815431
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0] fun n f3 =>
  f3 (n - 2) + f3 (n - 3)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A152870.P15353589584852815431

/-! ## A152870.P8930522823707856050

`eq[1, ∑{e}[A000931(n), #]]`
-/

namespace A152870.P8930522823707856050
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, Nat.factorization (f3 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A152870.P8930522823707856050

/-!
# A152871: Irregular table with first row containing the single term 3; in the n-th row, n>=2, we list in increasing order those d=2^(n+1)-a, for each term a in all the preceding rows, such that d is prime.

The programs for A152871, there is no canonical definition to state claims against.
-/

/-! ## A152871.P17331030246313277854

`A001122(∑[A007737(n+1)!])`
-/

namespace A152871.P17331030246313277854
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A007737 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001122 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A152871.P17331030246313277854

/-! ## A152871.P12400252617847069680

`eq[A224480(n+1), A259656(n+1)]`
-/

namespace A152871.P12400252617847069680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224480 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259656 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A152871.P12400252617847069680

/-! ## A152871.P16631496738282929687

`filter[A001122(n+1), A142593(A047203(#))]`
-/

namespace A152871.P16631496738282929687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001122 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A142593 (A047203 (f1 j).toNat).toNat = 1) n)

end

end A152871.P16631496738282929687

/-! ## A152871.P13948125380269556588

`∩[A001122(n+1), A028776(n+1)]`
-/

namespace A152871.P13948125380269556588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001122 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028776 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152871.P13948125380269556588

/-! ## A152871.P17558043150438269207

`∩[A003629(n+1), A028776(n+1)]`
-/

namespace A152871.P17558043150438269207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003629 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028776 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A152871.P17558043150438269207

/-!
# A152872: The length of the n-th row in A152871.

The programs for A152872, there is no canonical definition to state claims against.
-/

/-! ## A152872.P18378269400059709770

`runs[floor(log2(A152871(n+1)))]`
-/

namespace A152872.P18378269400059709770
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A152871 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A152872.P18378269400059709770

/-! ## A152872.P15986864936280991938

`A001222(A165417(n)+A100517(n))`
-/

namespace A152872.P15986864936280991938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A165417 n + A100517 n).toNat

end

end A152872.P15986864936280991938

/-! ## A152872.P5150557078596589395

`A111076(A294204(n)+A145550(n+1))`
-/

namespace A152872.P5150557078596589395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111076 (A294204 n + A145550 (n + 1)).toNat

end

end A152872.P5150557078596589395

/-! ## A152872.P13102684248212412638

`A338731(A153335(n+1))+A070914(n)`
-/

namespace A152872.P13102684248212412638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338731 (A153335 (n + 1)).toNat + A070914 n

end

end A152872.P13102684248212412638

/-!
# A152873: Number of permutations of {1,2,...,n} (n>=2) having a single run of even entries. For example, the permutation 513284679 has a single run of even entries: 2846.

The programs for A152873, there is no canonical definition to state claims against.
-/

/-! ## A152873.P7419328249341865963

`∏[1+a(n-2)]` with `a(0)=2, a(1)=3, a(2)=2`
-/

namespace A152873.P7419328249341865963
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 3, 2] fun n f1 =>
  1 + f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A152873.P7419328249341865963

/-! ## A152873.P1645459620894319226

`∏[3-(a(n-1)-n)]` with `a(0)=2, a(1)=3`
-/

namespace A152873.P1645459620894319226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n f1 =>
  3 - (f1 (n - 1) - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A152873.P1645459620894319226

/-! ## A152873.P7841075853190357523

`∏[ceil(abs((1-n)/2))+3^(n%2)]`
-/

namespace A152873.P7841075853190357523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈|(1 - (n : ℤ) : ℚ) / 2|⌉ + (3 ^ (n % 2) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A152873.P7841075853190357523

/-! ## A152873.P11650793043538157120

`floor((n+5)/2)!*ceil((n+1)/2)!`
-/

namespace A152873.P11650793043538157120
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial ⌊(n + 5 : ℚ) / 2⌋.toNat * Nat.factorial ⌈(n + 1 : ℚ) / 2⌉.toNat

end

end A152873.P11650793043538157120

/-! ## A152873.P1869532460830715684

`(ceil(n/2)+1+and(1, n))*a(n-1)` with `a(0)=2`
-/

namespace A152873.P1869532460830715684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  (⌈(n : ℚ) / 2⌉ + 1 + (Nat.land 1 n : ℤ)) * a (n - 1)

end

end A152873.P1869532460830715684

/-! ## A152873.P5532924206151673241

`(n+2-ceil(xor(1, n)/2))*a(n-1)` with `a(0)=2`
-/

namespace A152873.P5532924206151673241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  ((n + 2 : ℤ) - ⌈(Nat.xor 1 n : ℚ) / 2⌉) * a (n - 1)

end

end A152873.P5532924206151673241

/-! ## A152873.P6431413105018511966

`(floor(n/2)+3^and(1, n))*a(n-1)` with `a(0)=2`
-/

namespace A152873.P6431413105018511966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  (⌊(n : ℚ) / 2⌋ + (3 ^ Nat.land 1 n : ℤ)) * a (n - 1)

end

end A152873.P6431413105018511966

/-! ## A152873.P12478838334425190876

`a(n-1)*Δ[∑[n+2]-a(n-1)]` with `a(0)=2`
-/

namespace A152873.P12478838334425190876
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) * (f1 (n + 1) - f1 n)

end

end A152873.P12478838334425190876

/-! ## A152873.P14934438541197083697

`(n+3-∑[1-a(n-1)])*a(n-1)` with `a(0)=2`
-/

namespace A152873.P14934438541197083697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  1 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  ((n + 3 : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j) * a (n - 1)

end

end A152873.P14934438541197083697

/-! ## A152873.P5246568781345767634

`2*∏[A052938(n)]`
-/

namespace A152873.P5246568781345767634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052938 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A152873.P5246568781345767634

/-!
# A152874: Triangle read by rows: T(n,k) is the number of permutations of {1,2,...,n} with k parity changes (n>=2; 1<=k <=n-1); the permutation 372185946 has 5 parity changes: 37-2-1-8-59-46.

The programs for A152874, there is no canonical definition to state claims against.
-/

/-! ## A152874.P13999541410049171703

`A055238(A062684(n+1)-A056951(n+1))`
-/

namespace A152874.P13999541410049171703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055238 (A062684 (n + 1) - A056951 (n + 1)).toNat

end

end A152874.P13999541410049171703

/-! ## A152874.P14287230837772921535

`and(A091999(A062647(n+1)), A192577(n+1))`
-/

namespace A152874.P14287230837772921535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A091999 (A062647 (n + 1)).toNat) (A192577 (n + 1))

end

end A152874.P14287230837772921535

/-! ## A152874.P2097021353130597568

`A000005(A337340(3*n+4)+A105309(2*n))`
-/

namespace A152874.P2097021353130597568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A337340 (3 * n + 4) + A105309 (2 * n)).toNat

end

end A152874.P2097021353130597568

/-!
# A152875: Number of permutations of {1,2,...,n} with all odd entries preceding all even entries or all even entries preceding all odd entries.

The programs for A152875, the canonical program `A152875.P4128810341278289020` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152875 has offset 0).

The definition of A152875 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152875.P4128810341278289020

`n*(n-1)*a(n-2)/4+a(n-1)/2` with `a(0)=1, a(1)=1, a(2)=2, a(3)=4`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152875

/-- `n*(n-1)*a(n-2)/4+a(n-1)/2` -/
def P4128810341278289020.Spec : Prop :=
  ∀ n, P4128810341278289020.a n = (A152875 n : ℚ)

end A152875

/-! ## A152875.P1110488542421251853

`∏[fp[Δ[fp[sqrt(n+3)]]]]`
-/

namespace A152875.P1110488542421251853
noncomputable section

def f4 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n + 3 : ℝ)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f4 j) 0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℤ) - (f3 n : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A152875.P1110488542421251853

namespace A152875

/-- `∏[fp[Δ[fp[sqrt(n+3)]]]]` -/
def P1110488542421251853.Spec : Prop :=
  ∀ n, (P1110488542421251853.a n : ℤ) = A152875 n

end A152875

/-! ## A152875.P643539661395430219

`∏[round(sqrt(∑[n/2]+1))]`
-/

namespace A152875.P643539661395430219
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt ((∑ j ∈ Finset.range (n + 1), f2 j + 1 : ℚ) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A152875.P643539661395430219

namespace A152875

/-- `∏[round(sqrt(∑[n/2]+1))]` -/
def P643539661395430219.Spec : Prop :=
  ∀ n, P643539661395430219.a n = A152875 n

end A152875

/-! ## A152875.P10660333324638965128

`∏[n-a(n-1)]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=2`
-/

namespace A152875.P10660333324638965128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 2] fun n f1 =>
  (n : ℤ) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A152875.P10660333324638965128

namespace A152875

/-- `∏[n-a(n-1)]` -/
def P10660333324638965128.Spec : Prop :=
  ∀ n, P10660333324638965128.a n = A152875 n

end A152875

/-! ## A152875.P14667378323419043587

`a(n-1)*ceil(n/2)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A152875.P14667378323419043587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  a (n - 1) * ⌈(n : ℚ) / 2⌉

end

end A152875.P14667378323419043587

namespace A152875

/-- `a(n-1)*ceil(n/2)` -/
def P14667378323419043587.Spec : Prop :=
  ∀ n, P14667378323419043587.a n = A152875 n

end A152875

/-! ## A152875.P16870307964466576418

`round(n/2)*a(n-1)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A152875.P16870307964466576418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  SequenceMachineLib.roundAway ((n : ℚ) / 2) * a (n - 1)

end

end A152875.P16870307964466576418

namespace A152875

/-- `round(n/2)*a(n-1)` -/
def P16870307964466576418.Spec : Prop :=
  ∀ n, P16870307964466576418.a n = A152875 n

end A152875

/-! ## A152875.P8783232295656496480

`abs(∑[n%2]*a(n-1))` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A152875.P8783232295656496480
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * a (n - 1)

end

end A152875.P8783232295656496480

namespace A152875

/-- `abs(∑[n%2]*a(n-1))` -/
def P8783232295656496480.Spec : Prop :=
  ∀ n, (P8783232295656496480.a n : ℤ) = A152875 n

end A152875

/-! ## A152875.P8884359200284350478

`floor(floor((n+1)/2)*a(n-1))` with `a(0)=1, a(1)=1, a(2)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A152875.P8884359200284350478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  ⌊(n + 1 : ℚ) / 2⌋ * a (n - 1)

end

end A152875.P8884359200284350478

namespace A152875

/-- `floor(floor((n+1)/2)*a(n-1))` -/
def P8884359200284350478.Spec : Prop :=
  ∀ n, P8884359200284350478.a n = A152875 n

end A152875

/-! ## A152875.P18055304663739582688

`(n-floor(n/2))*floor(a(n-1))` with `a(0)=1, a(1)=1, a(2)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A152875.P18055304663739582688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  ((n : ℤ) - ⌊(n : ℚ) / 2⌋) * a (n - 1)

end

end A152875.P18055304663739582688

namespace A152875

/-- `(n-floor(n/2))*floor(a(n-1))` -/
def P18055304663739582688.Spec : Prop :=
  ∀ n, P18055304663739582688.a n = A152875 n

end A152875

/-! ## A152875.P963586979634999348

`∏[A263997(n+1)]/A263997(n+1)`
-/

namespace A152875.P963586979634999348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263997 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A263997 (n + 1) : ℚ)

end

end A152875.P963586979634999348

namespace A152875

/-- `∏[A263997(n+1)]/A263997(n+1)` -/
def P963586979634999348.Spec : Prop :=
  ∀ n, P963586979634999348.a n = (A152875 n : ℚ)

end A152875

/-!
# A152876: Number of permutations of {1,2,...,n} having no consecutive triples of the form (odd, even, odd) or (even, odd, even).

The programs for A152876, there is no canonical definition to state claims against.
-/

/-! ## A152876.P339536947169308482

`A152877(A022856(2+n))`
-/

namespace A152876.P339536947169308482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152877 (A022856 (2 + n)).toNat

end

end A152876.P339536947169308482

/-! ## A152876.P2254559702197984453

`A002637(A081666(n))`
-/

namespace A152876.P2254559702197984453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002637 (A081666 n).toNat

end

end A152876.P2254559702197984453

/-! ## A152876.P854957931046929074

`A110980(A121430(n))`
-/

namespace A152876.P854957931046929074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110980 (A121430 n).toNat

end

end A152876.P854957931046929074

/-!
# A152879: Triangle read by rows: T(n,k) is the number of Dyck paths of semilength n having k peaks of maximum height (1 <= k <= n).

The programs for A152879, there is no canonical definition to state claims against.
-/

/-! ## A152879.P14850281416037856822

`A085516(A098747(n+1))`
-/

namespace A152879.P14850281416037856822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085516 (A098747 (n + 1)).toNat

end

end A152879.P14850281416037856822

/-! ## A152879.P18363159656493993195

`A123731(A124496(n+1))`
-/

namespace A152879.P18363159656493993195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123731 (A124496 (n + 1)).toNat

end

end A152879.P18363159656493993195

/-! ## A152879.P13110183890632114410

`A343234(n)+A111660(A186023(n))`
-/

namespace A152879.P13110183890632114410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343234 n + A111660 (A186023 n).toNat

end

end A152879.P13110183890632114410

/-! ## A152879.P12237939420991785899

`A005185(A047848(n)^A069283(n))`
-/

namespace A152879.P12237939420991785899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005185 (SequenceMachineLib.roundAway ((A047848 n : ℚ) ^ (A069283 n : ℤ))).toNat

end

end A152879.P12237939420991785899

/-!
# A152880: Number of Dyck paths of semilength n having exactly one peak of maximum height.

The programs for A152880, there is no canonical definition to state claims against.
-/

/-! ## A152880.P9275863392168467251

`A152879(C(n+1, 2)+1)`
-/

namespace A152880.P9275863392168467251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152879 (Nat.choose (n + 1) 2 + 1)

end

end A152880.P9275863392168467251

/-! ## A152880.P15182764551846840668

`A371928(∑[n+1])`
-/

namespace A152880.P15182764551846840668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371928 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A152880.P15182764551846840668

/-! ## A152880.P7733551660425244066

`A152879(∑[n]+1)`
-/

namespace A152880.P7733551660425244066
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152879 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A152880.P7733551660425244066

/-!
# A152881: Positions of those 1's that are followed by a 0, summed over all Fibonacci binary words of length n. A Fibonacci binary word is a binary word having no 00 subword.

The programs for A152881, the canonical program `A152881.P17251037129773782981` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152881 has offset 1).

The definition of A152881 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 456 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A152881.P4236749106901078817

`A001629(n+2)/2*n`
-/

namespace A152881.P4236749106901078817
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001629 (n + 2) : ℚ) / 2 * (n : ℚ)

end

end A152881.P4236749106901078817

namespace A152881

/-- `A001629(n+2)/2*n` -/
def P4236749106901078817.Spec : Prop :=
  ∀ n, P4236749106901078817.a n = (A152881 (n + 1) : ℚ)

end A152881

/-! ## A152881.P7178268685627450129

`n/(n+2)*A067988(n)`
-/

namespace A152881.P7178268685627450129
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (n + 2 : ℚ) * (A067988 n : ℚ)

end

end A152881.P7178268685627450129

namespace A152881

/-- `n/(n+2)*A067988(n)` -/
def P7178268685627450129.Spec : Prop :=
  ∀ n, P7178268685627450129.a n = (A152881 (n + 1) : ℚ)

end A152881

/-! ## A152881.P15682969875469137079

`n/2*∑[A010049(n+1)]`
-/

namespace A152881.P15682969875469137079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010049 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ)

end

end A152881.P15682969875469137079

namespace A152881

/-- `n/2*∑[A010049(n+1)]` -/
def P15682969875469137079.Spec : Prop :=
  ∀ n, P15682969875469137079.a n = (A152881 (n + 1) : ℚ)

end A152881

/-! ## A152881.P17251037129773782981

`A067988(n)-A001629(n+2)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A152881

/-- `A067988(n)-A001629(n+2)` -/
def P17251037129773782981.Spec : Prop :=
  ∀ n, P17251037129773782981.a n = A152881 (n + 1)

theorem P17251037129773782981.correct : P17251037129773782981.Spec := by
  intro n
  simp only [A152881, Nat.add_sub_cancel]

end A152881

/-! ## A152881.P17245320312664564275

`A023610(n)+A067988(n)-A067331(n)`
-/

namespace A152881.P17245320312664564275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023610 n + (A067988 n - A067331 n)

end

end A152881.P17245320312664564275

namespace A152881

/-- `A023610(n)+A067988(n)-A067331(n)` -/
def P17245320312664564275.Spec : Prop :=
  ∀ n, P17245320312664564275.a n = A152881 (n + 1)

end A152881

/-! ## A152881.P6866195152718380007

`n/2*A067418(∑[n])`
-/

namespace A152881.P6866195152718380007
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A067418 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ)

end

end A152881.P6866195152718380007

namespace A152881

/-- `n/2*A067418(∑[n])` -/
def P6866195152718380007.Spec : Prop :=
  ∀ n, P6866195152718380007.a n = (A152881 (n + 1) : ℚ)

end A152881

/-! ## A152881.P8021355750615036146

`n/2*record[A067418(n)]`
-/

namespace A152881.P8021355750615036146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067418 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ)

end

end A152881.P8021355750615036146

namespace A152881

/-- `n/2*record[A067418(n)]` -/
def P8021355750615036146.Spec : Prop :=
  ∀ n, P8021355750615036146.a n = (A152881 (n + 1) : ℚ)

end A152881

/-! ## A152881.P8729920313386400107

`n/2*A067330(A000096(n))`
-/

namespace A152881.P8729920313386400107
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A067330 (A000096 n).toNat : ℚ)

end

end A152881.P8729920313386400107

namespace A152881

/-- `n/2*A067330(A000096(n))` -/
def P8729920313386400107.Spec : Prop :=
  ∀ n, P8729920313386400107.a n = (A152881 (n + 1) : ℚ)

end A152881

/-! ## A152881.P15643573492101100128

`n/2*A036355(A034856(n+1))`
-/

namespace A152881.P15643573492101100128
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A036355 (A034856 (n + 1)).toNat : ℚ)

end

end A152881.P15643573492101100128

namespace A152881

/-- `n/2*A036355(A034856(n+1))` -/
def P15643573492101100128.Spec : Prop :=
  ∀ n, P15643573492101100128.a n = (A152881 (n + 1) : ℚ)

end A152881

/-!
# A152883: Triangle read by rows: T(n,k) is the number of permutations of {1,2,...,n} in which k is an excedance (n >= 2, 1 <= k <= n-1). An excedance of a permutation p is a value j such that p(j) > j.

The programs for A152883, the canonical program `A152883.P2653175679648662533` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152883 has offset 2).

The definition of A152883 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152883.P2653175679648662533

`row(n)!*(row(n)+1-col(n))*(row(n)+1)`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152883

/-- `row(n)!*(row(n)+1-col(n))*(row(n)+1)` -/
def P2653175679648662533.Spec : Prop :=
  ∀ n, P2653175679648662533.a n = A152883 (n + 2)

theorem P2653175679648662533.correct : P2653175679648662533.Spec := by
  intro n
  simp only [A152883, Nat.add_sub_cancel]

end A152883

/-! ## A152883.P503727940814038014

`(row(n)+1-col(n))*(row(n)+1)!`
-/

namespace A152883.P503727940814038014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * (Nat.factorial (SequenceMachineLib.triRow n + 1) : ℤ)

end

end A152883.P503727940814038014

namespace A152883

/-- `(row(n)+1-col(n))*(row(n)+1)!` -/
def P503727940814038014.Spec : Prop :=
  ∀ n, P503727940814038014.a n = A152883 (n + 2)

/-- Found by the tactic `unfold_norm_num`. -/
theorem P503727940814038014.correct : P503727940814038014.Spec := by
  intro n
  simp only [A152883, Nat.add_sub_cancel, A152883.P503727940814038014.a, A152883.P2653175679648662533.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A152883

/-! ## A152883.P16431498143710397896

`(comp[∑[n]]-n)!-∑[round(sqrt(2*n))!]`
-/

namespace A152883.P16431498143710397896
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ))).toNat

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat : ℤ) - ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ)

end

end A152883.P16431498143710397896

namespace A152883

/-- `(comp[∑[n]]-n)!-∑[round(sqrt(2*n))!]` -/
def P16431498143710397896.Spec : Prop :=
  ∀ n, P16431498143710397896.a n = A152883 (n + 2)

end A152883

/-! ## A152883.P11655997774419174131

`(C(comp[∑[n]]-n, 2)-n)*∑[char[∑[n]]]!`
-/

namespace A152883.P11655997774419174131
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

open Classical in
def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f4 j = n then 1 else 0

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ)) * (Nat.factorial (∑ j ∈ Finset.range (n + 1), f3 j) : ℤ)

end

end A152883.P11655997774419174131

namespace A152883

/-- `(C(comp[∑[n]]-n, 2)-n)*∑[char[∑[n]]]!` -/
def P11655997774419174131.Spec : Prop :=
  ∀ n, P11655997774419174131.a n = A152883 (n + 2)

end A152883

/-! ## A152883.P10107526830923382785

`∑[round(sqrt(2*n))!]*ratio[C(∑[char[∑[n]]], n-C(∑[char[∑[n]]], 2))]`
-/

namespace A152883.P10107526830923382785
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ))).toNat

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

open Classical in
def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f4 j = n then 1 else 0

def f8 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f7 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f8 j

open Classical in
def f6 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f7 j = n then 1 else 0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f3 j) ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f6 j) 2 : ℤ)).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) * ((f2 (n + 1) : ℚ) / (f2 n : ℚ))

end

end A152883.P10107526830923382785

namespace A152883

/-- `∑[round(sqrt(2*n))!]*ratio[C(∑[char[∑[n]]], n-C(∑[char[∑[n]]], 2))]` -/
def P10107526830923382785.Spec : Prop :=
  ∀ n, P10107526830923382785.a n = (A152883 (n + 2) : ℚ)

end A152883

/-! ## A152883.P12771016054879104245

`A051683(∑[char[∑[n]]]²-n)`
-/

namespace A152883.P12771016054879104245
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051683 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A152883.P12771016054879104245

namespace A152883

/-- `A051683(∑[char[∑[n]]]²-n)` -/
def P12771016054879104245.Spec : Prop :=
  ∀ n, P12771016054879104245.a n = A152883 (n + 2)

end A152883

/-! ## A152883.P2665145297637563298

`A098361(n)*A171631(n+1)`
-/

namespace A152883.P2665145297637563298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098361 n * A171631 (n + 1)

end

end A152883.P2665145297637563298

namespace A152883

/-- `A098361(n)*A171631(n+1)` -/
def P2665145297637563298.Spec : Prop :=
  ∀ n, P2665145297637563298.a n = A152883 (n + 2)

end A152883

/-! ## A152883.P4009409139076644493

`A003991(n+1)*A094310(n+1)`
-/

namespace A152883.P4009409139076644493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003991 (n + 1) * A094310 (n + 1)

end

end A152883.P4009409139076644493

namespace A152883

/-- `A003991(n+1)*A094310(n+1)` -/
def P4009409139076644493.Spec : Prop :=
  ∀ n, P4009409139076644493.a n = A152883 (n + 2)

end A152883

/-! ## A152883.P6257352212394157170

`A055461(n+1)*A077012(n+1)`
-/

namespace A152883.P6257352212394157170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055461 (n + 1) * A077012 (n + 1)

end

end A152883.P6257352212394157170

namespace A152883

/-- `A055461(n+1)*A077012(n+1)` -/
def P6257352212394157170.Spec : Prop :=
  ∀ n, P6257352212394157170.a n = A152883 (n + 2)

end A152883

/-! ## A152883.P12280392344549894985

`A004736(n+1)*A130493(n+1)`
-/

namespace A152883.P12280392344549894985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1) * A130493 (n + 1)

end

end A152883.P12280392344549894985

namespace A152883

/-- `A004736(n+1)*A130493(n+1)` -/
def P12280392344549894985.Spec : Prop :=
  ∀ n, P12280392344549894985.a n = A152883 (n + 2)

end A152883

/-! ## A152883.P8575015011442343700

`A173333(n+1)*A288777(n+1)`
-/

namespace A152883.P8575015011442343700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173333 (n + 1) * A288777 (n + 1)

end

end A152883.P8575015011442343700

namespace A152883

/-- `A173333(n+1)*A288777(n+1)` -/
def P8575015011442343700.Spec : Prop :=
  ∀ n, P8575015011442343700.a n = A152883 (n + 2)

end A152883

/-! ## A152883.P7784720006661548722

`A000142(A002024(n+1))*A004736(n+1)`
-/

namespace A152883.P7784720006661548722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (A002024 (n + 1)).toNat * A004736 (n + 1)

end

end A152883.P7784720006661548722

namespace A152883

/-- `A000142(A002024(n+1))*A004736(n+1)` -/
def P7784720006661548722.Spec : Prop :=
  ∀ n, P7784720006661548722.a n = A152883 (n + 2)

end A152883

/-!
# A152884: Triangle read by rows: T(n,k) is the number of permutations of {1,2,...,n} with excedance set equal to the k-th subset of {1,2,...,n-1} (n>=0, 0<=k<=ceiling(2^(n-1))-1). The subsets of {1,2,...,n-1} are ordered according to size, while the subsets of the same size follow the lexicographic order.

The programs for A152884, there is no canonical definition to state claims against.
-/

/-! ## A152884.P14368176291719312903

`A360288(A209862(n))`
-/

namespace A152884.P14368176291719312903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360288 (A209862 n).toNat

end

end A152884.P14368176291719312903

/-!
# A152885: Number of descents beginning and ending with an odd number in all permutations of {1,2,...,n}.

The programs for A152885, there is no canonical definition to state claims against.
-/

/-! ## A152885.P9771669776369465185

`∑{#}[floor(n/2), #*n!]`
-/

namespace A152885.P9771669776369465185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, k * Nat.factorial n

end

end A152885.P9771669776369465185

/-! ## A152885.P18361173511816846493

`C(∑[char[2*n]], 2)*n!`
-/

namespace A152885.P18361173511816846493
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 * Nat.factorial n

end

end A152885.P18361173511816846493

/-! ## A152885.P12109523664617118781

`n!*∑[n-gcd(n, ∑[n])]`
-/

namespace A152885.P12109523664617118781
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f2 j) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A152885.P12109523664617118781

/-! ## A152885.P9399605563577778373

`n!*C(floor(n/2)+1, 2)`
-/

namespace A152885.P9399605563577778373
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n * Nat.choose (⌊(n : ℚ) / 2⌋ + 1).toNat 2

end

end A152885.P9399605563577778373

/-! ## A152885.P116932237721620090

`n!*floor(or(1, n)²/2)/4`
-/

namespace A152885.P116932237721620090
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.factorial n : ℤ) * ⌊(Nat.lor 1 n ^ 2 : ℚ) / 2⌋ : ℚ) / 4

end

end A152885.P116932237721620090

/-! ## A152885.P2096660008871975432

`floor(n/2)*(floor(n/2)+1)/2*n!`
-/

namespace A152885.P2096660008871975432
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌊(n : ℚ) / 2⌋ * (⌊(n : ℚ) / 2⌋ + 1) : ℚ) / 2 * (Nat.factorial n : ℚ)

end

end A152885.P2096660008871975432

/-! ## A152885.P2275904625293024295

`A077611(n+1)/2`
-/

namespace A152885.P2275904625293024295
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077611 (n + 1) : ℚ) / 2

end

end A152885.P2275904625293024295

/-! ## A152885.P15563675504505718222

`n!*∑[A142150(n)]`
-/

namespace A152885.P15563675504505718222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A152885.P15563675504505718222

/-! ## A152885.P8000137777244933039

`n/2*A199495(n+1)`
-/

namespace A152885.P8000137777244933039
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A199495 (n + 1) : ℚ)

end

end A152885.P8000137777244933039

/-! ## A152885.P10335926159374353090

`A000142(n)/2*A110660(n)`
-/

namespace A152885.P10335926159374353090
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000142 n : ℚ) / 2 * (A110660 n : ℚ)

end

end A152885.P10335926159374353090

/-!
# A152886: Number of descents beginning and ending with an even number in all permutations of {1,2,...,n}.

The programs for A152886, there is no canonical definition to state claims against.
-/

/-! ## A152886.P8235533556309241048

`C(ceil(n/2), 2)*n!`
-/

namespace A152886.P8235533556309241048
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ⌈(n : ℚ) / 2⌉.toNat 2 * Nat.factorial n

end

end A152886.P8235533556309241048

/-! ## A152886.P8061235999641265241

`floor(or(1, abs(1-n))²/8)*n!`
-/

namespace A152886.P8061235999641265241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Int.lor 1 |1 - (n : ℤ)| ^ 2 : ℚ) / 8⌋ * (Nat.factorial n : ℤ)

end

end A152886.P8061235999641265241

/-! ## A152886.P4629645581892126076

`∑[a(n-2)+n%2]*n!` with `a(0)=0, a(1)=0`
-/

namespace A152886.P4629645581892126076
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  f1 (n - 2) + n % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * Nat.factorial n

end

end A152886.P4629645581892126076

/-! ## A152886.P9798267553696982387

`A077612(1+n)/2`
-/

namespace A152886.P9798267553696982387
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077612 (1 + n) : ℚ) / 2

end

end A152886.P9798267553696982387

/-! ## A152886.P322994283646812640

`C(n, 2)*A199495(n)`
-/

namespace A152886.P322994283646812640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℤ) * A199495 n

end

end A152886.P322994283646812640

/-! ## A152886.P7225333071150426414

`C(floor((n+1)/2), 2)*A000142(n)`
-/

namespace A152886.P7225333071150426414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose ⌊(n + 1 : ℚ) / 2⌋.toNat 2 : ℤ) * A000142 n

end

end A152886.P7225333071150426414

/-! ## A152886.P16911557772967095420

`sqrt(A000537(∑[char[2*n+3]]))*n!`
-/

namespace A152886.P16911557772967095420
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 3

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A000537 (∑ j ∈ Finset.range (n + 1), f1 j) : ℝ) * (Nat.factorial n : ℝ)

end

end A152886.P16911557772967095420

/-! ## A152886.P2566852501140152843

`n!*A161680(A065033(n))`
-/

namespace A152886.P2566852501140152843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A161680 (A065033 n).toNat

end

end A152886.P2566852501140152843

/-! ## A152886.P13408243922316380318

`n!*A161680(A110654(n))`
-/

namespace A152886.P13408243922316380318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A161680 (A110654 n).toNat

end

end A152886.P13408243922316380318

/-!
# A152887: Number of descents beginning with an even number and ending with an odd number in all permutations of {1,2,...,n}.

The programs for A152887, the canonical program `A152887.P15487371797738583285` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152887 has offset 1).

The definition of A152887 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152887.P15487371797738583285

`n!*(2*(n+1)*(n+2)+(2*(n+1)+1)*(-1)^(n+1)-1)/16`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152887

/-- `n!*(2*(n+1)*(n+2)+(2*(n+1)+1)*(-1)^(n+1)-1)/16` -/
def P15487371797738583285.Spec : Prop :=
  ∀ n, P15487371797738583285.a n = (A152887 (n + 1) : ℚ)

end A152887

/-! ## A152887.P2701511853871944171

`n!*∑[∑[n]%(n+1)]`
-/

namespace A152887.P2701511853871944171
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) % (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A152887.P2701511853871944171

namespace A152887

/-- `n!*∑[∑[n]%(n+1)]` -/
def P2701511853871944171.Spec : Prop :=
  ∀ n, (P2701511853871944171.a n : ℤ) = A152887 (n + 1)

end A152887

/-! ## A152887.P3363448110178852085

`n!*C(ceil((n+2)/2), 2)`
-/

namespace A152887.P3363448110178852085
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n * Nat.choose ⌈(n + 2 : ℚ) / 2⌉.toNat 2

end

end A152887.P3363448110178852085

namespace A152887

/-- `n!*C(ceil((n+2)/2), 2)` -/
def P3363448110178852085.Spec : Prop :=
  ∀ n, (P3363448110178852085.a n : ℤ) = A152887 (n + 1)

end A152887

/-! ## A152887.P14151944597350224891

`C(∑[and(1, n)]+1, 2)*n!`
-/

namespace A152887.P14151944597350224891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j + 1) 2 * Nat.factorial n

end

end A152887.P14151944597350224891

namespace A152887

/-- `C(∑[and(1, n)]+1, 2)*n!` -/
def P14151944597350224891.Spec : Prop :=
  ∀ n, (P14151944597350224891.a n : ℤ) = A152887 (n + 1)

end A152887

/-! ## A152887.P1640344142049945737

`n!*∑{#}[floor((n+1)/2), #]`
-/

namespace A152887.P1640344142049945737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n * (∑ k ∈ Finset.range (f1 n + 1).toNat, k)

end

end A152887.P1640344142049945737

namespace A152887

/-- `n!*∑{#}[floor((n+1)/2), #]` -/
def P1640344142049945737.Spec : Prop :=
  ∀ n, (P1640344142049945737.a n : ℤ) = A152887 (n + 1)

end A152887

/-! ## A152887.P13523966823301966397

`C(1+floor((n+1)/2), 2)*n!`
-/

namespace A152887.P13523966823301966397
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + ⌊(n + 1 : ℚ) / 2⌋).toNat 2 * Nat.factorial n

end

end A152887.P13523966823301966397

namespace A152887

/-- `C(1+floor((n+1)/2), 2)*n!` -/
def P13523966823301966397.Spec : Prop :=
  ∀ n, (P13523966823301966397.a n : ℤ) = A152887 (n + 1)

end A152887

/-! ## A152887.P11379387628472528649

`A199495(n+2)/2`
-/

namespace A152887.P11379387628472528649
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A199495 (n + 2) : ℚ) / 2

end

end A152887.P11379387628472528649

namespace A152887

/-- `A199495(n+2)/2` -/
def P11379387628472528649.Spec : Prop :=
  ∀ n, P11379387628472528649.a n = (A152887 (n + 1) : ℚ)

end A152887

/-! ## A152887.P16025253220218958872

`∑[∑[A001057(n)]]*n!`
-/

namespace A152887.P16025253220218958872
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (Nat.factorial n : ℤ)

end

end A152887.P16025253220218958872

namespace A152887

/-- `∑[∑[A001057(n)]]*n!` -/
def P16025253220218958872.Spec : Prop :=
  ∀ n, P16025253220218958872.a n = A152887 (n + 1)

end A152887

/-! ## A152887.P10195831460781297984

`sqrt(A000537(∑[char[2*n+1]]))*n!`
-/

namespace A152887.P10195831460781297984
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A000537 (∑ j ∈ Finset.range (n + 1), f1 j) : ℝ) * (Nat.factorial n : ℝ)

end

end A152887.P10195831460781297984

namespace A152887

/-- `sqrt(A000537(∑[char[2*n+1]]))*n!` -/
def P10195831460781297984.Spec : Prop :=
  ∀ n, P10195831460781297984.a n = (A152887 (n + 1) : ℝ)

end A152887

/-! ## A152887.P14064398381860764794

`A000142(n)*A000217(ceil(n/2))`
-/

namespace A152887.P14064398381860764794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n * A000217 ⌈(n : ℚ) / 2⌉.toNat

end

end A152887.P14064398381860764794

namespace A152887

/-- `A000142(n)*A000217(ceil(n/2))` -/
def P14064398381860764794.Spec : Prop :=
  ∀ n, P14064398381860764794.a n = A152887 (n + 1)

end A152887

/-!
# A152888: Partial sums of length of terms in A081368 where A081368(1) is set to 0.

The programs for A152888, there is no canonical definition to state claims against.
-/

/-! ## A152888.P13225332317986124346

`∑[char[∑[n+5]]]%2+∑[n]+n`
-/

namespace A152888.P13225332317986124346
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % 2 + (∑ j ∈ Finset.range (n + 1), f4 j + n)

end

end A152888.P13225332317986124346

/-! ## A152888.P219338139172494108

`∑[n+1]-A057211(n+11)`
-/

namespace A152888.P219338139172494108
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A057211 (n + 11)

end

end A152888.P219338139172494108

/-! ## A152888.P11700818866299369396

`∑[n+1]-A143536(n+11)`
-/

namespace A152888.P11700818866299369396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A143536 (n + 11)

end

end A152888.P11700818866299369396

/-! ## A152888.P8207785437388572323

`∑[∑[Δ[A121373(3*n+4)]+1]]`
-/

namespace A152888.P8207785437388572323
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121373 (3 * n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152888.P8207785437388572323

/-! ## A152888.P9383301591682391907

`∑[∑[1-Δ[A143062(3*n+4)]]]`
-/

namespace A152888.P9383301591682391907
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143062 (3 * n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f3 (n + 1) - f3 n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152888.P9383301591682391907

/-!
# A152889: Periodic sequence [1,0,4,0,0] of period 5.

The programs for A152889, the canonical program `A152889.P3466526501640681349` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152889 has offset 0).

The definition of A152889 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A152889.P3466526501640681349

`and(5, 2^(n%5))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152889

/-- `and(5, 2^(n%5))` -/
def P3466526501640681349.Spec : Prop :=
  ∀ n, (P3466526501640681349.a n : ℤ) = A152889 n

theorem P3466526501640681349.correct : P3466526501640681349.Spec := by
  intro n
  simp only [A152889]

end A152889

/-!
# A152890: Periodic sequence [4,1,4,0,1] of period 5.

The programs for A152890, the canonical program `A152890.P13744493197015164839` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152890 has offset 0).

The definition of A152890 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A152890.P13744493197015164839

`a(n-5)` with `a(0)=4, a(1)=1, a(2)=4, a(3)=0, a(4)=1`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152890

/-- `a(n-5)` -/
def P13744493197015164839.Spec : Prop :=
  ∀ n, (P13744493197015164839.a n : ℤ) = A152890 n

theorem P13744493197015164839.correct : P13744493197015164839.Spec := by
  intro n
  simp only [A152890]

end A152890

/-!
# A152891: a(1) = b(1) = 0; for n > 1, b(n) = b(n-1) + n-1 + a(n-1) and a(n) = a(n-1) + n-1 + b(n).

The programs for A152891, the canonical program `A152891.P4537449102752213754` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152891 has offset 1).

The definition of A152891 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152891.P16993472531835447562

`ogf((2x-x^2)/(1-5x+8x^2-5x^3+x^4))`
-/

namespace A152891.P16993472531835447562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -1] [1, -5, 8, -5, 1] n

end

end A152891.P16993472531835447562

namespace A152891

/-- `ogf((2x-x^2)/(1-5x+8x^2-5x^3+x^4))` -/
def P16993472531835447562.Spec : Prop :=
  ∀ n, P16993472531835447562.a n = A152891 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P16993472531835447562.correct : P16993472531835447562.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152891, Nat.add_sub_cancel, A152891.P16993472531835447562.a, A152891.P4537449102752213754.a, A001906, A001906.P15149022156944616941.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 2, -1] [1, -5, 8, -5, 1] [1] [1, -5, 8, -5, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A152891

/-! ## A152891.P15370219692067157789

`A000045(2*(n+1)+1)-(n+1)-1`
-/

namespace A152891.P15370219692067157789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * (n + 1) + 1) - (n + 1 : ℤ) - 1

end

end A152891.P15370219692067157789

namespace A152891

/-- `A000045(2*(n+1)+1)-(n+1)-1` -/
def P15370219692067157789.Spec : Prop :=
  ∀ n, P15370219692067157789.a n = A152891 (n + 1)

end A152891

/-! ## A152891.P4537449102752213754

`A001906(n+2)-A001906(n+1)-(n+1)-1`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A152891

/-- `A001906(n+2)-A001906(n+1)-(n+1)-1` -/
def P4537449102752213754.Spec : Prop :=
  ∀ n, P4537449102752213754.a n = A152891 (n + 1)

theorem P4537449102752213754.correct : P4537449102752213754.Spec := by
  intro n
  simp only [A152891, Nat.add_sub_cancel]

end A152891

/-! ## A152891.P240937978856014361

`∑[∑[ogf((2x-x^2)/(1-3x+x^2))]]`
-/

namespace A152891.P240937978856014361
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -1] [1, -3, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152891.P240937978856014361

namespace A152891

/-- `∑[∑[ogf((2x-x^2)/(1-3x+x^2))]]` -/
def P240937978856014361.Spec : Prop :=
  ∀ n, P240937978856014361.a n = A152891 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P240937978856014361.correct : P240937978856014361.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152891] [A152891.P240937978856014361.f2, A152891.P240937978856014361.f1, A152891.P240937978856014361.a, A152891.P4537449102752213754.a] [A001906, A001906.P15149022156944616941.a]

end A152891

/-! ## A152891.P15202062104730175592

`∑[floor(ϕ²*a(n-1))+2]` with `a(0)=0`
-/

namespace A152891.P15202062104730175592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  ⌊Real.goldenRatio ^ 2 * (f1 (n - 1) : ℝ)⌋ + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152891.P15202062104730175592

namespace A152891

/-- `∑[floor(ϕ²*a(n-1))+2]` -/
def P15202062104730175592.Spec : Prop :=
  ∀ n, P15202062104730175592.a n = A152891 (n + 1)

end A152891

/-! ## A152891.P14717777516561880973

`∑[3*a(n-1)+1-a(n-2)]` with `a(0)=0, a(1)=2`
-/

namespace A152891.P14717777516561880973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  3 * f1 (n - 1) + (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152891.P14717777516561880973

namespace A152891

/-- `∑[3*a(n-1)+1-a(n-2)]` -/
def P14717777516561880973.Spec : Prop :=
  ∀ n, P14717777516561880973.a n = A152891 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14717777516561880973.correct : P14717777516561880973.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152891] [A152891.P14717777516561880973.f1, A152891.P14717777516561880973.a, A152891.P4537449102752213754.a] [A001906, A001906.P15149022156944616941.a]

end A152891

/-! ## A152891.P16257078441684868083

`∑[1-(a(n-2)-3*a(n-1))]` with `a(0)=0, a(1)=2`
-/

namespace A152891.P16257078441684868083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  1 - (f1 (n - 2) - 3 * f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152891.P16257078441684868083

namespace A152891

/-- `∑[1-(a(n-2)-3*a(n-1))]` -/
def P16257078441684868083.Spec : Prop :=
  ∀ n, P16257078441684868083.a n = A152891 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16257078441684868083.correct : P16257078441684868083.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152891] [A152891.P16257078441684868083.f1, A152891.P16257078441684868083.a, A152891.P4537449102752213754.a] [A001906, A001906.P15149022156944616941.a]

end A152891

/-! ## A152891.P10507681815456937747

`record[a(n-2)-a(n-1)]-(n+2)` with `a(0)=2, a(1)=1`
-/

namespace A152891.P10507681815456937747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n + 2 : ℤ)

end

end A152891.P10507681815456937747

namespace A152891

/-- `record[a(n-2)-a(n-1)]-(n+2)` -/
def P10507681815456937747.Spec : Prop :=
  ∀ n, P10507681815456937747.a n = A152891 (n + 1)

end A152891

/-! ## A152891.P1146078141720749485

`1-a(n-2)+3*a(n-1)+n` with `a(0)=0, a(1)=2`
-/

namespace A152891.P1146078141720749485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  1 - a (n - 2) + (3 * a (n - 1) + (n : ℤ))

end

end A152891.P1146078141720749485

namespace A152891

/-- `1-a(n-2)+3*a(n-1)+n` -/
def P1146078141720749485.Spec : Prop :=
  ∀ n, P1146078141720749485.a n = A152891 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1146078141720749485.correct : P1146078141720749485.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152891] [A152891.P1146078141720749485.a, A152891.P4537449102752213754.a] [A001906, A001906.P15149022156944616941.a]

end A152891

/-! ## A152891.P9198824336244749403

`1-(a(n-2)-3*a(n-1)-n)` with `a(0)=0, a(1)=2`
-/

namespace A152891.P9198824336244749403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  1 - (a (n - 2) - 3 * a (n - 1) - (n : ℤ))

end

end A152891.P9198824336244749403

namespace A152891

/-- `1-(a(n-2)-3*a(n-1)-n)` -/
def P9198824336244749403.Spec : Prop :=
  ∀ n, P9198824336244749403.a n = A152891 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9198824336244749403.correct : P9198824336244749403.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152891] [A152891.P9198824336244749403.a, A152891.P4537449102752213754.a] [A001906, A001906.P15149022156944616941.a]

end A152891

/-! ## A152891.P8496738609106269445

`∑[A035508(n)]`
-/

namespace A152891.P8496738609106269445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035508 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152891.P8496738609106269445

namespace A152891

/-- `∑[A035508(n)]` -/
def P8496738609106269445.Spec : Prop :=
  ∀ n, P8496738609106269445.a n = A152891 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8496738609106269445.correct : P8496738609106269445.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152891] [A152891.P8496738609106269445.f1, A152891.P8496738609106269445.a, A152891.P4537449102752213754.a] [A001906, A001906.P15149022156944616941.a, A035508, A035508.P9420847389558792345.a, A000045, A000045.P11838749114346432762.a]

end A152891

/-! ## A152891.P1497393366849782937

`∑[A333599(2*n)]`
-/

namespace A152891.P1497393366849782937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333599 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152891.P1497393366849782937

namespace A152891

/-- `∑[A333599(2*n)]` -/
def P1497393366849782937.Spec : Prop :=
  ∀ n, P1497393366849782937.a n = A152891 (n + 1)

end A152891

/-! ## A152891.P8556830079970621595

`∑[A339572(4*n)]`
-/

namespace A152891.P8556830079970621595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339572 (4 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152891.P8556830079970621595

namespace A152891

/-- `∑[A339572(4*n)]` -/
def P8556830079970621595.Spec : Prop :=
  ∀ n, P8556830079970621595.a n = A152891 (n + 1)

end A152891

/-! ## A152891.P12717476292366980383

`A280523(n+1)-1`
-/

namespace A152891.P12717476292366980383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280523 (n + 1) - 1

end

end A152891.P12717476292366980383

namespace A152891

/-- `A280523(n+1)-1` -/
def P12717476292366980383.Spec : Prop :=
  ∀ n, P12717476292366980383.a n = A152891 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12717476292366980383.correct : P12717476292366980383.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152891] [A152891.P12717476292366980383.a, A152891.P4537449102752213754.a] [A001906, A001906.P15149022156944616941.a, A280523, A280523.P457919627705216161.a, A000045, A000045.P11838749114346432762.a]

end A152891

/-! ## A152891.P4715334232494855717

`A215004(2*n)-1`
-/

namespace A152891.P4715334232494855717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215004 (2 * n) - 1

end

end A152891.P4715334232494855717

namespace A152891

/-- `A215004(2*n)-1` -/
def P4715334232494855717.Spec : Prop :=
  ∀ n, P4715334232494855717.a n = A152891 (n + 1)

end A152891

/-! ## A152891.P260208191254162010

`A048575(n)-(n+2)`
-/

namespace A152891.P260208191254162010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048575 n - (n + 2 : ℤ)

end

end A152891.P260208191254162010

namespace A152891

/-- `A048575(n)-(n+2)` -/
def P260208191254162010.Spec : Prop :=
  ∀ n, P260208191254162010.a n = A152891 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P260208191254162010.correct : P260208191254162010.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152891] [A152891.P260208191254162010.a, A152891.P4537449102752213754.a] [A001906, A001906.P15149022156944616941.a, A048575, A048575.P12938457523830492032.a]

end A152891

/-! ## A152891.P15861826136184116781

`A001911(2*n)-n`
-/

namespace A152891.P15861826136184116781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001911 (2 * n) - (n : ℤ)

end

end A152891.P15861826136184116781

namespace A152891

/-- `A001911(2*n)-n` -/
def P15861826136184116781.Spec : Prop :=
  ∀ n, P15861826136184116781.a n = A152891 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P15861826136184116781.correct : P15861826136184116781.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A152891] [A152891.P15861826136184116781.a, A152891.P4537449102752213754.a] [A001906, A001906.P15149022156944616941.a, A001911, A001911.P2299546665043418976.a, A000045, A000045.P11838749114346432762.a]

end A152891

/-! ## A152891.P805551715562392667

`A215006(Δ[n²])-1`
-/

namespace A152891.P805551715562392667
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215006 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1

end

end A152891.P805551715562392667

namespace A152891

/-- `A215006(Δ[n²])-1` -/
def P805551715562392667.Spec : Prop :=
  ∀ n, P805551715562392667.a n = A152891 (n + 1)

end A152891

/-! ## A152891.P17442898027388169033

`∑[∑[A122367(n)]-1]`
-/

namespace A152891.P17442898027388169033
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122367 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152891.P17442898027388169033

namespace A152891

/-- `∑[∑[A122367(n)]-1]` -/
def P17442898027388169033.Spec : Prop :=
  ∀ n, P17442898027388169033.a n = A152891 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17442898027388169033.correct : P17442898027388169033.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152891] [A152891.P17442898027388169033.f2, A152891.P17442898027388169033.f1, A152891.P17442898027388169033.a, A152891.P4537449102752213754.a] [A001906, A001906.P15149022156944616941.a, A122367, A122367.P7867433205098725434.a]

end A152891

/-! ## A152891.P6291369570168547113

`A007382(Δ[n²])-n`
-/

namespace A152891.P6291369570168547113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007382 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - (n : ℤ)

end

end A152891.P6291369570168547113

namespace A152891

/-- `A007382(Δ[n²])-n` -/
def P6291369570168547113.Spec : Prop :=
  ∀ n, P6291369570168547113.a n = A152891 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P6291369570168547113.correct : P6291369570168547113.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A152891] [A152891.P6291369570168547113.f1, A152891.P6291369570168547113.a, A152891.P4537449102752213754.a] [A001906, A001906.P15149022156944616941.a, A007382, A007382.P16939889780261268150.f1, A007382.P16939889780261268150.a]

end A152891

/-!
# A152892: Period 5: repeat [0, 3, 1, 0, 1].

The programs for A152892, the canonical program `A152892.P2209733439396059113` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152892 has offset 0).

The definition of A152892 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152892.P2209733439396059113

`(n^3+2*n²)%5`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152892

/-- `(n^3+2*n²)%5` -/
def P2209733439396059113.Spec : Prop :=
  ∀ n, (P2209733439396059113.a n : ℤ) = A152892 n

theorem P2209733439396059113.correct : P2209733439396059113.Spec := by
  intro n
  simp only [A152892]

end A152892

/-!
# A152893: Periodic sequence [3, 3, 0, 0, 4] of period 5.

The programs for A152893, the canonical program `A152893.P5642528443472986350` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152893 has offset 0).

The definition of A152893 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A152893.P5642528443472986350

`a(n-5)` with `a(0)=3, a(1)=3, a(2)=0, a(3)=0, a(4)=4`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152893

/-- `a(n-5)` -/
def P5642528443472986350.Spec : Prop :=
  ∀ n, (P5642528443472986350.a n : ℤ) = A152893 n

theorem P5642528443472986350.correct : P5642528443472986350.Spec := by
  intro n
  simp only [A152893]

end A152893

/-!
# A152894: Periodic sequence [0,0,1,4,0] of period 5.

The programs for A152894, the canonical program `A152894.P931151844369638608` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152894 has offset 0).

The definition of A152894 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152894.P931151844369638608

`(n^3-n)%5`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152894

/-- `(n^3-n)%5` -/
def P931151844369638608.Spec : Prop :=
  ∀ n, P931151844369638608.a n = A152894 n

theorem P931151844369638608.correct : P931151844369638608.Spec := by
  intro n
  simp only [A152894]

end A152894

/-!
# A152895: Partial sums of A152891.

The programs for A152895, the canonical program `A152895.P879316683197725997` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152895 has offset 1).

The definition of A152895 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152895.P5528820133745039344

`A001906(n+2)-A000217(n+2)`
-/

namespace A152895.P5528820133745039344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 (n + 2) - A000217 (n + 2)

end

end A152895.P5528820133745039344

namespace A152895

/-- `A001906(n+2)-A000217(n+2)` -/
def P5528820133745039344.Spec : Prop :=
  ∀ n, P5528820133745039344.a n = A152895 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5528820133745039344.correct : P5528820133745039344.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152895] [A152895.P5528820133745039344.a, A152895.P879316683197725997.a] [A000217, A000217.P10269402890581615239.a, A001906, A001906.P15149022156944616941.a]

end A152895

/-! ## A152895.P15637348501811278273

`ogf((2x-x^2)/(1-6x+13x^2-13x^3+6x^4-x^5))`
-/

namespace A152895.P15637348501811278273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -1] [1, -6, 13, -13, 6, -1] n

end

end A152895.P15637348501811278273

namespace A152895

/-- `ogf((2x-x^2)/(1-6x+13x^2-13x^3+6x^4-x^5))` -/
def P15637348501811278273.Spec : Prop :=
  ∀ n, P15637348501811278273.a n = A152895 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15637348501811278273.correct : P15637348501811278273.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152895, Nat.add_sub_cancel, A152895.P15637348501811278273.a, A152895.P879316683197725997.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A152895

/-! ## A152895.P879316683197725997

`6*a(n-1)-13*a(n-2)+13*a(n-3)-6*a(n-4)+a(n-5)` with `a(0)=0, a(1)=2, a(2)=11, a(3)=40, a(4)=123`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152895

/-- `6*a(n-1)-13*a(n-2)+13*a(n-3)-6*a(n-4)+a(n-5)` -/
def P879316683197725997.Spec : Prop :=
  ∀ n, P879316683197725997.a n = A152895 (n + 1)

theorem P879316683197725997.correct : P879316683197725997.Spec := by
  intro n
  simp only [A152895, Nat.add_sub_cancel]

end A152895

/-! ## A152895.P13293754412567201742

`∑[3*a(n-1)+n+1-a(n-2)]` with `a(0)=0, a(1)=2`
-/

namespace A152895.P13293754412567201742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  3 * f1 (n - 1) + ((n + 1 : ℤ) - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152895.P13293754412567201742

namespace A152895

/-- `∑[3*a(n-1)+n+1-a(n-2)]` -/
def P13293754412567201742.Spec : Prop :=
  ∀ n, P13293754412567201742.a n = A152895 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13293754412567201742.correct : P13293754412567201742.Spec := by
  sequence_tactic Tactics.keepers_merged [A152895] [A152895.P13293754412567201742.f1, A152895.P13293754412567201742.a, A152895.P879316683197725997.a] []

end A152895

/-! ## A152895.P16896739841478329401

`∑[∑[A035508(n)]]`
-/

namespace A152895.P16896739841478329401
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035508 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152895.P16896739841478329401

namespace A152895

/-- `∑[∑[A035508(n)]]` -/
def P16896739841478329401.Spec : Prop :=
  ∀ n, P16896739841478329401.a n = A152895 (n + 1)

end A152895

/-! ## A152895.P12046627919534887323

`∑[A152891(n+1)]`
-/

namespace A152895.P12046627919534887323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152891 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152895.P12046627919534887323

namespace A152895

/-- `∑[A152891(n+1)]` -/
def P12046627919534887323.Spec : Prop :=
  ∀ n, P12046627919534887323.a n = A152895 (n + 1)

end A152895

/-! ## A152895.P14934943709787804259

`∑[∑[A333599(2*n)]]`
-/

namespace A152895.P14934943709787804259
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333599 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152895.P14934943709787804259

namespace A152895

/-- `∑[∑[A333599(2*n)]]` -/
def P14934943709787804259.Spec : Prop :=
  ∀ n, P14934943709787804259.a n = A152895 (n + 1)

end A152895

/-! ## A152895.P17807305591525730580

`∑[A280523(n+1)-1]`
-/

namespace A152895.P17807305591525730580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280523 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152895.P17807305591525730580

namespace A152895

/-- `∑[A280523(n+1)-1]` -/
def P17807305591525730580.Spec : Prop :=
  ∀ n, P17807305591525730580.a n = A152895 (n + 1)

end A152895

/-! ## A152895.P7816689258445864193

`∑[A215004(2*n)-1]`
-/

namespace A152895.P7816689258445864193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215004 (2 * n) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152895.P7816689258445864193

namespace A152895

/-- `∑[A215004(2*n)-1]` -/
def P7816689258445864193.Spec : Prop :=
  ∀ n, P7816689258445864193.a n = A152895 (n + 1)

end A152895

/-! ## A152895.P13638817417485161097

`∑[A048575(n)-(n+2)]`
-/

namespace A152895.P13638817417485161097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048575 n - (n + 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152895.P13638817417485161097

namespace A152895

/-- `∑[A048575(n)-(n+2)]` -/
def P13638817417485161097.Spec : Prop :=
  ∀ n, P13638817417485161097.a n = A152895 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13638817417485161097.correct : P13638817417485161097.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152895] [A152895.P13638817417485161097.f1, A152895.P13638817417485161097.a, A152895.P879316683197725997.a] [A048575, A048575.P12938457523830492032.a]

end A152895

/-! ## A152895.P10693339373012668180

`∑[A001911(2*n)-n]`
-/

namespace A152895.P10693339373012668180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001911 (2 * n) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152895.P10693339373012668180

namespace A152895

/-- `∑[A001911(2*n)-n]` -/
def P10693339373012668180.Spec : Prop :=
  ∀ n, P10693339373012668180.a n = A152895 (n + 1)

end A152895

/-! ## A152895.P10855007488562580406

`A001924(2*n)-∑[n]`
-/

namespace A152895.P10855007488562580406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001924 (2 * n) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A152895.P10855007488562580406

namespace A152895

/-- `A001924(2*n)-∑[n]` -/
def P10855007488562580406.Spec : Prop :=
  ∀ n, P10855007488562580406.a n = A152895 (n + 1)

end A152895

/-! ## A152895.P11643303637255515983

`∑[∑[A249450(n+1)+1]]`
-/

namespace A152895.P11643303637255515983
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249450 (n + 1) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152895.P11643303637255515983

namespace A152895

/-- `∑[∑[A249450(n+1)+1]]` -/
def P11643303637255515983.Spec : Prop :=
  ∀ n, P11643303637255515983.a n = A152895 (n + 1)

end A152895

/-! ## A152895.P1531015995109596046

`∑[∑[A001906(n+1)-1]]`
-/

namespace A152895.P1531015995109596046
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 (n + 1) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152895.P1531015995109596046

namespace A152895

/-- `∑[∑[A001906(n+1)-1]]` -/
def P1531015995109596046.Spec : Prop :=
  ∀ n, P1531015995109596046.a n = A152895 (n + 1)

end A152895

/-! ## A152895.P10915177512150841414

`∑[∑[A088305(n+1)-1]]`
-/

namespace A152895.P10915177512150841414
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088305 (n + 1) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152895.P10915177512150841414

namespace A152895

/-- `∑[∑[A088305(n+1)-1]]` -/
def P10915177512150841414.Spec : Prop :=
  ∀ n, P10915177512150841414.a n = A152895 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P10915177512150841414.correct : P10915177512150841414.Spec := by
  sequence_tactic Tactics.window7_closers_references [A152895] [A152895.P10915177512150841414.f2, A152895.P10915177512150841414.f1, A152895.P10915177512150841414.a, A152895.P879316683197725997.a] [A088305, A088305.P15158109030213123408.a]

end A152895

/-! ## A152895.P4008939083644875811

`∑[∑[A052925(n+1)-2]]`
-/

namespace A152895.P4008939083644875811
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052925 (n + 1) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152895.P4008939083644875811

namespace A152895

/-- `∑[∑[A052925(n+1)-2]]` -/
def P4008939083644875811.Spec : Prop :=
  ∀ n, P4008939083644875811.a n = A152895 (n + 1)

end A152895

/-! ## A152895.P1079739578861744927

`∑[∑[A000071(2*(n+1))]]`
-/

namespace A152895.P1079739578861744927
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (2 * (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152895.P1079739578861744927

namespace A152895

/-- `∑[∑[A000071(2*(n+1))]]` -/
def P1079739578861744927.Spec : Prop :=
  ∀ n, P1079739578861744927.a n = A152895 (n + 1)

end A152895

/-! ## A152895.P10494667206990885949

`∑[A215006(2*n+1)-1]`
-/

namespace A152895.P10494667206990885949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215006 (2 * n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152895.P10494667206990885949

namespace A152895

/-- `∑[A215006(2*n+1)-1]` -/
def P10494667206990885949.Spec : Prop :=
  ∀ n, P10494667206990885949.a n = A152895 (n + 1)

end A152895

/-! ## A152895.P1735400289322190371

`∑[A027941(n+1)-(n+1)]`
-/

namespace A152895.P1735400289322190371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027941 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152895.P1735400289322190371

namespace A152895

/-- `∑[A027941(n+1)-(n+1)]` -/
def P1735400289322190371.Spec : Prop :=
  ∀ n, P1735400289322190371.a n = A152895 (n + 1)

end A152895

/-! ## A152895.P15507211725058226024

`A344004(2*n+1)+∑[n]`
-/

namespace A152895.P15507211725058226024
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344004 (2 * n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A152895.P15507211725058226024

namespace A152895

/-- `A344004(2*n+1)+∑[n]` -/
def P15507211725058226024.Spec : Prop :=
  ∀ n, P15507211725058226024.a n = A152895 (n + 1)

end A152895

/-!
# A152896: a=b=c=0;c(n)=c+n+a;b(n)=b+n+c;a(n)=a+n+b.

The programs for A152896, the canonical program `A152896.P8645147443961009285` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152896 has offset 1).

The definition of A152896 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152896.P3547728545741345020

`ogf((3x-3x^2+x^3)/(1-6x+12x^2-11x^3+5x^4-x^5))`
-/

namespace A152896.P3547728545741345020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, -3, 1] [1, -6, 12, -11, 5, -1] n

end

end A152896.P3547728545741345020

namespace A152896

/-- `ogf((3x-3x^2+x^3)/(1-6x+12x^2-11x^3+5x^4-x^5))` -/
def P3547728545741345020.Spec : Prop :=
  ∀ n, P3547728545741345020.a n = A152896 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3547728545741345020.correct : P3547728545741345020.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A152896, Nat.add_sub_cancel, A152896.P3547728545741345020.a, A152896.P8645147443961009285.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A152896

/-! ## A152896.P8645147443961009285

`6*a(n-1)-12*a(n-2)+11*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=0, a(1)=3, a(2)=15, a(3)=55, a(4)=183`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152896

/-- `6*a(n-1)-12*a(n-2)+11*a(n-3)-5*a(n-4)+a(n-5)` -/
def P8645147443961009285.Spec : Prop :=
  ∀ n, P8645147443961009285.a n = A152896 (n + 1)

theorem P8645147443961009285.correct : P8645147443961009285.Spec := by
  intro n
  simp only [A152896, Nat.add_sub_cancel]

end A152896

/-! ## A152896.P6990978205528405638

`∑[∑[A124820(n)]-1]`
-/

namespace A152896.P6990978205528405638
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124820 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152896.P6990978205528405638

namespace A152896

/-- `∑[∑[A124820(n)]-1]` -/
def P6990978205528405638.Spec : Prop :=
  ∀ n, P6990978205528405638.a n = A152896 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6990978205528405638.correct : P6990978205528405638.Spec := by
  sequence_tactic Tactics.window7_closers_references [A152896] [A152896.P6990978205528405638.f2, A152896.P6990978205528405638.f1, A152896.P6990978205528405638.a, A152896.P8645147443961009285.a] [A124820, A124820.P16344321044411149499.a]

end A152896

/-! ## A152896.P6462313644792790456

`∑[Δ[A052544(n)]-1]`
-/

namespace A152896.P6462313644792790456
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052544 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152896.P6462313644792790456

namespace A152896

/-- `∑[Δ[A052544(n)]-1]` -/
def P6462313644792790456.Spec : Prop :=
  ∀ n, P6462313644792790456.a n = A152896 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6462313644792790456.correct : P6462313644792790456.Spec := by
  sequence_tactic Tactics.window7_closers_references [A152896] [A152896.P6462313644792790456.f2, A152896.P6462313644792790456.f1, A152896.P6462313644792790456.a, A152896.P8645147443961009285.a] [A052544, A052544.P1124143424389382204.a]

end A152896

/-! ## A152896.P5657589792051590607

`∑[A052529(n+1)-1]`
-/

namespace A152896.P5657589792051590607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052529 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152896.P5657589792051590607

namespace A152896

/-- `∑[A052529(n+1)-1]` -/
def P5657589792051590607.Spec : Prop :=
  ∀ n, P5657589792051590607.a n = A152896 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5657589792051590607.correct : P5657589792051590607.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152896] [A152896.P5657589792051590607.f1, A152896.P5657589792051590607.a, A152896.P8645147443961009285.a] [A052529, A052529.P3626985701074363706.a]

end A152896

/-! ## A152896.P11930718825737385056

`A052544(n+1)-(n+2)`
-/

namespace A152896.P11930718825737385056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052544 (n + 1) - (n + 2 : ℤ)

end

end A152896.P11930718825737385056

namespace A152896

/-- `A052544(n+1)-(n+2)` -/
def P11930718825737385056.Spec : Prop :=
  ∀ n, P11930718825737385056.a n = A152896 (n + 1)

end A152896

/-! ## A152896.P944836552269111693

`A204200(n+3)-(n+2)`
-/

namespace A152896.P944836552269111693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204200 (n + 3) - (n + 2 : ℤ)

end

end A152896.P944836552269111693

namespace A152896

/-- `A204200(n+3)-(n+2)` -/
def P944836552269111693.Spec : Prop :=
  ∀ n, P944836552269111693.a n = A152896 (n + 1)

end A152896

/-! ## A152896.P9440234098542063037

`A077868(3*n)-(n+1)`
-/

namespace A152896.P9440234098542063037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077868 (3 * n) - (n + 1 : ℤ)

end

end A152896.P9440234098542063037

namespace A152896

/-- `A077868(3*n)-(n+1)` -/
def P9440234098542063037.Spec : Prop :=
  ∀ n, P9440234098542063037.a n = A152896 (n + 1)

end A152896

/-! ## A152896.P5627487273532799923

`∑[Δ[A000930(3*n)]-1]`
-/

namespace A152896.P5627487273532799923
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000930 (3 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152896.P5627487273532799923

namespace A152896

/-- `∑[Δ[A000930(3*n)]-1]` -/
def P5627487273532799923.Spec : Prop :=
  ∀ n, P5627487273532799923.a n = A152896 (n + 1)

end A152896

/-! ## A152896.P5402802101783900928

`A000930(3*(n+1))-(n+2)`
-/

namespace A152896.P5402802101783900928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000930 (3 * (n + 1)) - (n + 2 : ℤ)

end

end A152896.P5402802101783900928

namespace A152896

/-- `A000930(3*(n+1))-(n+2)` -/
def P5402802101783900928.Spec : Prop :=
  ∀ n, P5402802101783900928.a n = A152896 (n + 1)

end A152896

/-! ## A152896.P5556473608192505832

`A068921(3*n+2)-(n+2)`
-/

namespace A152896.P5556473608192505832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068921 (3 * n + 2) - (n + 2 : ℤ)

end

end A152896.P5556473608192505832

namespace A152896

/-- `A068921(3*n+2)-(n+2)` -/
def P5556473608192505832.Spec : Prop :=
  ∀ n, P5556473608192505832.a n = A152896 (n + 1)

end A152896

/-! ## A152896.P13426852114351513336

`A078012(3*(n+2))-(n+2)`
-/

namespace A152896.P13426852114351513336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078012 (3 * (n + 2)) - (n + 2 : ℤ)

end

end A152896.P13426852114351513336

namespace A152896

/-- `A078012(3*(n+2))-(n+2)` -/
def P13426852114351513336.Spec : Prop :=
  ∀ n, P13426852114351513336.a n = A152896 (n + 1)

end A152896

/-! ## A152896.P7341472864878056232

`∑[record[A000930(A014682(n))-1]]`
-/

namespace A152896.P7341472864878056232
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000930 (A014682 n).toNat - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152896.P7341472864878056232

namespace A152896

/-- `∑[record[A000930(A014682(n))-1]]` -/
def P7341472864878056232.Spec : Prop :=
  ∀ n, P7341472864878056232.a n = A152896 (n + 1)

end A152896

/-! ## A152896.P17021063056823072095

`A000217(n+1)+A152897(n+1)-A124820(n)`
-/

namespace A152896.P17021063056823072095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) + (A152897 (n + 1) - A124820 n)

end

end A152896.P17021063056823072095

namespace A152896

/-- `A000217(n+1)+A152897(n+1)-A124820(n)` -/
def P17021063056823072095.Spec : Prop :=
  ∀ n, P17021063056823072095.a n = A152896 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P17021063056823072095.correct : P17021063056823072095.Spec := by
  sequence_tactic Tactics.window7_closers_references [A152896] [A152896.P17021063056823072095.a, A152896.P8645147443961009285.a] [A000217, A000217.P10269402890581615239.a, A124820, A124820.P16344321044411149499.a, A152897, A152897.P14755639083398514386.a]

end A152896

/-! ## A152896.P5108872682426266671

`A350498(n+2)-(A350498(n+1)+A124820(n))`
-/

namespace A152896.P5108872682426266671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350498 (n + 2) - (A350498 (n + 1) + A124820 n)

end

end A152896.P5108872682426266671

namespace A152896

/-- `A350498(n+2)-(A350498(n+1)+A124820(n))` -/
def P5108872682426266671.Spec : Prop :=
  ∀ n, P5108872682426266671.a n = A152896 (n + 1)

end A152896

/-!
# A152897: Partial sums of A152896.

The programs for A152897, the canonical program `A152897.P14755639083398514386` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152897 has offset 1).

The definition of A152897 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A152897.P3555190508109593416

`ogf((3x-3x^2+x^3)/(1-7x+18x^2-23x^3+16x^4-6x^5+x^6))`
-/

namespace A152897.P3555190508109593416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, -3, 1] [1, -7, 18, -23, 16, -6, 1] n

end

end A152897.P3555190508109593416

namespace A152897

/-- `ogf((3x-3x^2+x^3)/(1-7x+18x^2-23x^3+16x^4-6x^5+x^6))` -/
def P3555190508109593416.Spec : Prop :=
  ∀ n, P3555190508109593416.a n = A152897 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P3555190508109593416.correct : P3555190508109593416.Spec := by
  sequence_tactic Tactics.window7_closers_references [A152897] [A152897.P3555190508109593416.a, A152897.P14755639083398514386.a] [A000217, A000217.P10269402890581615239.a, A124820, A124820.P16344321044411149499.a]

end A152897

/-! ## A152897.P14755639083398514386

`A124820(n+1)-A000217(n+2)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A152897

/-- `A124820(n+1)-A000217(n+2)` -/
def P14755639083398514386.Spec : Prop :=
  ∀ n, P14755639083398514386.a n = A152897 (n + 1)

theorem P14755639083398514386.correct : P14755639083398514386.Spec := by
  intro n
  simp only [A152897, Nat.add_sub_cancel]

end A152897

/-! ## A152897.P7780958785323227678

`∑[A152896(n+1)]`
-/

namespace A152897.P7780958785323227678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152896 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152897.P7780958785323227678

namespace A152897

/-- `∑[A152896(n+1)]` -/
def P7780958785323227678.Spec : Prop :=
  ∀ n, P7780958785323227678.a n = A152897 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7780958785323227678.correct : P7780958785323227678.Spec := by
  sequence_tactic Tactics.window7_closers_references [A152897] [A152897.P7780958785323227678.f1, A152897.P7780958785323227678.a, A152897.P14755639083398514386.a] [A000217, A000217.P10269402890581615239.a, A124820, A124820.P16344321044411149499.a, A152896, A152896.P8645147443961009285.a]

end A152897

/-! ## A152897.P7498097588828844347

`∑[∑[∑[A124820(n)]-1]]`
-/

namespace A152897.P7498097588828844347
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124820 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152897.P7498097588828844347

namespace A152897

/-- `∑[∑[∑[A124820(n)]-1]]` -/
def P7498097588828844347.Spec : Prop :=
  ∀ n, P7498097588828844347.a n = A152897 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P7498097588828844347.correct : P7498097588828844347.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A152897] [A152897.P7498097588828844347.f3, A152897.P7498097588828844347.f2, A152897.P7498097588828844347.f1, A152897.P7498097588828844347.a, A152897.P14755639083398514386.a] [A000217, A000217.P10269402890581615239.a, A124820, A124820.P16344321044411149499.a]

end A152897

/-! ## A152897.P4110784878907858378

`∑[∑[Δ[A052544(n)]-1]]`
-/

namespace A152897.P4110784878907858378
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052544 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152897.P4110784878907858378

namespace A152897

/-- `∑[∑[Δ[A052544(n)]-1]]` -/
def P4110784878907858378.Spec : Prop :=
  ∀ n, P4110784878907858378.a n = A152897 (n + 1)

end A152897

/-! ## A152897.P13707806067352128519

`∑[∑[A052529(n+1)-1]]`
-/

namespace A152897.P13707806067352128519
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052529 (n + 1) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152897.P13707806067352128519

namespace A152897

/-- `∑[∑[A052529(n+1)-1]]` -/
def P13707806067352128519.Spec : Prop :=
  ∀ n, P13707806067352128519.a n = A152897 (n + 1)

end A152897

/-! ## A152897.P13642814244015085144

`∑[A052544(n+1)-(n+2)]`
-/

namespace A152897.P13642814244015085144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052544 (n + 1) - (n + 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152897.P13642814244015085144

namespace A152897

/-- `∑[A052544(n+1)-(n+2)]` -/
def P13642814244015085144.Spec : Prop :=
  ∀ n, P13642814244015085144.a n = A152897 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13642814244015085144.correct : P13642814244015085144.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152897] [A152897.P13642814244015085144.f1, A152897.P13642814244015085144.a, A152897.P14755639083398514386.a] [A000217, A000217.P10269402890581615239.a, A052544, A052544.P1124143424389382204.a, A124820, A124820.P16344321044411149499.a]

end A152897

/-! ## A152897.P16393094260825106727

`∑[A204200(n+3)-(n+2)]`
-/

namespace A152897.P16393094260825106727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204200 (n + 3) - (n + 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152897.P16393094260825106727

namespace A152897

/-- `∑[A204200(n+3)-(n+2)]` -/
def P16393094260825106727.Spec : Prop :=
  ∀ n, P16393094260825106727.a n = A152897 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16393094260825106727.correct : P16393094260825106727.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152897] [A152897.P16393094260825106727.f1, A152897.P16393094260825106727.a, A152897.P14755639083398514386.a] [A000217, A000217.P10269402890581615239.a, A124820, A124820.P16344321044411149499.a, A204200, A204200.P4868367341528002322.a]

end A152897

/-! ## A152897.P1571355713282490686

`∑[∑[A068921(3*n+1)-1]]`
-/

namespace A152897.P1571355713282490686
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068921 (3 * n + 1) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152897.P1571355713282490686

namespace A152897

/-- `∑[∑[A068921(3*n+1)-1]]` -/
def P1571355713282490686.Spec : Prop :=
  ∀ n, P1571355713282490686.a n = A152897 (n + 1)

end A152897

/-! ## A152897.P2096338194761488627

`∑[∑[∑[A000930(3*n+1)]-1]]`
-/

namespace A152897.P2096338194761488627
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000930 (3 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A152897.P2096338194761488627

namespace A152897

/-- `∑[∑[∑[A000930(3*n+1)]-1]]` -/
def P2096338194761488627.Spec : Prop :=
  ∀ n, P2096338194761488627.a n = A152897 (n + 1)

end A152897

/-! ## A152897.P17078292989442402386

`A350498(n+2)-A052529(n+1)`
-/

namespace A152897.P17078292989442402386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350498 (n + 2) - A052529 (n + 1)

end

end A152897.P17078292989442402386

namespace A152897

/-- `A350498(n+2)-A052529(n+1)` -/
def P17078292989442402386.Spec : Prop :=
  ∀ n, P17078292989442402386.a n = A152897 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17078292989442402386.correct : P17078292989442402386.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152897] [A152897.P17078292989442402386.a, A152897.P14755639083398514386.a] [A000217, A000217.P10269402890581615239.a, A052529, A052529.P3626985701074363706.a, A124820, A124820.P16344321044411149499.a, A350498, A350498.P4000467962181187595.a]

end A152897

/-! ## A152897.P1973877731741002936

`A048585(3*n)-A167614(n+1)`
-/

namespace A152897.P1973877731741002936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048585 (3 * n) - A167614 (n + 1)

end

end A152897.P1973877731741002936

namespace A152897

/-- `A048585(3*n)-A167614(n+1)` -/
def P1973877731741002936.Spec : Prop :=
  ∀ n, P1973877731741002936.a n = A152897 (n + 1)

end A152897

/-! ## A152897.P10892488377140931250

`A350498(n+2)+A052544(n)-A052544(n+1)`
-/

namespace A152897.P10892488377140931250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350498 (n + 2) + (A052544 n - A052544 (n + 1))

end

end A152897.P10892488377140931250

namespace A152897

/-- `A350498(n+2)+A052544(n)-A052544(n+1)` -/
def P10892488377140931250.Spec : Prop :=
  ∀ n, P10892488377140931250.a n = A152897 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10892488377140931250.correct : P10892488377140931250.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152897] [A152897.P10892488377140931250.a, A152897.P14755639083398514386.a] [A000217, A000217.P10269402890581615239.a, A052544, A052544.P1124143424389382204.a, A124820, A124820.P16344321044411149499.a, A350498, A350498.P4000467962181187595.a, A052529, A052529.P3626985701074363706.a]

end A152897

/-! ## A152897.P5748368007019049206

`A350498(n+2)-(A350498(n+1)+A000217(n+1))`
-/

namespace A152897.P5748368007019049206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350498 (n + 2) - (A350498 (n + 1) + A000217 (n + 1))

end

end A152897.P5748368007019049206

namespace A152897

/-- `A350498(n+2)-(A350498(n+1)+A000217(n+1))` -/
def P5748368007019049206.Spec : Prop :=
  ∀ n, P5748368007019049206.a n = A152897 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5748368007019049206.correct : P5748368007019049206.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A152897] [A152897.P5748368007019049206.a, A152897.P14755639083398514386.a] [A000217, A000217.P10269402890581615239.a, A124820, A124820.P16344321044411149499.a, A350498, A350498.P4000467962181187595.a, A052529, A052529.P3626985701074363706.a]

end A152897

/-!
# A152898: Periodic sequence [1,4,0,0,0] of period 5.

The programs for A152898, the canonical program `A152898.P11641314756728566120` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A152898 has offset 0).

The definition of A152898 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A152898.P11641314756728566120

`C(3+n, 3)%5`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A152898

/-- `C(3+n, 3)%5` -/
def P11641314756728566120.Spec : Prop :=
  ∀ n, (P11641314756728566120.a n : ℤ) = A152898 n

theorem P11641314756728566120.correct : P11641314756728566120.Spec := by
  intro n
  simp only [A152898]

end A152898

/-!
# A152899: Triangular numbers t such that (t-1)/2, (t+1)/2, 2t-1 or 2t+1 is prime.

The programs for A152899, there is no canonical definition to state claims against.
-/

/-! ## A152899.P7187148056912831718

`A000217(lt[A011653(3*n+4), A003987(2*(n+2))])`
-/

namespace A152899.P7187148056912831718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011653 (3 * n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003987 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A152899.P7187148056912831718

/-! ## A152899.P4209301440426341826

`A000217(lt[A121434(n), A121424(2*n+1)])`
-/

namespace A152899.P4209301440426341826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121434 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121424 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A152899.P4209301440426341826

/-! ## A152899.P9695231729931304901

`eq[A016371(n), A051910(n)]`
-/

namespace A152899.P9695231729931304901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016371 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051910 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A152899.P9695231729931304901

/-! ## A152899.P14860641396976122316

`eq[A016371(n), A068607(n)]`
-/

namespace A152899.P14860641396976122316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016371 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068607 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A152899.P14860641396976122316

