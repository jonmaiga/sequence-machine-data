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
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C012
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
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
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C022
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.Generated.bitwise_constants_references
import Tactics.Generated.keepers_merged
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.unfold_ring
import Tactics.Generated.window7_closers_references
import Tactics.common_recurrence
import Tactics.generating_function
import Tactics.recursion_induction
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A193800: Least m > 0 such that (n+m)^2 - m^2 (= n^2 + 2*m*n) is a square.

The programs for A193800, the canonical program `A193800.P16961136329685736535` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193800 has offset 1).

The definition of A193800 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193800.P14245129880158249388

`(A379705(1+n)-(n+1))/2`
-/

namespace A193800.P14245129880158249388
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A379705 (1 + n) - (n + 1 : ℤ) : ℚ) / 2

end

end A193800.P14245129880158249388

namespace A193800

/-- `(A379705(1+n)-(n+1))/2` -/
def P14245129880158249388.Spec : Prop :=
  ∀ n, P14245129880158249388.a n = (A193800 (n + 1) : ℚ)

end A193800

/-! ## A193800.P10810441159068244220

`(4*(n+1))%A067722(2*(n+1))`
-/

namespace A193800.P10810441159068244220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (4 * (n + 1) : ℤ) (A067722 (2 * (n + 1)))

end

end A193800.P10810441159068244220

namespace A193800

/-- `(4*(n+1))%A067722(2*(n+1))` -/
def P10810441159068244220.Spec : Prop :=
  ∀ n, P10810441159068244220.a n = A193800 (n + 1)

end A193800

/-! ## A193800.P16961136329685736535

`A019554(A072905(2*(1+n)))`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A193800

/-- `A019554(A072905(2*(1+n)))` -/
def P16961136329685736535.Spec : Prop :=
  ∀ n, P16961136329685736535.a n = A193800 (n + 1)

theorem P16961136329685736535.correct : P16961136329685736535.Spec := by
  intro n
  simp only [A193800, Nat.add_sub_cancel]

end A193800

/-! ## A193800.P7208822858239397380

`A004526(A379705(n+1)-n)`
-/

namespace A193800.P7208822858239397380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A379705 (n + 1) - (n : ℤ)).toNat

end

end A193800.P7208822858239397380

namespace A193800

/-- `A004526(A379705(n+1)-n)` -/
def P7208822858239397380.Spec : Prop :=
  ∀ n, P7208822858239397380.a n = A193800 (n + 1)

end A193800

/-! ## A193800.P1491764592436829689

`A300076(A379705(n+1)-(n+1))`
-/

namespace A193800.P1491764592436829689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300076 (A379705 (n + 1) - (n + 1 : ℤ)).toNat

end

end A193800.P1491764592436829689

namespace A193800

/-- `A300076(A379705(n+1)-(n+1))` -/
def P1491764592436829689.Spec : Prop :=
  ∀ n, P1491764592436829689.a n = A193800 (n + 1)

end A193800

/-! ## A193800.P3139314425821587098

`A019554(2*(n+1))+A007913(2*(n+1))`
-/

namespace A193800.P3139314425821587098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019554 (2 * (n + 1)) + A007913 (2 * (n + 1))

end

end A193800.P3139314425821587098

namespace A193800

/-- `A019554(2*(n+1))+A007913(2*(n+1))` -/
def P3139314425821587098.Spec : Prop :=
  ∀ n, P3139314425821587098.a n = A193800 (n + 1)

end A193800

/-! ## A193800.P7689416686396435183

`A072905(2*(n+1))-A254732(2*(n+1))`
-/

namespace A193800.P7689416686396435183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072905 (2 * (n + 1)) - A254732 (2 * (n + 1))

end

end A193800.P7689416686396435183

namespace A193800

/-- `A072905(2*(n+1))-A254732(2*(n+1))` -/
def P7689416686396435183.Spec : Prop :=
  ∀ n, P7689416686396435183.a n = A193800 (n + 1)

end A193800

/-! ## A193800.P410564014277381856

`A254732(2*(n+1))/A000188(2*(n+1))`
-/

namespace A193800.P410564014277381856
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A254732 (2 * (n + 1)) : ℚ) / (A000188 (2 * (n + 1)) : ℚ)

end

end A193800.P410564014277381856

namespace A193800

/-- `A254732(2*(n+1))/A000188(2*(n+1))` -/
def P410564014277381856.Spec : Prop :=
  ∀ n, P410564014277381856.a n = (A193800 (n + 1) : ℚ)

end A193800

/-! ## A193800.P16713987692370165771

`gcd(A072905(2*n+2), A254732(2*n+2))`
-/

namespace A193800.P16713987692370165771
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A072905 (2 * n + 2)) (A254732 (2 * n + 2))

end

end A193800.P16713987692370165771

namespace A193800

/-- `gcd(A072905(2*n+2), A254732(2*n+2))` -/
def P16713987692370165771.Spec : Prop :=
  ∀ n, (P16713987692370165771.a n : ℤ) = A193800 (n + 1)

end A193800

/-! ## A193800.P6637081586851688059

`(A000188(2*(n+1))+1)*A007913(2*(n+1))`
-/

namespace A193800.P6637081586851688059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000188 (2 * (n + 1)) + 1) * A007913 (2 * (n + 1))

end

end A193800.P6637081586851688059

namespace A193800

/-- `(A000188(2*(n+1))+1)*A007913(2*(n+1))` -/
def P6637081586851688059.Spec : Prop :=
  ∀ n, P6637081586851688059.a n = A193800 (n + 1)

end A193800

/-! ## A193800.P15180461768899810039

`A072905(2*(n+1))/(A000188(2*(n+1))+1)`
-/

namespace A193800.P15180461768899810039
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A072905 (2 * (n + 1)) : ℚ) / (A000188 (2 * (n + 1)) + 1 : ℚ)

end

end A193800.P15180461768899810039

namespace A193800

/-- `A072905(2*(n+1))/(A000188(2*(n+1))+1)` -/
def P15180461768899810039.Spec : Prop :=
  ∀ n, P15180461768899810039.a n = (A193800 (n + 1) : ℚ)

end A193800

/-! ## A193800.P5005550814895576149

`A072905(2*(n+1))/(A057918(2*(n+1))+2)`
-/

namespace A193800.P5005550814895576149
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A072905 (2 * (n + 1)) : ℚ) / (A057918 (2 * (n + 1)) + 2 : ℚ)

end

end A193800.P5005550814895576149

namespace A193800

/-- `A072905(2*(n+1))/(A057918(2*(n+1))+2)` -/
def P5005550814895576149.Spec : Prop :=
  ∀ n, P5005550814895576149.a n = (A193800 (n + 1) : ℚ)

end A193800

/-! ## A193800.P15862458478094299617

`A019554(2*(n+1))+2*(n+1)/A008833(2*(n+1))`
-/

namespace A193800.P15862458478094299617
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A019554 (2 * (n + 1)) : ℚ) + (2 * (n + 1) : ℚ) / (A008833 (2 * (n + 1)) : ℚ)

end

end A193800.P15862458478094299617

namespace A193800

/-- `A019554(2*(n+1))+2*(n+1)/A008833(2*(n+1))` -/
def P15862458478094299617.Spec : Prop :=
  ∀ n, P15862458478094299617.a n = (A193800 (n + 1) : ℚ)

end A193800

/-! ## A193800.P943927563167001350

`A007913(2*(n+1))*A020725(A000188(2*(n+1)))`
-/

namespace A193800.P943927563167001350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (2 * (n + 1)) * A020725 (A000188 (2 * (n + 1))).toNat

end

end A193800.P943927563167001350

namespace A193800

/-- `A007913(2*(n+1))*A020725(A000188(2*(n+1)))` -/
def P943927563167001350.Spec : Prop :=
  ∀ n, P943927563167001350.a n = A193800 (n + 1)

end A193800

/-! ## A193800.P1451537155914652785

`A019554(2*(n+1))+A019554(2*(n+1))/A000188(2*(n+1))`
-/

namespace A193800.P1451537155914652785
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A019554 (2 * (n + 1)) : ℚ) + (A019554 (2 * (n + 1)) : ℚ) / (A000188 (2 * (n + 1)) : ℚ)

end

end A193800.P1451537155914652785

namespace A193800

/-- `A019554(2*(n+1))+A019554(2*(n+1))/A000188(2*(n+1))` -/
def P1451537155914652785.Spec : Prop :=
  ∀ n, P1451537155914652785.a n = (A193800 (n + 1) : ℚ)

end A193800

/-! ## A193800.P11381406850087519428

`A019554(2*(n+1))+gcd(A019554(2*(n+1)), A056135(2*(n+1)))`
-/

namespace A193800.P11381406850087519428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019554 (2 * (n + 1)) + (Int.gcd (A019554 (2 * (n + 1))) (A056135 (2 * (n + 1))) : ℤ)

end

end A193800.P11381406850087519428

namespace A193800

/-- `A019554(2*(n+1))+gcd(A019554(2*(n+1)), A056135(2*(n+1)))` -/
def P11381406850087519428.Spec : Prop :=
  ∀ n, P11381406850087519428.a n = A193800 (n + 1)

end A193800

/-!
# A193801: Semiprimes in Gica-Panaitopol recursion A193298.

The programs for A193801, there is no canonical definition to state claims against.
-/

/-! ## A193801.P16865250000709455909

`filter[A193299(n+1), A064911(#)]`
-/

namespace A193801.P16865250000709455909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193299 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A193801.P16865250000709455909

/-! ## A193801.P14946214463724526898

`∩[A001358(n+1), A193299(n+1)]`
-/

namespace A193801.P14946214463724526898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193299 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193801.P14946214463724526898

/-! ## A193801.P9265520305643196950

`∩[A088707(n+1)-1, A193299(n+1)]`
-/

namespace A193801.P9265520305643196950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088707 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193299 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193801.P9265520305643196950

/-! ## A193801.P16655401832342696782

`∩[A023443(A088707(n+1)), A193299(n+1)]`
-/

namespace A193801.P16655401832342696782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A088707 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193299 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193801.P16655401832342696782

/-! ## A193801.P10156765314807752777

`A001358(∑[A322320(A032157(n))])`
-/

namespace A193801.P10156765314807752777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322320 (A032157 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A193801.P10156765314807752777

/-!
# A193802: Length of optimal Wichmann rulers.

The programs for A193802, there is no canonical definition to state claims against.
-/

/-! ## A193802.P11824348606611119523

`∩[A004137(1+n), A289761(n+2)]`
-/

namespace A193802.P11824348606611119523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004137 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289761 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193802.P11824348606611119523

/-! ## A193802.P12311663915801386967

`∩[A090864(n+1), A289761(n+2)]`
-/

namespace A193802.P12311663915801386967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090864 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289761 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193802.P12311663915801386967

/-! ## A193802.P8267254981585534987

`record[gcd(A004137(n+3), A289761(n+2))]`
-/

namespace A193802.P8267254981585534987
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A004137 (n + 3)) (A289761 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A193802.P8267254981585534987

/-! ## A193802.P6278467141694108279

`∩[A004137(n+1), A289873(n+2)+2+n]`
-/

namespace A193802.P6278467141694108279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004137 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289873 (n + 2) + 2 + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193802.P6278467141694108279

/-! ## A193802.P16079130868992052647

`∩[A090864(n+1), A289873(n+2)+2+n]`
-/

namespace A193802.P16079130868992052647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090864 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289873 (n + 2) + 2 + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193802.P16079130868992052647

/-!
# A193803: Length of perfect Wichmann rulers.

The programs for A193803, there is no canonical definition to state claims against.
-/

/-! ## A193803.P9843694049429024248

`∑[A243129(A107429(n+1)+A107429(n+4))]`
-/

namespace A193803.P9843694049429024248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243129 (A107429 (n + 1) + A107429 (n + 4)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193803.P9843694049429024248

/-! ## A193803.P10460250961461765747

`∑[A083349(∏[A101479(n)])]`
-/

namespace A193803.P10460250961461765747
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101479 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083349 (∏ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193803.P10460250961461765747

/-! ## A193803.P6801276568790910237

`∑[A231343(∏[A101479(n)])]`
-/

namespace A193803.P6801276568790910237
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101479 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231343 (∏ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193803.P6801276568790910237

/-!
# A193804: Square array read by antidiagonals: S(n,k) = n - A193805(n,k).

The programs for A193804, there is no canonical definition to state claims against.
-/

/-! ## A193804.P2132040947202300933

`row(n)-col(n)+1-A193805(C(row(n)-col(n)+1+col(n)+1-1, 2)+col(n)+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A193804.P2132040947202300933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1 - A193805 (Nat.choose ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1 + (SequenceMachineLib.triCol n + 1 : ℤ) - 1).toNat 2 + (SequenceMachineLib.triCol n + 1))

end

end A193804.P2132040947202300933

/-! ## A193804.P7060283123455105479

`A025660(A198066(n+1)+A198067(n+1)+n)`
-/

namespace A193804.P7060283123455105479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025660 (A198066 (n + 1) + (A198067 (n + 1) + (n : ℤ))).toNat

end

end A193804.P7060283123455105479

/-! ## A193804.P5366905081112901582

`A025669(A198066(n+1)+A198067(n+1)+n)`
-/

namespace A193804.P5366905081112901582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025669 (A198066 (n + 1) + (A198067 (n + 1) + (n : ℤ))).toNat

end

end A193804.P5366905081112901582

/-! ## A193804.P3107309831891100313

`A004736(n+1)-(A198067(n+1)+A198066(n+1))`
-/

namespace A193804.P3107309831891100313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1) - (A198067 (n + 1) + A198066 (n + 1))

end

end A193804.P3107309831891100313

/-! ## A193804.P14435677800367243831

`sqrt(A055461(n+1))-(A198067(n+1)+A198066(n+1))`
-/

namespace A193804.P14435677800367243831
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A055461 (n + 1) : ℝ) - (A198067 (n + 1) + A198066 (n + 1) : ℝ)

end

end A193804.P14435677800367243831

/-! ## A193804.P6089172440769934747

`A000005(A130321(n))-(A198067(n+1)+A198066(n+1))`
-/

namespace A193804.P6089172440769934747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A130321 n).toNat - (A198067 (n + 1) + A198066 (n + 1))

end

end A193804.P6089172440769934747

/-! ## A193804.P17503843008234588661

`A002260(A038722(n+1))-(A198067(n+1)+A198066(n+1))`
-/

namespace A193804.P17503843008234588661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (A038722 (n + 1)).toNat - (A198067 (n + 1) + A198066 (n + 1))

end

end A193804.P17503843008234588661

/-! ## A193804.P10460586379196801352

`C(comp[∑[n]]-n, 2)-n-A193805(n+1)`
-/

namespace A193804.P10460586379196801352
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ) - A193805 (n + 1)

end

end A193804.P10460586379196801352

/-! ## A193804.P2838044711550841262

`A025660(A193805(n+1)+n)`
-/

namespace A193804.P2838044711550841262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025660 (A193805 (n + 1) + (n : ℤ)).toNat

end

end A193804.P2838044711550841262

/-! ## A193804.P16210011691651119056

`A025669(A193805(n+1)+n)`
-/

namespace A193804.P16210011691651119056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025669 (A193805 (n + 1) + (n : ℤ)).toNat

end

end A193804.P16210011691651119056

/-!
# A193805: Square array read by antidiagonals: S(n,k) is the number of m which are prime to n and are not strong divisors of k.

The programs for A193805, there is no canonical definition to state claims against.
-/

/-! ## A193805.P9076105165515221163

`C(comp[∑[n]]-n, 2)-(A193804(n+1)+n)`
-/

namespace A193805.P9076105165515221163
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (A193804 (n + 1) + (n : ℤ))

end

end A193805.P9076105165515221163

/-! ## A193805.P15251576110274892724

`A193592(A193804(1+n)+n)`
-/

namespace A193805.P15251576110274892724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 (A193804 (1 + n) + (n : ℤ)).toNat

end

end A193805.P15251576110274892724

/-! ## A193805.P9161779983158866047

`A193739(A193804(1+n)+n)`
-/

namespace A193805.P9161779983158866047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193739 (A193804 (1 + n) + (n : ℤ)).toNat

end

end A193805.P9161779983158866047

/-! ## A193805.P13839602509124375479

`A004736(A193804(n+1)+1+n)`
-/

namespace A193805.P13839602509124375479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (A193804 (n + 1) + 1 + (n : ℤ)).toNat

end

end A193805.P13839602509124375479

/-! ## A193805.P7219456871560269148

`A025581(A193804(n+1)+n)+1`
-/

namespace A193805.P7219456871560269148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (A193804 (n + 1) + (n : ℤ)).toNat + 1

end

end A193805.P7219456871560269148

/-! ## A193805.P2625723169237767091

`A198067(n+1)+A198066(n+1)`
-/

namespace A193805.P2625723169237767091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198067 (n + 1) + A198066 (n + 1)

end

end A193805.P2625723169237767091

/-! ## A193805.P5431765741226145340

`sqrt(A055461(n+1))-A193804(n+1)`
-/

namespace A193805.P5431765741226145340
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A055461 (n + 1) : ℝ) - (A193804 (n + 1) : ℝ)

end

end A193805.P5431765741226145340

/-! ## A193805.P14958969028571093634

`A005555(A025581(n)-A193804(n+1))`
-/

namespace A193805.P14958969028571093634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005555 (A025581 n - A193804 (n + 1)).toNat

end

end A193805.P14958969028571093634

/-! ## A193805.P13960972612625671372

`A001057(A099375(n))-A193804(n+1)`
-/

namespace A193805.P13960972612625671372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (A099375 n).toNat - A193804 (n + 1)

end

end A193805.P13960972612625671372

/-! ## A193805.P8704835146057607603

`A000005(A130321(n))-A193804(n+1)`
-/

namespace A193805.P8704835146057607603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A130321 n).toNat - A193804 (n + 1)

end

end A193805.P8704835146057607603

/-!
# A193807: Smallest positive integer k such that n*k^2 + 1 is a prime.

The programs for A193807, there is no canonical definition to state claims against.
-/

/-! ## A193807.P9290267625969256451

`A085099(n+1)^A146457(A053000(n))`
-/

namespace A193807.P9290267625969256451
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A085099 (n + 1) : ℚ) ^ (A146457 (A053000 n).toNat : ℤ)

end

end A193807.P9290267625969256451

/-! ## A193807.P10203090118066132050

`A085099(n+1)^A014963(A301131(n))`
-/

namespace A193807.P10203090118066132050
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A085099 (n + 1) : ℚ) ^ (A014963 (A301131 n).toNat : ℤ)

end

end A193807.P10203090118066132050

/-! ## A193807.P14946028318768254572

`A085099(n+1)^A152656(A171882(n))`
-/

namespace A193807.P14946028318768254572
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A085099 (n + 1) : ℚ) ^ (A152656 (A171882 n).toNat : ℤ)

end

end A193807.P14946028318768254572

/-! ## A193807.P9014774060968810854

`A085099(n+1)^A000213(A331126(n))`
-/

namespace A193807.P9014774060968810854
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A085099 (n + 1) : ℚ) ^ (A000213 (A331126 n).toNat : ℤ)

end

end A193807.P9014774060968810854

/-! ## A193807.P1747690213990510807

`A085099(n+1)^A136462(A333901(n))`
-/

namespace A193807.P1747690213990510807
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A085099 (n + 1) : ℚ) ^ (A136462 (A333901 n).toNat : ℤ)

end

end A193807.P1747690213990510807

/-!
# A193813: Least k such that n^n + k + 1 is a prime.

The programs for A193813, there is no canonical definition to state claims against.
-/

/-! ## A193813.P3352239040386929958

`A098682(n+1)-(n+1)^(n+1)-1`
-/

namespace A193813.P3352239040386929958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098682 (n + 1) - ((n + 1) ^ (n + 1) : ℤ) - 1

end

end A193813.P3352239040386929958

/-! ## A193813.P10814103645963740334

`A074966(1+n)-1`
-/

namespace A193813.P10814103645963740334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074966 (1 + n) - 1

end

end A193813.P10814103645963740334

/-! ## A193813.P5174125779805793658

`A023443(A074966(n+1))`
-/

namespace A193813.P5174125779805793658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A074966 (n + 1)).toNat

end

end A193813.P5174125779805793658

/-!
# A193814: Least k such that n! + k + 1 is a prime.

The programs for A193814, there is no canonical definition to state claims against.
-/

/-! ## A193814.P9321095038489333654

`A033932(n)-1`
-/

namespace A193814.P9321095038489333654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033932 n - 1

end

end A193814.P9321095038489333654

/-! ## A193814.P11203520921549071882

`xor(1, A033932(char[1]+n))`
-/

namespace A193814.P11203520921549071882
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A033932 ((if ∃ j, f1 j = n then 1 else 0) + n))

end

end A193814.P11203520921549071882

/-! ## A193814.P9458502299678408722

`floor(acot(n+1)*A245695(n+1))`
-/

namespace A193814.P9458502299678408722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (n + 1 : ℝ) * (A245695 (n + 1) : ℝ)⌋

end

end A193814.P9458502299678408722

/-! ## A193814.P141492899354740103

`A004442(A033932(n))`
-/

namespace A193814.P141492899354740103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A033932 n).toNat

end

end A193814.P141492899354740103

/-! ## A193814.P741059855537048176

`A023444(A033932(n)+1)`
-/

namespace A193814.P741059855537048176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A033932 n + 1).toNat

end

end A193814.P741059855537048176

/-! ## A193814.P17872071452943888482

`A046666(A033932(n)+1)`
-/

namespace A193814.P17872071452943888482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046666 (A033932 n + 1).toNat

end

end A193814.P17872071452943888482

/-! ## A193814.P10746598595349387174

`A097141(A033932(n)+1)`
-/

namespace A193814.P10746598595349387174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097141 (A033932 n + 1).toNat

end

end A193814.P10746598595349387174

/-! ## A193814.P11218299662553641420

`A249744(A033932(n)+1)`
-/

namespace A193814.P11218299662553641420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249744 (A033932 n + 1).toNat

end

end A193814.P11218299662553641420

/-! ## A193814.P12846908459207193113

`A004524(2*A033932(n))`
-/

namespace A193814.P12846908459207193113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (2 * A033932 n).toNat

end

end A193814.P12846908459207193113

/-! ## A193814.P7897938008029115436

`and(A002446(n), A033932(n))`
-/

namespace A193814.P7897938008029115436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A002446 n) (A033932 n)

end

end A193814.P7897938008029115436

/-! ## A193814.P8247203200420271933

`and(A005367(n), A033932(n))`
-/

namespace A193814.P8247203200420271933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A005367 n) (A033932 n)

end

end A193814.P8247203200420271933

/-! ## A193814.P2703151320913211973

`and(A033932(n), A286778(n))`
-/

namespace A193814.P2703151320913211973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A033932 n) (A286778 n)

end

end A193814.P2703151320913211973

/-! ## A193814.P2200574071477343004

`and(A033932(n), A056453(n+1))`
-/

namespace A193814.P2200574071477343004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A033932 n) (A056453 (n + 1))

end

end A193814.P2200574071477343004

/-! ## A193814.P8691579114149829097

`and(A033932(n), A143960(n+1))`
-/

namespace A193814.P8691579114149829097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A033932 n) (A143960 (n + 1))

end

end A193814.P8691579114149829097

/-! ## A193814.P7216693024746315391

`and(A033932(n), A170940(n+1))`
-/

namespace A193814.P7216693024746315391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A033932 n) (A170940 (n + 1))

end

end A193814.P7216693024746315391

/-! ## A193814.P1765530577162775186

`and(A033932(n), A183977(n+1))`
-/

namespace A193814.P1765530577162775186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A033932 n) (A183977 (n + 1))

end

end A193814.P1765530577162775186

/-! ## A193814.P4716456944993022324

`and(A033932(n), A208902(n+1))`
-/

namespace A193814.P4716456944993022324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A033932 n) (A208902 (n + 1))

end

end A193814.P4716456944993022324

/-! ## A193814.P12840602780194128059

`and(A033932(n), A228038(n+2))`
-/

namespace A193814.P12840602780194128059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A033932 n) (A228038 (n + 2))

end

end A193814.P12840602780194128059

/-! ## A193814.P11765472278592418393

`and(A033932(n), A158525(n+4))`
-/

namespace A193814.P11765472278592418393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A033932 n) (A158525 (n + 4))

end

end A193814.P11765472278592418393

/-!
# A193815: Triangular array: the fusion of polynomial sequences P and Q given by p(n,x) = x^n + x^(n-1) + ... + x+1 and q(n,x)=(x+1)^n.

The programs for A193815, the canonical program `A193815.P7985766465809158235` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193815 has offset 0).

The definition of A193815 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193815.P7985766465809158235

`T(n-1,k)+2*T(n-1,k-1)-T(n-2,k-1)-T(row(n)-2, col(n)-2)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=3, a(5)=2`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A193815

/-- `T(n-1,k)+2*T(n-1,k-1)-T(n-2,k-1)-T(row(n)-2, col(n)-2)` -/
def P7985766465809158235.Spec : Prop :=
  ∀ n, P7985766465809158235.a n = A193815 n

theorem P7985766465809158235.correct : P7985766465809158235.Spec := by
  intro n
  simp only [A193815]

end A193815

/-! ## A193815.P5316667200252324406

`A153861(C(row(n)+1, 2)+row(n)-col(n))`
-/

namespace A193815.P5316667200252324406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153861 ((Nat.choose (SequenceMachineLib.triRow n + 1) 2 : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))).toNat

end

end A193815.P5316667200252324406

namespace A193815

/-- `A153861(C(row(n)+1, 2)+row(n)-col(n))` -/
def P5316667200252324406.Spec : Prop :=
  ∀ n, P5316667200252324406.a n = A193815 n

end A193815

/-! ## A193815.P16385600805812449106

`C(row(n), col(n))+T(n-1,k-1)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A193815.P16385600805812449106
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) + SequenceMachineLib.triUpLeft a n

end

end A193815.P16385600805812449106

namespace A193815

/-- `C(row(n), col(n))+T(n-1,k-1)` -/
def P16385600805812449106.Spec : Prop :=
  ∀ n, (P16385600805812449106.a n : ℤ) = A193815 n

end A193815

/-! ## A193815.P5175215093679867584

`T(1, T(n-1,k+1))+T(n-1,k-1)+T(n-1,k)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1`
-/

namespace A193815.P5175215093679867584
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 1] fun n a =>
  SequenceMachineLib.triAt a 1 ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n

end

end A193815.P5175215093679867584

namespace A193815

/-- `T(1, T(n-1,k+1))+T(n-1,k-1)+T(n-1,k)` -/
def P5175215093679867584.Spec : Prop :=
  ∀ n, (P5175215093679867584.a n : ℤ) = A193815 n

end A193815

/-! ## A193815.P7432691225405465662

`T(1, col(n+2))+T(n-1,k-1)+T(n-1,k)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A193815.P7432691225405465662
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  SequenceMachineLib.triAt a 1 (SequenceMachineLib.triCol (n + 2) : ℤ) + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n

end

end A193815.P7432691225405465662

namespace A193815

/-- `T(1, col(n+2))+T(n-1,k-1)+T(n-1,k)` -/
def P7432691225405465662.Spec : Prop :=
  ∀ n, (P7432691225405465662.a n : ℤ) = A193815 n

end A193815

/-! ## A193815.P1880232207076900770

`A007318(n)+T(n-1,k-1)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A193815.P1880232207076900770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  A007318 n + SequenceMachineLib.triUpLeft a n

end

end A193815.P1880232207076900770

namespace A193815

/-- `A007318(n)+T(n-1,k-1)` -/
def P1880232207076900770.Spec : Prop :=
  ∀ n, P1880232207076900770.a n = A193815 n

end A193815

/-! ## A193815.P13812833308656194788

`A074909(n)-char[∑[n+2]]`
-/

namespace A193815.P13812833308656194788
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A193815.P13812833308656194788

namespace A193815

/-- `A074909(n)-char[∑[n+2]]` -/
def P13812833308656194788.Spec : Prop :=
  ∀ n, P13812833308656194788.a n = A193815 n

end A193815

/-! ## A193815.P4321122665098054980

`A193818(n)/A130321(n)`
-/

namespace A193815.P4321122665098054980
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193818 n : ℚ) / (A130321 n : ℚ)

end

end A193815.P4321122665098054980

namespace A193815

/-- `A193818(n)/A130321(n)` -/
def P4321122665098054980.Spec : Prop :=
  ∀ n, P4321122665098054980.a n = (A193815 n : ℚ)

end A193815

/-! ## A193815.P12377440765464689058

`A074909(abs(n-A127648(n)))`
-/

namespace A193815.P12377440765464689058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 |(n : ℤ) - A127648 n|.toNat

end

end A193815.P12377440765464689058

namespace A193815

/-- `A074909(abs(n-A127648(n)))` -/
def P12377440765464689058.Spec : Prop :=
  ∀ n, P12377440765464689058.a n = A193815 n

end A193815

/-! ## A193815.P8434438556298452075

`A198321(n+1)+A198321(n)`
-/

namespace A193815.P8434438556298452075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198321 (n + 1) + A198321 n

end

end A193815.P8434438556298452075

namespace A193815

/-- `A198321(n+1)+A198321(n)` -/
def P8434438556298452075.Spec : Prop :=
  ∀ n, P8434438556298452075.a n = A193815 n

end A193815

/-! ## A193815.P14753983247907322694

`A007318(A080036(n)-A131843(n))`
-/

namespace A193815.P14753983247907322694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (A080036 n - A131843 n).toNat

end

end A193815.P14753983247907322694

namespace A193815

/-- `A007318(A080036(n)-A131843(n))` -/
def P14753983247907322694.Spec : Prop :=
  ∀ n, P14753983247907322694.a n = A193815 n

end A193815

/-! ## A193815.P304552962491913861

`A051597(A028310(n))-A007318(n+1)`
-/

namespace A193815.P304552962491913861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051597 (A028310 n).toNat - A007318 (n + 1)

end

end A193815.P304552962491913861

namespace A193815

/-- `A051597(A028310(n))-A007318(n+1)` -/
def P304552962491913861.Spec : Prop :=
  ∀ n, P304552962491913861.a n = A193815 n

end A193815

/-! ## A193815.P3825849619916602179

`A199011(n)+A074909(n)-A007318(n+1)`
-/

namespace A193815.P3825849619916602179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199011 n + A074909 n - A007318 (n + 1)

end

end A193815.P3825849619916602179

namespace A193815

/-- `A199011(n)+A074909(n)-A007318(n+1)` -/
def P3825849619916602179.Spec : Prop :=
  ∀ n, P3825849619916602179.a n = A193815 n

end A193815

/-! ## A193815.P11532765201138886631

`A057428(n)+A074909(n)-A057428(A025581(n))`
-/

namespace A193815.P11532765201138886631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n + (A074909 n - A057428 (A025581 n).toNat)

end

end A193815.P11532765201138886631

namespace A193815

/-- `A057428(n)+A074909(n)-A057428(A025581(n))` -/
def P11532765201138886631.Spec : Prop :=
  ∀ n, P11532765201138886631.a n = A193815 n

end A193815

/-!
# A193816: Triangular array: the fusion of polynomial sequences P and Q given by p(n,x) = x^n + x^(n-1) + ... + x+1 and q(n,x) = (x+2)^n.

The programs for A193816, the canonical program `A193816.P10883640994125487666` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193816 has offset 0).

The definition of A193816 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193816.P10883640994125487666

`T(n-1,k)+3*T(n-1,k-1)-T(n-2,k-1)-2*T(row(n)-2, col(n)-2)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=1, a(4)=5, a(5)=6`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A193816

/-- `T(n-1,k)+3*T(n-1,k-1)-T(n-2,k-1)-2*T(row(n)-2, col(n)-2)` -/
def P10883640994125487666.Spec : Prop :=
  ∀ n, P10883640994125487666.a n = A193816 n

theorem P10883640994125487666.correct : P10883640994125487666.Spec := by
  intro n
  simp only [A193816]

end A193816

/-! ## A193816.P13211586873865539970

`A193844(n)-char[∑[n+2]]`
-/

namespace A193816.P13211586873865539970
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193844 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A193816.P13211586873865539970

namespace A193816

/-- `A193844(n)-char[∑[n+2]]` -/
def P13211586873865539970.Spec : Prop :=
  ∀ n, P13211586873865539970.a n = A193816 n

end A193816

/-! ## A193816.P10423045843738188651

`A193817(A002378(n)%A080036(n))`
-/

namespace A193816.P10423045843738188651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193817 (Int.tmod (A002378 n) (A080036 n)).toNat

end

end A193816.P10423045843738188651

namespace A193816

/-- `A193817(A002378(n)%A080036(n))` -/
def P10423045843738188651.Spec : Prop :=
  ∀ n, P10423045843738188651.a n = A193816 n

end A193816

/-! ## A193816.P13618821948474413070

`A193817(A061579(n))`
-/

namespace A193816.P13618821948474413070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193817 (A061579 n).toNat

end

end A193816.P13618821948474413070

namespace A193816

/-- `A193817(A061579(n))` -/
def P13618821948474413070.Spec : Prop :=
  ∀ n, P13618821948474413070.a n = A193816 n

end A193816

/-!
# A193817: Mirror of the triangle A193816.

The programs for A193817, the canonical program `A193817.P18037568751353263642` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193817 has offset 0).

The definition of A193817 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193817.P18037568751353263642

`3*T(n-1,k)+T(n-1,k-1)-2*T(n-2,k)-T(n-2,k-1)` with `a(0)=1, a(1)=2, a(2)=1, a(3)=6, a(4)=5`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A193817

/-- `3*T(n-1,k)+T(n-1,k-1)-2*T(n-2,k)-T(n-2,k-1)` -/
def P18037568751353263642.Spec : Prop :=
  ∀ n, P18037568751353263642.a n = A193817 n

theorem P18037568751353263642.correct : P18037568751353263642.Spec := by
  intro n
  simp only [A193817]

end A193817

/-! ## A193817.P1828744462460618391

`T(1, col(n))+T(n-1,k-1)+2*T(n-1,k)` with `a(0)=1, a(1)=2, a(2)=1`
-/

namespace A193817.P1828744462460618391
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1] fun n a =>
  SequenceMachineLib.triAt a 1 (SequenceMachineLib.triCol n : ℤ) + SequenceMachineLib.triUpLeft a n + 2 * SequenceMachineLib.triUp a n

end

end A193817.P1828744462460618391

namespace A193817

/-- `T(1, col(n))+T(n-1,k-1)+2*T(n-1,k)` -/
def P1828744462460618391.Spec : Prop :=
  ∀ n, (P1828744462460618391.a n : ℤ) = A193817 n

end A193817

/-! ## A193817.P10736294829757046318

`A038207(n)+T(n-1,k)` with `a(0)=1, a(1)=2`
-/

namespace A193817.P10736294829757046318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A038207 n + SequenceMachineLib.triUp a n

end

end A193817.P10736294829757046318

namespace A193817

/-- `A038207(n)+T(n-1,k)` -/
def P10736294829757046318.Spec : Prop :=
  ∀ n, P10736294829757046318.a n = A193817 n

end A193817

/-! ## A193817.P5731786631964494789

`A193845(n)-char[∑[n+1]]`
-/

namespace A193817.P5731786631964494789
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193845 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A193817.P5731786631964494789

namespace A193817

/-- `A193845(n)-char[∑[n+1]]` -/
def P5731786631964494789.Spec : Prop :=
  ∀ n, P5731786631964494789.a n = A193817 n

end A193817

/-! ## A193817.P14940633730507708577

`xor(A073424(n), A193845(n))`
-/

namespace A193817.P14940633730507708577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A073424 n) (A193845 n)

end

end A193817.P14940633730507708577

namespace A193817

/-- `xor(A073424(n), A193845(n))` -/
def P14940633730507708577.Spec : Prop :=
  ∀ n, P14940633730507708577.a n = A193817 n

end A193817

/-! ## A193817.P15257923120932342850

`abs(A073423(n)-A193845(n))`
-/

namespace A193817.P15257923120932342850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A073423 n - A193845 n|

end

end A193817.P15257923120932342850

namespace A193817

/-- `abs(A073423(n)-A193845(n))` -/
def P15257923120932342850.Spec : Prop :=
  ∀ n, P15257923120932342850.a n = A193817 n

end A193817

/-! ## A193817.P17431464603374305880

`A193816(A061579(n))`
-/

namespace A193817.P17431464603374305880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193816 (A061579 n).toNat

end

end A193817.P17431464603374305880

namespace A193817

/-- `A193816(A061579(n))` -/
def P17431464603374305880.Spec : Prop :=
  ∀ n, P17431464603374305880.a n = A193817 n

end A193817

/-!
# A193818: Triangular array: the fusion of polynomial sequences P and Q given by p(n,x) = x^n + x^(n-1) + ... + x+1 and q(n,x)=(2x+1)^n.

The programs for A193818, the canonical program `A193818.P4467454936685229032` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193818 has offset 0).

The definition of A193818 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193818.P4467454936685229032

`2*T(n-1,k)+2*T(n-1,k-1)-2*T(n-2,k-1)-T(row(n)-2, col(n)-2)` with `a(0)=1, a(1)=2, a(2)=1, a(3)=4, a(4)=6, a(5)=2`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A193818

/-- `2*T(n-1,k)+2*T(n-1,k-1)-2*T(n-2,k-1)-T(row(n)-2, col(n)-2)` -/
def P4467454936685229032.Spec : Prop :=
  ∀ n, P4467454936685229032.a n = A193818 n

theorem P4467454936685229032.correct : P4467454936685229032.Spec := by
  intro n
  simp only [A193818]

end A193818

/-! ## A193818.P16338801807144082207

`A038207(n)+T(n-1,k-1)` with `a(0)=1, a(1)=2, a(2)=1`
-/

namespace A193818.P16338801807144082207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 1] fun n a =>
  A038207 n + SequenceMachineLib.triUpLeft a n

end

end A193818.P16338801807144082207

namespace A193818

/-- `A038207(n)+T(n-1,k-1)` -/
def P16338801807144082207.Spec : Prop :=
  ∀ n, P16338801807144082207.a n = A193818 n

end A193818

/-! ## A193818.P13473296662528459710

`T(n-1,k-1)+abs(A065109(n))` with `a(0)=1, a(1)=2, a(2)=1`
-/

namespace A193818.P13473296662528459710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 1] fun n a =>
  SequenceMachineLib.triUpLeft a n + |A065109 n|

end

end A193818.P13473296662528459710

namespace A193818

/-- `T(n-1,k-1)+abs(A065109(n))` -/
def P13473296662528459710.Spec : Prop :=
  ∀ n, P13473296662528459710.a n = A193818 n

end A193818

/-! ## A193818.P5806606790696861627

`A115068(n+1)-char[∑[n+2]]`
-/

namespace A193818.P5806606790696861627
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115068 (n + 1) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A193818.P5806606790696861627

namespace A193818

/-- `A115068(n+1)-char[∑[n+2]]` -/
def P5806606790696861627.Spec : Prop :=
  ∀ n, P5806606790696861627.a n = A193818 n

end A193818

/-! ## A193818.P15021330171054768678

`2^(row(n)-col(n))*A193815(n)`
-/

namespace A193818.P15021330171054768678
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) * (A193815 n : ℚ)

end

end A193818.P15021330171054768678

namespace A193818

/-- `2^(row(n)-col(n))*A193815(n)` -/
def P15021330171054768678.Spec : Prop :=
  ∀ n, P15021330171054768678.a n = (A193818 n : ℚ)

end A193818

/-! ## A193818.P1362525847201267007

`A130321(n)*A193815(n)`
-/

namespace A193818.P1362525847201267007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130321 n * A193815 n

end

end A193818.P1362525847201267007

namespace A193818

/-- `A130321(n)*A193815(n)` -/
def P1362525847201267007.Spec : Prop :=
  ∀ n, P1362525847201267007.a n = A193818 n

end A193818

/-! ## A193818.P2012749681268302721

`A000079(A025581(n))*A193815(n)`
-/

namespace A193818.P2012749681268302721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A025581 n).toNat * A193815 n

end

end A193818.P2012749681268302721

namespace A193818

/-- `A000079(A025581(n))*A193815(n)` -/
def P2012749681268302721.Spec : Prop :=
  ∀ n, P2012749681268302721.a n = A193818 n

end A193818

/-! ## A193818.P3481801133794451556

`A059268(A061579(n))*A193815(n)`
-/

namespace A193818.P3481801133794451556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 (A061579 n).toNat * A193815 n

end

end A193818.P3481801133794451556

namespace A193818

/-- `A059268(A061579(n))*A193815(n)` -/
def P3481801133794451556.Spec : Prop :=
  ∀ n, P3481801133794451556.a n = A193818 n

end A193818

/-! ## A193818.P12419796983064482265

`A011782(A004736(n+1))*A193815(n)`
-/

namespace A193818.P12419796983064482265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A004736 (n + 1)).toNat * A193815 n

end

end A193818.P12419796983064482265

namespace A193818

/-- `A011782(A004736(n+1))*A193815(n)` -/
def P12419796983064482265.Spec : Prop :=
  ∀ n, P12419796983064482265.a n = A193818 n

end A193818

/-! ## A193818.P6845372801666814843

`A115068(A028310(Δ[A002262(n)]+n))`
-/

namespace A193818.P6845372801666814843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115068 (A028310 (f1 (n + 1) - f1 n + (n : ℤ)).toNat).toNat

end

end A193818.P6845372801666814843

namespace A193818

/-- `A115068(A028310(Δ[A002262(n)]+n))` -/
def P6845372801666814843.Spec : Prop :=
  ∀ n, P6845372801666814843.a n = A193818 n

end A193818

/-! ## A193818.P8905427989474787101

`A193819(A061579(n))`
-/

namespace A193818.P8905427989474787101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193819 (A061579 n).toNat

end

end A193818.P8905427989474787101

namespace A193818

/-- `A193819(A061579(n))` -/
def P8905427989474787101.Spec : Prop :=
  ∀ n, P8905427989474787101.a n = A193818 n

end A193818

/-! ## A193818.P8078342679051850311

`A130321(n)*A153861(A061579(n))`
-/

namespace A193818.P8078342679051850311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130321 n * A153861 (A061579 n).toNat

end

end A193818.P8078342679051850311

namespace A193818

/-- `A130321(n)*A153861(A061579(n))` -/
def P8078342679051850311.Spec : Prop :=
  ∀ n, P8078342679051850311.a n = A193818 n

end A193818

/-!
# A193819: Mirror of the triangle A193818.

The programs for A193819, the canonical program `A193819.P13992698779734118928` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193819 has offset 0).

The definition of A193819 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193819.P13992698779734118928

`2*T(n-1,k)+2*T(n-1,k-1)-T(n-2,k)-2*T(n-2,k-1)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=2, a(4)=6`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A193819

/-- `2*T(n-1,k)+2*T(n-1,k-1)-T(n-2,k)-2*T(n-2,k-1)` -/
def P13992698779734118928.Spec : Prop :=
  ∀ n, P13992698779734118928.a n = A193819 n

theorem P13992698779734118928.correct : P13992698779734118928.Spec := by
  intro n
  simp only [A193819]

end A193819

/-! ## A193819.P555801970233285701

`A153861(C(row(n)+1, 2)+col(n))*2^col(n)`
-/

namespace A193819.P555801970233285701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153861 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n) * (2 ^ SequenceMachineLib.triCol n : ℤ)

end

end A193819.P555801970233285701

namespace A193819

/-- `A153861(C(row(n)+1, 2)+col(n))*2^col(n)` -/
def P555801970233285701.Spec : Prop :=
  ∀ n, P555801970233285701.a n = A193819 n

end A193819

/-! ## A193819.P604787564062738064

`T(1, col(n))+T(n-1,k)+2*T(n-1,k-1)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A193819.P604787564062738064
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  SequenceMachineLib.triAt a 1 (SequenceMachineLib.triCol n : ℤ) + SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n

end

end A193819.P604787564062738064

namespace A193819

/-- `T(1, col(n))+T(n-1,k)+2*T(n-1,k-1)` -/
def P604787564062738064.Spec : Prop :=
  ∀ n, (P604787564062738064.a n : ℤ) = A193819 n

end A193819

/-! ## A193819.P1670519419295788354

`A153861(n)*2^col(n)`
-/

namespace A193819.P1670519419295788354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153861 n * (2 ^ SequenceMachineLib.triCol n : ℤ)

end

end A193819.P1670519419295788354

namespace A193819

/-- `A153861(n)*2^col(n)` -/
def P1670519419295788354.Spec : Prop :=
  ∀ n, P1670519419295788354.a n = A193819 n

end A193819

/-! ## A193819.P7114362780429750515

`A193862(n)-char[∑[n+1]]`
-/

namespace A193819.P7114362780429750515
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193862 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A193819.P7114362780429750515

namespace A193819

/-- `A193862(n)-char[∑[n+1]]` -/
def P7114362780429750515.Spec : Prop :=
  ∀ n, P7114362780429750515.a n = A193819 n

end A193819

/-! ## A193819.P15604382937138326338

`A059268(n)*A153861(n)`
-/

namespace A193819.P15604382937138326338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A153861 n

end

end A193819.P15604382937138326338

namespace A193819

/-- `A059268(n)*A153861(n)` -/
def P15604382937138326338.Spec : Prop :=
  ∀ n, P15604382937138326338.a n = A193819 n

end A193819

/-! ## A193819.P9013395689980018076

`abs(A073423(n)-A193862(n))`
-/

namespace A193819.P9013395689980018076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A073423 n - A193862 n|

end

end A193819.P9013395689980018076

namespace A193819

/-- `abs(A073423(n)-A193862(n))` -/
def P9013395689980018076.Spec : Prop :=
  ∀ n, P9013395689980018076.a n = A193819 n

end A193819

/-! ## A193819.P16418887573409813839

`A000079(A002262(n))*A153861(n)`
-/

namespace A193819.P16418887573409813839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A002262 n).toNat * A153861 n

end

end A193819.P16418887573409813839

namespace A193819

/-- `A000079(A002262(n))*A153861(n)` -/
def P16418887573409813839.Spec : Prop :=
  ∀ n, P16418887573409813839.a n = A193819 n

end A193819

/-! ## A193819.P16562073091381634637

`A011782(A002260(n+1))*A153861(n)`
-/

namespace A193819.P16562073091381634637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A002260 (n + 1)).toNat * A153861 n

end

end A193819.P16562073091381634637

namespace A193819

/-- `A011782(A002260(n+1))*A153861(n)` -/
def P16562073091381634637.Spec : Prop :=
  ∀ n, P16562073091381634637.a n = A193819 n

end A193819

/-! ## A193819.P18297718467095563831

`A193818(A061579(n))`
-/

namespace A193819.P18297718467095563831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193818 (A061579 n).toNat

end

end A193819.P18297718467095563831

namespace A193819

/-- `A193818(A061579(n))` -/
def P18297718467095563831.Spec : Prop :=
  ∀ n, P18297718467095563831.a n = A193819 n

end A193819

/-! ## A193819.P11175148079728484064

`A059268(n)*A193815(A061579(n))`
-/

namespace A193819.P11175148079728484064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A193815 (A061579 n).toNat

end

end A193819.P11175148079728484064

namespace A193819

/-- `A059268(n)*A193815(A061579(n))` -/
def P11175148079728484064.Spec : Prop :=
  ∀ n, P11175148079728484064.a n = A193819 n

end A193819

/-! ## A193819.P13647364790139825760

`A130321(A061579(n))*A153861(n)`
-/

namespace A193819.P13647364790139825760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130321 (A061579 n).toNat * A153861 n

end

end A193819.P13647364790139825760

namespace A193819

/-- `A130321(A061579(n))*A153861(n)` -/
def P13647364790139825760.Spec : Prop :=
  ∀ n, P13647364790139825760.a n = A193819 n

end A193819

/-!
# A193820: Triangular array: the fusion of polynomial sequences P and Q given by p(n,x)=(x+1)^n and q(n,x)=x^n+x^(n-1)+...+x+1.

The programs for A193820, the canonical program `A193820.P5534930884555524075` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193820 has offset 0).

The definition of A193820 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193820.P5534930884555524075

`(Δ[row(n)]+1)*(T(n-1,k)+T(n-1,k-1))` with `a(0)=1, a(1)=1, a(2)=1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A193820

/-- `(Δ[row(n)]+1)*(T(n-1,k)+T(n-1,k-1))` -/
def P5534930884555524075.Spec : Prop :=
  ∀ n, P5534930884555524075.a n = A193820 n

theorem P5534930884555524075.correct : P5534930884555524075.Spec := by
  intro n
  simp only [A193820]

end A193820

/-! ## A193820.P4399687278392660744

`T(n-1,k)+(T(col(n)-2, T(n-1,k))+1)*T(n-1,k-1)` with `a(0)=1`
-/

namespace A193820.P4399687278392660744
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (SequenceMachineLib.triAt a ((SequenceMachineLib.triCol n : ℤ) - 2) ((SequenceMachineLib.triUp a n : ℕ) : ℤ) + 1) * SequenceMachineLib.triUpLeft a n

end

end A193820.P4399687278392660744

namespace A193820

/-- `T(n-1,k)+(T(col(n)-2, T(n-1,k))+1)*T(n-1,k-1)` -/
def P4399687278392660744.Spec : Prop :=
  ∀ n, (P4399687278392660744.a n : ℤ) = A193820 n

end A193820

/-! ## A193820.P1433218374209632005

`T(n-1,k)+(T(row(n)-2, T(n-1,k))+1)*T(n-1,k-1)` with `a(0)=1`
-/

namespace A193820.P1433218374209632005
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triUp a n : ℕ) : ℤ) + 1) * SequenceMachineLib.triUpLeft a n

end

end A193820.P1433218374209632005

namespace A193820

/-- `T(n-1,k)+(T(row(n)-2, T(n-1,k))+1)*T(n-1,k-1)` -/
def P1433218374209632005.Spec : Prop :=
  ∀ n, (P1433218374209632005.a n : ℤ) = A193820 n

end A193820

/-! ## A193820.P8081513219399953978

`T(col(n)-1, row(n)-1)+T(n-1,k-1)+T(n-1,k)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A193820.P8081513219399953978
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triCol n : ℤ) - 1) ((SequenceMachineLib.triRow n : ℤ) - 1) + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n

end

end A193820.P8081513219399953978

namespace A193820

/-- `T(col(n)-1, row(n)-1)+T(n-1,k-1)+T(n-1,k)` -/
def P8081513219399953978.Spec : Prop :=
  ∀ n, (P8081513219399953978.a n : ℤ) = A193820 n

end A193820

/-! ## A193820.P14404718034799354932

`A071919(n)+T(n,k-1)` with `a(0)=1`
-/

namespace A193820.P14404718034799354932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A071919 n + SequenceMachineLib.triLeft a n

end

end A193820.P14404718034799354932

namespace A193820

/-- `A071919(n)+T(n,k-1)` -/
def P14404718034799354932.Spec : Prop :=
  ∀ n, P14404718034799354932.a n = A193820 n

end A193820

/-! ## A193820.P15757032648873494995

`A008949(n)-T(n,k-1)` with `a(0)=1`
-/

namespace A193820.P15757032648873494995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A008949 n - SequenceMachineLib.triLeft a n

end

end A193820.P15757032648873494995

namespace A193820

/-- `A008949(n)-T(n,k-1)` -/
def P15757032648873494995.Spec : Prop :=
  ∀ n, P15757032648873494995.a n = A193820 n

end A193820

/-! ## A193820.P13049471376856140127

`A007318(n)+T(row(n), col(n)-2)` with `a(0)=1`
-/

namespace A193820.P13049471376856140127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A007318 n + SequenceMachineLib.triAt a (SequenceMachineLib.triRow n : ℤ) ((SequenceMachineLib.triCol n : ℤ) - 2)

end

end A193820.P13049471376856140127

namespace A193820

/-- `A007318(n)+T(row(n), col(n)-2)` -/
def P13049471376856140127.Spec : Prop :=
  ∀ n, P13049471376856140127.a n = A193820 n

end A193820

/-! ## A193820.P10321043751671316831

`(A071919(n)+A008949(n))/2`
-/

namespace A193820.P10321043751671316831
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A071919 n + A008949 n : ℚ) / 2

end

end A193820.P10321043751671316831

namespace A193820

/-- `(A071919(n)+A008949(n))/2` -/
def P10321043751671316831.Spec : Prop :=
  ∀ n, P10321043751671316831.a n = (A193820 n : ℚ)

end A193820

/-! ## A193820.P17744838038780483395

`A128175(A038722(n+1))`
-/

namespace A193820.P17744838038780483395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128175 (A038722 (n + 1)).toNat

end

end A193820.P17744838038780483395

namespace A193820

/-- `A128175(A038722(n+1))` -/
def P17744838038780483395.Spec : Prop :=
  ∀ n, P17744838038780483395.a n = A193820 n

end A193820

/-! ## A193820.P13928680773939365856

`A054123(A245300(n))`
-/

namespace A193820.P13928680773939365856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054123 (A245300 n).toNat

end

end A193820.P13928680773939365856

namespace A193820

/-- `A054123(A245300(n))` -/
def P13928680773939365856.Spec : Prop :=
  ∀ n, P13928680773939365856.a n = A193820 n

end A193820

/-! ## A193820.P8634974659362463963

`A032742(A071919(n)+A008949(n))`
-/

namespace A193820.P8634974659362463963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A071919 n + A008949 n).toNat

end

end A193820.P8634974659362463963

namespace A193820

/-- `A032742(A071919(n)+A008949(n))` -/
def P8634974659362463963.Spec : Prop :=
  ∀ n, P8634974659362463963.a n = A193820 n

end A193820

/-!
# A193821: Triangular array: the fusion of polynomial sequences P and Q given by p(n,x)=(x+2)^n and q(n,x)=x^n+x^(n-1)+...+x+1.

The programs for A193821, there is no canonical definition to state claims against.
-/

/-! ## A193821.P11375306611714388771

`A193822(∑[2*n]%comp[∑[n]])`
-/

namespace A193821.P11375306611714388771
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193822 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

end

end A193821.P11375306611714388771

/-!
# A193822: Mirror of the triangle A193821.

The programs for A193822, there is no canonical definition to state claims against.
-/

/-! ## A193822.P10469214439554711233

`A193821(∑[2*n]%comp[∑[n]])`
-/

namespace A193822.P10469214439554711233
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193821 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

end

end A193822.P10469214439554711233

/-!
# A193823: Triangular array: the fusion of polynomial sequences P and Q given by p(n,x)=(2x+1)^n and q(n,x)=x^n+x^(n-1)+...+x+1.

The programs for A193823, the canonical program `A193823.P13154479064043694082` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193823 has offset 0).

The definition of A193823 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9871 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193823.P13154479064043694082

`A193824(∑[2*n]%A080036(n))`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A193823

/-- `A193824(∑[2*n]%A080036(n))` -/
def P13154479064043694082.Spec : Prop :=
  ∀ n, P13154479064043694082.a n = A193823 n

theorem P13154479064043694082.correct : P13154479064043694082.Spec := by
  intro n
  simp only [A193823]

end A193823

/-! ## A193823.P9285602804066453833

`A193824(A061579(n))`
-/

namespace A193823.P9285602804066453833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193824 (A061579 n).toNat

end

end A193823.P9285602804066453833

namespace A193823

/-- `A193824(A061579(n))` -/
def P9285602804066453833.Spec : Prop :=
  ∀ n, P9285602804066453833.a n = A193823 n

end A193823

/-!
# A193824: Mirror of the triangle A193823.

The programs for A193824, the canonical program `A193824.P10577736972648302944` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193824 has offset 0).

The definition of A193824 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193824.P10577736972648302944

`(char[∑[n]]+2)*T(n-1,k)+T(n-1,k-1)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A193824

/-- `(char[∑[n]]+2)*T(n-1,k)+T(n-1,k-1)` -/
def P10577736972648302944.Spec : Prop :=
  ∀ n, (P10577736972648302944.a n : ℤ) = A193824 n

theorem P10577736972648302944.correct : P10577736972648302944.Spec := by
  intro n
  simp only [A193824]

end A193824

/-! ## A193824.P4032792233126433359

`A112626(2*n-comp[C(n+2, 2)])`
-/

namespace A193824.P4032792233126433359
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 2) 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112626 (2 * n - SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A193824.P4032792233126433359

namespace A193824

/-- `A112626(2*n-comp[C(n+2, 2)])` -/
def P4032792233126433359.Spec : Prop :=
  ∀ n, P4032792233126433359.a n = A193824 n

end A193824

/-! ## A193824.P7500798037500811789

`A193823(A061579(n))`
-/

namespace A193824.P7500798037500811789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193823 (A061579 n).toNat

end

end A193824.P7500798037500811789

namespace A193824

/-- `A193823(A061579(n))` -/
def P7500798037500811789.Spec : Prop :=
  ∀ n, P7500798037500811789.a n = A193824 n

end A193824

/-!
# A193826: Expansion of psi(x^2) * phi(x^7) / (f(-x) * f(-x^7)) in powers of x where phi(), psi(), f() are Ramanujan theta functions.

The programs for A193826, there is no canonical definition to state claims against.
-/

/-! ## A193826.P3041124723242516069

`A102314(4*n)`
-/

namespace A193826.P3041124723242516069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102314 (4 * n)

end

end A193826.P3041124723242516069

/-! ## A193826.P10539496561883324856

`A112212(4*n)`
-/

namespace A193826.P10539496561883324856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112212 (4 * n)

end

end A193826.P10539496561883324856

/-! ## A193826.P6780646888129533634

`abs(A102314(record[A257088(n)]))`
-/

namespace A193826.P6780646888129533634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A102314 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat|

end

end A193826.P6780646888129533634

/-! ## A193826.P13823654588527175893

`abs(record[A102314(A055032(n+1))])`
-/

namespace A193826.P13823654588527175893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102314 (A055032 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)|

end

end A193826.P13823654588527175893

/-!
# A193828: Even generalized pentagonal numbers.

The programs for A193828, the canonical program `A193828.P7698008167923322003` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193828 has offset 0).

The definition of A193828 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193828.P5383565851222912081

`ogf((2x+6x^2-4x^3+6x^4+2x^5)/(1-3x+5x^2-7x^3+7x^4-5x^5+3x^6-x^7))`
-/

namespace A193828.P5383565851222912081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 6, -4, 6, 2] [1, -3, 5, -7, 7, -5, 3, -1] n

end

end A193828.P5383565851222912081

namespace A193828

/-- `ogf((2x+6x^2-4x^3+6x^4+2x^5)/(1-3x+5x^2-7x^3+7x^4-5x^5+3x^6-x^7))` -/
def P5383565851222912081.Spec : Prop :=
  ∀ n, P5383565851222912081.a n = A193828 n

end A193828

/-! ## A193828.P7698008167923322003

`2*A154293(n+1)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A193828

/-- `2*A154293(n+1)` -/
def P7698008167923322003.Spec : Prop :=
  ∀ n, P7698008167923322003.a n = A193828 n

theorem P7698008167923322003.correct : P7698008167923322003.Spec := by
  intro n
  simp only [A193828]

end A193828

/-! ## A193828.P17745185137308288211

`A000217(A108752(n+1))/3`
-/

namespace A193828.P17745185137308288211
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000217 (A108752 (n + 1)).toNat : ℚ) / 3

end

end A193828.P17745185137308288211

namespace A193828

/-- `A000217(A108752(n+1))/3` -/
def P17745185137308288211.Spec : Prop :=
  ∀ n, P17745185137308288211.a n = (A193828 n : ℚ)

end A193828

/-! ## A193828.P17387654971150047159

`∑[n]+∑[gcd(4, n)%4]²`
-/

namespace A193828.P17387654971150047159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 4 n % 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

end

end A193828.P17387654971150047159

namespace A193828

/-- `∑[n]+∑[gcd(4, n)%4]²` -/
def P17387654971150047159.Spec : Prop :=
  ∀ n, (P17387654971150047159.a n : ℤ) = A193828 n

end A193828

/-! ## A193828.P997801406116752970

`C(and(3*(n+1), -3), 2)/3`
-/

namespace A193828.P997801406116752970
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (Int.land (3 * (n + 1) : ℤ) (-3)).toNat 2 : ℚ) / 3

end

end A193828.P997801406116752970

namespace A193828

/-- `C(and(3*(n+1), -3), 2)/3` -/
def P997801406116752970.Spec : Prop :=
  ∀ n, P997801406116752970.a n = (A193828 n : ℚ)

end A193828

/-! ## A193828.P5158159139260772988

`C(∑[6-a(n-2)], 2)/3` with `a(0)=1, a(1)=3`
-/

namespace A193828.P5158159139260772988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  6 - f1 (n - 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j).toNat 2 : ℚ) / 3

end

end A193828.P5158159139260772988

namespace A193828

/-- `C(∑[6-a(n-2)], 2)/3` -/
def P5158159139260772988.Spec : Prop :=
  ∀ n, P5158159139260772988.a n = (A193828 n : ℚ)

end A193828

/-! ## A193828.P13799667747513205540

`∑[n]+∑[2-a(n-2)]²` with `a(0)=0, a(1)=1`
-/

namespace A193828.P13799667747513205540
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  2 - f2 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

end

end A193828.P13799667747513205540

namespace A193828

/-- `∑[n]+∑[2-a(n-2)]²` -/
def P13799667747513205540.Spec : Prop :=
  ∀ n, P13799667747513205540.a n = A193828 n

end A193828

/-! ## A193828.P14443444626233166448

`∑[n]+(n+1-∑[n+1]%2)²`
-/

namespace A193828.P14443444626233166448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + ((n + 1 : ℤ) - (((∑ j ∈ Finset.range (n + 1), f2 j) % 2 : ℕ) : ℤ)) ^ 2

end

end A193828.P14443444626233166448

namespace A193828

/-- `∑[n]+(n+1-∑[n+1]%2)²` -/
def P14443444626233166448.Spec : Prop :=
  ∀ n, P14443444626233166448.a n = A193828 n

end A193828

/-! ## A193828.P13662202303082382397

`A069497(n+1)/3`
-/

namespace A193828.P13662202303082382397
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A069497 (n + 1) : ℚ) / 3

end

end A193828.P13662202303082382397

namespace A193828

/-- `A069497(n+1)/3` -/
def P13662202303082382397.Spec : Prop :=
  ∀ n, P13662202303082382397.a n = (A193828 n : ℚ)

end A193828

/-! ## A193828.P12235798973968357094

`∑[n]+∑[A007877(n)]²`
-/

namespace A193828.P12235798973968357094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007877 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

end

end A193828.P12235798973968357094

namespace A193828

/-- `∑[n]+∑[A007877(n)]²` -/
def P12235798973968357094.Spec : Prop :=
  ∀ n, P12235798973968357094.a n = A193828 n

end A193828

/-! ## A193828.P11479930975674243519

`A046092(n)+1-C(or(2, n), 2)`
-/

namespace A193828.P11479930975674243519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046092 n + 1 - (Nat.choose (Nat.lor 2 n) 2 : ℤ)

end

end A193828.P11479930975674243519

namespace A193828

/-- `A046092(n)+1-C(or(2, n), 2)` -/
def P11479930975674243519.Spec : Prop :=
  ∀ n, P11479930975674243519.a n = A193828 n

end A193828

/-! ## A193828.P11484620152544868335

`∑[A008706(n)]-A098180(n)²`
-/

namespace A193828.P11484620152544868335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008706 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A098180 n ^ 2

end

end A193828.P11484620152544868335

namespace A193828

/-- `∑[A008706(n)]-A098180(n)²` -/
def P11484620152544868335.Spec : Prop :=
  ∀ n, P11484620152544868335.a n = A193828 n

end A193828

/-! ## A193828.P17436976286631099587

`A000217(n)+(A021913(n)+n)²`
-/

namespace A193828.P17436976286631099587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n + (A021913 n + (n : ℤ)) ^ 2

end

end A193828.P17436976286631099587

namespace A193828

/-- `A000217(n)+(A021913(n)+n)²` -/
def P17436976286631099587.Spec : Prop :=
  ∀ n, P17436976286631099587.a n = A193828 n

end A193828

/-! ## A193828.P4643465264466786057

`2*(A045943(n)-A268539(n+1))`
-/

namespace A193828.P4643465264466786057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A045943 n - A268539 (n + 1))

end

end A193828.P4643465264466786057

namespace A193828

/-- `2*(A045943(n)-A268539(n+1))` -/
def P4643465264466786057.Spec : Prop :=
  ∀ n, P4643465264466786057.a n = A193828 n

end A193828

/-! ## A193828.P11024331475003619693

`A000217(n)+(A047481(n+1)-n)²`
-/

namespace A193828.P11024331475003619693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n + (A047481 (n + 1) - (n : ℤ)) ^ 2

end

end A193828.P11024331475003619693

namespace A193828

/-- `A000217(n)+(A047481(n+1)-n)²` -/
def P11024331475003619693.Spec : Prop :=
  ∀ n, P11024331475003619693.a n = A193828 n

end A193828

/-! ## A193828.P14731323363524359254

`2*(∑[A287746(n+1)]-A287746(n+1))`
-/

namespace A193828.P14731323363524359254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287746 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j - A287746 (n + 1))

end

end A193828.P14731323363524359254

namespace A193828

/-- `2*(∑[A287746(n+1)]-A287746(n+1))` -/
def P14731323363524359254.Spec : Prop :=
  ∀ n, P14731323363524359254.a n = A193828 n

end A193828

/-! ## A193828.P6711902275540652537

`A000217(A047481(n+1))-A000217(n)`
-/

namespace A193828.P6711902275540652537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A047481 (n + 1)).toNat - A000217 n

end

end A193828.P6711902275540652537

namespace A193828

/-- `A000217(A047481(n+1))-A000217(n)` -/
def P6711902275540652537.Spec : Prop :=
  ∀ n, P6711902275540652537.a n = A193828 n

end A193828

/-! ## A193828.P11105633563332595888

`A219391(n+1)+A204221(n)-A152749(n)`
-/

namespace A193828.P11105633563332595888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219391 (n + 1) + (A204221 n - A152749 n)

end

end A193828.P11105633563332595888

namespace A193828

/-- `A219391(n+1)+A204221(n)-A152749(n)` -/
def P11105633563332595888.Spec : Prop :=
  ∀ n, P11105633563332595888.a n = A193828 n

end A193828

/-! ## A193828.P11009003814772597045

`A154293(n+1)+A154293(A317440(n+1)/2)`
-/

namespace A193828.P11009003814772597045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154293 (n + 1) + A154293 (SequenceMachineLib.roundAway ((A317440 (n + 1) : ℚ) / 2)).toNat

end

end A193828.P11009003814772597045

namespace A193828

/-- `A154293(n+1)+A154293(A317440(n+1)/2)` -/
def P11009003814772597045.Spec : Prop :=
  ∀ n, P11009003814772597045.a n = A193828 n

end A193828

/-! ## A193828.P10350947995678267309

`A154293(n+1)+A154293(n+2)-A287746(n+1)`
-/

namespace A193828.P10350947995678267309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154293 (n + 1) + (A154293 (n + 2) - A287746 (n + 1))

end

end A193828.P10350947995678267309

namespace A193828

/-- `A154293(n+1)+A154293(n+2)-A287746(n+1)` -/
def P10350947995678267309.Spec : Prop :=
  ∀ n, P10350947995678267309.a n = A193828 n

end A193828

/-!
# A193829: Irregular triangle read by rows in which row n lists the differences between consecutive divisors of n.

The programs for A193829, the canonical program `A193829.P10500776787776175054` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193829 has offset 2).

The definition of A193829 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193829.P10500776787776175054

`A208460(n+2)%A208460(n+3)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A193829

/-- `A208460(n+2)%A208460(n+3)` -/
def P10500776787776175054.Spec : Prop :=
  ∀ n, P10500776787776175054.a n = A193829 (n + 2)

theorem P10500776787776175054.correct : P10500776787776175054.Spec := by
  intro n
  simp only [A193829, Nat.add_sub_cancel]

end A193829

/-! ## A193829.P3731640935824449907

`A027749(n+2)-A027751(n+2)`
-/

namespace A193829.P3731640935824449907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027749 (n + 2) - A027751 (n + 2)

end

end A193829.P3731640935824449907

namespace A193829

/-- `A027749(n+2)-A027751(n+2)` -/
def P3731640935824449907.Spec : Prop :=
  ∀ n, P3731640935824449907.a n = A193829 (n + 2)

end A193829

/-! ## A193829.P10793490709561737317

`A027749(n+2)+A027749(n+2)-A136195(n+2)`
-/

namespace A193829.P10793490709561737317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027749 (n + 2) + (A027749 (n + 2) - A136195 (n + 2))

end

end A193829.P10793490709561737317

namespace A193829

/-- `A027749(n+2)+A027749(n+2)-A136195(n+2)` -/
def P10793490709561737317.Spec : Prop :=
  ∀ n, P10793490709561737317.a n = A193829 (n + 2)

end A193829

/-! ## A193829.P1208208554698800580

`A136195(n+2)-(A027751(n+2)+A027751(n+2))`
-/

namespace A193829.P1208208554698800580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136195 (n + 2) - (A027751 (n + 2) + A027751 (n + 2))

end

end A193829.P1208208554698800580

namespace A193829

/-- `A136195(n+2)-(A027751(n+2)+A027751(n+2))` -/
def P1208208554698800580.Spec : Prop :=
  ∀ n, P1208208554698800580.a n = A193829 (n + 2)

end A193829

/-! ## A193829.P11953843189055574415

`Δ[eq[n+1, A286101(n+1)]]`
-/

namespace A193829.P11953843189055574415
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286101 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A193829.P11953843189055574415

namespace A193829

/-- `Δ[eq[n+1, A286101(n+1)]]` -/
def P11953843189055574415.Spec : Prop :=
  ∀ n, P11953843189055574415.a n = A193829 (n + 2)

end A193829

/-! ## A193829.P2544121374275264560

`runs[∑[A077049(n+1)]]`
-/

namespace A193829.P2544121374275264560
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077049 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A193829.P2544121374275264560

namespace A193829

/-- `runs[∑[A077049(n+1)]]` -/
def P2544121374275264560.Spec : Prop :=
  ∀ n, (P2544121374275264560.a n : ℤ) = A193829 (n + 2)

end A193829

/-! ## A193829.P12665694195617702324

`runs[∑[A168020(n+1)]]`
-/

namespace A193829.P12665694195617702324
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168020 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A193829.P12665694195617702324

namespace A193829

/-- `runs[∑[A168020(n+1)]]` -/
def P12665694195617702324.Spec : Prop :=
  ∀ n, (P12665694195617702324.a n : ℤ) = A193829 (n + 2)

end A193829

/-! ## A193829.P11875399936226646363

`runs[∑[A176917(n+1)]]`
-/

namespace A193829.P11875399936226646363
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176917 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A193829.P11875399936226646363

namespace A193829

/-- `runs[∑[A176917(n+1)]]` -/
def P11875399936226646363.Spec : Prop :=
  ∀ n, (P11875399936226646363.a n : ℤ) = A193829 (n + 2)

end A193829

/-! ## A193829.P3500800097372775150

`runs[∑[A286562(n+1)]]`
-/

namespace A193829.P3500800097372775150
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286562 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A193829.P3500800097372775150

namespace A193829

/-- `runs[∑[A286562(n+1)]]` -/
def P3500800097372775150.Spec : Prop :=
  ∀ n, (P3500800097372775150.a n : ℤ) = A193829 (n + 2)

end A193829

/-! ## A193829.P13449943638869295633

`Δ[lt[A051127(n+1), 1]]`
-/

namespace A193829.P13449943638869295633
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051127 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A193829.P13449943638869295633

namespace A193829

/-- `Δ[lt[A051127(n+1), 1]]` -/
def P13449943638869295633.Spec : Prop :=
  ∀ n, P13449943638869295633.a n = A193829 (n + 2)

end A193829

/-! ## A193829.P6863576009440623419

`Δ[eq[A003990(n+1), A004736(n+1)]]`
-/

namespace A193829.P6863576009440623419
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003990 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A193829.P6863576009440623419

namespace A193829

/-- `Δ[eq[A003990(n+1), A004736(n+1)]]` -/
def P6863576009440623419.Spec : Prop :=
  ∀ n, P6863576009440623419.a n = A193829 (n + 2)

end A193829

/-! ## A193829.P18306388945053504348

`Δ[eq[A054526(n+1), A054534(n+1)]]`
-/

namespace A193829.P18306388945053504348
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054526 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054534 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A193829.P18306388945053504348

namespace A193829

/-- `Δ[eq[A054526(n+1), A054534(n+1)]]` -/
def P18306388945053504348.Spec : Prop :=
  ∀ n, P18306388945053504348.a n = A193829 (n + 2)

end A193829

/-! ## A193829.P6053869162831081317

`Δ[eq[A004736(n+1), A123229(n+1)]]`
-/

namespace A193829.P6053869162831081317
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123229 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A193829.P6053869162831081317

namespace A193829

/-- `Δ[eq[A004736(n+1), A123229(n+1)]]` -/
def P6053869162831081317.Spec : Prop :=
  ∀ n, P6053869162831081317.a n = A193829 (n + 2)

end A193829

/-! ## A193829.P12486021831924362392

`Δ[lt[A332342(n+1), 1]]`
-/

namespace A193829.P12486021831924362392
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332342 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A193829.P12486021831924362392

namespace A193829

/-- `Δ[lt[A332342(n+1), 1]]` -/
def P12486021831924362392.Spec : Prop :=
  ∀ n, P12486021831924362392.a n = A193829 (n + 2)

end A193829

/-!
# A193830: Even partition numbers of prime numbers.

The programs for A193830, there is no canonical definition to state claims against.
-/

/-! ## A193830.P3714579918049076624

`A000041(A163997(n+1))`
-/

namespace A193830.P3714579918049076624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A163997 (n + 1)).toNat

end

end A193830.P3714579918049076624

/-! ## A193830.P2888862419801812697

`A141670(p?[A001560(n+1)])`
-/

namespace A193830.P2888862419801812697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001560 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141670 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A193830.P2888862419801812697

/-! ## A193830.P6023882672084973024

`∩[A052001(n+1), A058698(n+1)]`
-/

namespace A193830.P6023882672084973024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052001 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058698 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193830.P6023882672084973024

/-! ## A193830.P13269441274630331628

`∩[A052001(n+1), A300486(n+1)]`
-/

namespace A193830.P13269441274630331628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052001 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300486 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193830.P13269441274630331628

/-!
# A193831: Odd partition numbers of prime numbers.

The programs for A193831, there is no canonical definition to state claims against.
-/

/-! ## A193831.P1946699676928044865

`A000041(A163998(n+2))`
-/

namespace A193831.P1946699676928044865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A163998 (n + 2)).toNat

end

end A193831.P1946699676928044865

/-! ## A193831.P9834473744580698626

`A097359(p?[A067567(n+1)])`
-/

namespace A193831.P9834473744580698626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067567 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097359 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A193831.P9834473744580698626

/-! ## A193831.P3977421183107476449

`A141670(p?[A052002(n+1)])`
-/

namespace A193831.P3977421183107476449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052002 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141670 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A193831.P3977421183107476449

/-! ## A193831.P6405887937135155234

`∩[A052003(n+1), A058698(n+1)]`
-/

namespace A193831.P6405887937135155234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052003 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058698 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193831.P6405887937135155234

/-! ## A193831.P18258619459458164240

`∩[A058698(n+1), A154795(n+1)]`
-/

namespace A193831.P18258619459458164240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058698 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154795 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A193831.P18258619459458164240

/-!
# A193832: Irregular triangle read by rows in which row n lists 2n-1 copies of 2n-1 and n copies of 2n, for n >= 1.

The programs for A193832, the canonical program `A193832.P6849096457617838116` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193832 has offset 1).

The definition of A193832 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193832.P15911934526267566400

`fp[∑[gcd(n, ∑[n])]]`
-/

namespace A193832.P15911934526267566400
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A193832.P15911934526267566400

namespace A193832

/-- `fp[∑[gcd(n, ∑[n])]]` -/
def P15911934526267566400.Spec : Prop :=
  ∀ n, (P15911934526267566400.a n : ℤ) = A193832 (n + 1)

end A193832

/-! ## A193832.P11273757539848470596

`fp[∑[lcm(2, n)]/2]`
-/

namespace A193832.P11273757539848470596
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ) / 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A193832.P11273757539848470596

namespace A193832

/-- `fp[∑[lcm(2, n)]/2]` -/
def P11273757539848470596.Spec : Prop :=
  ∀ n, (P11273757539848470596.a n : ℤ) = A193832 (n + 1)

end A193832

/-! ## A193832.P3197672972036570934

`∑[char[lt[col(3*n), 1]]]`
-/

namespace A193832.P3197672972036570934
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (3 * n)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f3 j < f4 j) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193832.P3197672972036570934

namespace A193832

/-- `∑[char[lt[col(3*n), 1]]]` -/
def P3197672972036570934.Spec : Prop :=
  ∀ n, (P3197672972036570934.a n : ℤ) = A193832 (n + 1)

end A193832

/-! ## A193832.P10467969638763034235

`∑[∑{d}[24*n+1, #]%2]`
-/

namespace A193832.P10467969638763034235
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  24 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f2 n), d) % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193832.P10467969638763034235

namespace A193832

/-- `∑[∑{d}[24*n+1, #]%2]` -/
def P10467969638763034235.Spec : Prop :=
  ∀ n, (P10467969638763034235.a n : ℤ) = A193832 (n + 1)

end A193832

/-! ## A193832.P10927413921210737810

`Δ[A260706(n)]`
-/

namespace A193832.P10927413921210737810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260706 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A193832.P10927413921210737810

namespace A193832

/-- `Δ[A260706(n)]` -/
def P10927413921210737810.Spec : Prop :=
  ∀ n, P10927413921210737810.a n = A193832 (n + 1)

end A193832

/-! ## A193832.P15553116063608477464

`fp[A001318(n)]`
-/

namespace A193832.P15553116063608477464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001318 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A193832.P15553116063608477464

namespace A193832

/-- `fp[A001318(n)]` -/
def P15553116063608477464.Spec : Prop :=
  ∀ n, (P15553116063608477464.a n : ℤ) = A193832 (n + 1)

end A193832

/-! ## A193832.P6849096457617838116

`A235963(n)+1`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A193832

/-- `A235963(n)+1` -/
def P6849096457617838116.Spec : Prop :=
  ∀ n, P6849096457617838116.a n = A193832 (n + 1)

theorem P6849096457617838116.correct : P6849096457617838116.Spec := by
  intro n
  simp only [A193832, Nat.add_sub_cancel]

end A193832

/-! ## A193832.P3566575236022926566

`fp[∑[A026741(n)]]`
-/

namespace A193832.P3566575236022926566
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A193832.P3566575236022926566

namespace A193832

/-- `fp[∑[A026741(n)]]` -/
def P3566575236022926566.Spec : Prop :=
  ∀ n, (P3566575236022926566.a n : ℤ) = A193832 (n + 1)

end A193832

/-! ## A193832.P3761650992097857393

`fp[Δ[A034828(n)]]`
-/

namespace A193832.P3761650992097857393
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034828 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A193832.P3761650992097857393

namespace A193832

/-- `fp[Δ[A034828(n)]]` -/
def P3761650992097857393.Spec : Prop :=
  ∀ n, (P3761650992097857393.a n : ℤ) = A193832 (n + 1)

end A193832

/-! ## A193832.P17239887385250869961

`fp[A319390(n)-1]`
-/

namespace A193832.P17239887385250869961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319390 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A193832.P17239887385250869961

namespace A193832

/-- `fp[A319390(n)-1]` -/
def P17239887385250869961.Spec : Prop :=
  ∀ n, (P17239887385250869961.a n : ℤ) = A193832 (n + 1)

end A193832

/-! ## A193832.P400886481827723686

`ceil(log2(A226806(n+1)))`
-/

namespace A193832.P400886481827723686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A226806 (n + 1) : ℝ)⌉

end

end A193832.P400886481827723686

namespace A193832

/-- `ceil(log2(A226806(n+1)))` -/
def P400886481827723686.Spec : Prop :=
  ∀ n, P400886481827723686.a n = A193832 (n + 1)

end A193832

/-! ## A193832.P573214783301589127

`∑[abs(A203568(n))]+1`
-/

namespace A193832.P573214783301589127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A203568 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A193832.P573214783301589127

namespace A193832

/-- `∑[abs(A203568(n))]+1` -/
def P573214783301589127.Spec : Prop :=
  ∀ n, P573214783301589127.a n = A193832 (n + 1)

end A193832

/-! ## A193832.P10217494044002251162

`∑[abs(A257628(n))]+1`
-/

namespace A193832.P10217494044002251162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A257628 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A193832.P10217494044002251162

namespace A193832

/-- `∑[abs(A257628(n))]+1` -/
def P10217494044002251162.Spec : Prop :=
  ∀ n, P10217494044002251162.a n = A193832 (n + 1)

end A193832

/-! ## A193832.P17861912080882224093

`fp[∑[A030065(2*n)]]`
-/

namespace A193832.P17861912080882224093
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030065 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A193832.P17861912080882224093

namespace A193832

/-- `fp[∑[A030065(2*n)]]` -/
def P17861912080882224093.Spec : Prop :=
  ∀ n, (P17861912080882224093.a n : ℤ) = A193832 (n + 1)

end A193832

/-! ## A193832.P1122526156129106782

`2*∑[A080995(n)/2]`
-/

namespace A193832.P1122526156129106782
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080995 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A193832.P1122526156129106782

namespace A193832

/-- `2*∑[A080995(n)/2]` -/
def P1122526156129106782.Spec : Prop :=
  ∀ n, P1122526156129106782.a n = (A193832 (n + 1) : ℚ)

end A193832

/-!
# A193842: Triangular array: the fission of the polynomial sequence ((x+1)^n: n >= 0) by the polynomial sequence ((x+2)^n: n >= 0). (Fission is defined at Comments.)

The programs for A193842, the canonical program `A193842.P12589290835176146322` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193842 has offset 0).

The definition of A193842 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193842.P12589290835176146322

`T(n-1,k)+4*T(n-1,k-1)-T(n-2,k-1)-3*T(row(n)-2, col(n)-2)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A193842

/-- `T(n-1,k)+4*T(n-1,k-1)-T(n-2,k-1)-3*T(row(n)-2, col(n)-2)` -/
def P12589290835176146322.Spec : Prop :=
  ∀ n, P12589290835176146322.a n = A193842 n

theorem P12589290835176146322.correct : P12589290835176146322.Spec := by
  intro n
  simp only [A193842]

end A193842

/-! ## A193842.P9919571453922390932

`a(n-row(n))+3*T(n-1,k-1)` with `a(0)=1`
-/

namespace A193842.P9919571453922390932
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - SequenceMachineLib.triRow n) + 3 * SequenceMachineLib.triUpLeft a n

end

end A193842.P9919571453922390932

namespace A193842

/-- `a(n-row(n))+3*T(n-1,k-1)` -/
def P9919571453922390932.Spec : Prop :=
  ∀ n, (P9919571453922390932.a n : ℤ) = A193842 n

end A193842

/-! ## A193842.P12767108614087821394

`Δ[row(n)]+T(n-1,k)+3*T(n-1,k-1)` with `a(0)=1`
-/

namespace A193842.P12767108614087821394
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + (SequenceMachineLib.triUp a n + 3 * SequenceMachineLib.triUpLeft a n)

end

end A193842.P12767108614087821394

namespace A193842

/-- `Δ[row(n)]+T(n-1,k)+3*T(n-1,k-1)` -/
def P12767108614087821394.Spec : Prop :=
  ∀ n, P12767108614087821394.a n = A193842 n

end A193842

/-! ## A193842.P3251047110068448613

`T(col(n), T(n-1,k))+T(n-1,k-1)+T(n-1,k)+2*T(n-1,k-1)` with `a(0)=1`
-/

namespace A193842.P3251047110068448613
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) ((SequenceMachineLib.triUp a n : ℕ) : ℤ) + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n

end

end A193842.P3251047110068448613

namespace A193842

/-- `T(col(n), T(n-1,k))+T(n-1,k-1)+T(n-1,k)+2*T(n-1,k-1)` -/
def P3251047110068448613.Spec : Prop :=
  ∀ n, (P3251047110068448613.a n : ℤ) = A193842 n

end A193842

/-! ## A193842.P16744432339075353468

`A013610(n)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A193842.P16744432339075353468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A013610 n + SequenceMachineLib.triUpLeft a n

end

end A193842.P16744432339075353468

namespace A193842

/-- `A013610(n)+T(n-1,k-1)` -/
def P16744432339075353468.Spec : Prop :=
  ∀ n, P16744432339075353468.a n = A193842 n

end A193842

/-! ## A193842.P2905549830217666600

`floor(1/A004736(n+1))+T(n-1,k-1)*3+T(n-1,k)` with `a(0)=1, a(1)=1`
-/

namespace A193842.P2905549830217666600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  ⌊1 / (A004736 (n + 1) : ℚ)⌋ + (SequenceMachineLib.triUpLeft a n * 3 + SequenceMachineLib.triUp a n)

end

end A193842.P2905549830217666600

namespace A193842

/-- `floor(1/A004736(n+1))+T(n-1,k-1)*3+T(n-1,k)` -/
def P2905549830217666600.Spec : Prop :=
  ∀ n, P2905549830217666600.a n = A193842 n

end A193842

/-! ## A193842.P16471757475334810122

`A193848(n)/A130321(n)`
-/

namespace A193842.P16471757475334810122
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193848 n : ℚ) / (A130321 n : ℚ)

end

end A193842.P16471757475334810122

namespace A193842

/-- `A193848(n)/A130321(n)` -/
def P16471757475334810122.Spec : Prop :=
  ∀ n, P16471757475334810122.a n = (A193842 n : ℚ)

end A193842

/-! ## A193842.P15351886712899254917

`A193846(n)/A090988(n+1)`
-/

namespace A193842.P15351886712899254917
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193846 n : ℚ) / (A090988 (n + 1) : ℚ)

end

end A193842.P15351886712899254917

namespace A193842

/-- `A193846(n)/A090988(n+1)` -/
def P15351886712899254917.Spec : Prop :=
  ∀ n, P15351886712899254917.a n = (A193842 n : ℚ)

end A193842

/-! ## A193842.P14333296019544156330

`A193843(A061579(n))`
-/

namespace A193842.P14333296019544156330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193843 (A061579 n).toNat

end

end A193842.P14333296019544156330

namespace A193842

/-- `A193843(A061579(n))` -/
def P14333296019544156330.Spec : Prop :=
  ∀ n, P14333296019544156330.a n = A193842 n

end A193842

/-! ## A193842.P18259509751718399538

`A119673(row(n)+n+1)`
-/

namespace A193842.P18259509751718399538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119673 (SequenceMachineLib.triRow n + (n + 1))

end

end A193842.P18259509751718399538

namespace A193842

/-- `A119673(row(n)+n+1)` -/
def P18259509751718399538.Spec : Prop :=
  ∀ n, P18259509751718399538.a n = A193842 n

end A193842

/-!
# A193843: Mirror image of the triangle A193842.

The programs for A193843, the canonical program `A193843.P2448007329976056557` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193843 has offset 0).

The definition of A193843 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193843.P2448007329976056557

`4*T(n-1,k)+T(n-1,k-1)-3*T(n-2,k)-T(n-2,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A193843

/-- `4*T(n-1,k)+T(n-1,k-1)-3*T(n-2,k)-T(n-2,k-1)` -/
def P2448007329976056557.Spec : Prop :=
  ∀ n, P2448007329976056557.a n = A193843 n

theorem P2448007329976056557.correct : P2448007329976056557.Spec := by
  intro n
  simp only [A193843]

end A193843

/-! ## A193843.P11783683582352590441

`char[∑[n]]+3*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A193843.P11783683582352590441
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (if ∃ j, f1 j = n then 1 else 0) + (3 * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A193843.P11783683582352590441

namespace A193843

/-- `char[∑[n]]+3*T(n-1,k)+T(n-1,k-1)` -/
def P11783683582352590441.Spec : Prop :=
  ∀ n, (P11783683582352590441.a n : ℤ) = A193843 n

end A193843

/-! ## A193843.P5848233811579556849

`A027465(n)+T(n-1,k)` with `a(0)=1`
-/

namespace A193843.P5848233811579556849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A027465 n + SequenceMachineLib.triUp a n

end

end A193843.P5848233811579556849

namespace A193843

/-- `A027465(n)+T(n-1,k)` -/
def P5848233811579556849.Spec : Prop :=
  ∀ n, P5848233811579556849.a n = A193843 n

end A193843

/-! ## A193843.P4621751013957427764

`A010054(n)+T(n-1,k-1)+3*T(n-1,k)` with `a(0)=1`
-/

namespace A193843.P4621751013957427764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A010054 n + (SequenceMachineLib.triUpLeft a n + 3 * SequenceMachineLib.triUp a n)

end

end A193843.P4621751013957427764

namespace A193843

/-- `A010054(n)+T(n-1,k-1)+3*T(n-1,k)` -/
def P4621751013957427764.Spec : Prop :=
  ∀ n, P4621751013957427764.a n = A193843 n

end A193843

/-! ## A193843.P692201653505812156

`A193849(n)/A059268(n)`
-/

namespace A193843.P692201653505812156
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193849 n : ℚ) / (A059268 n : ℚ)

end

end A193843.P692201653505812156

namespace A193843

/-- `A193849(n)/A059268(n)` -/
def P692201653505812156.Spec : Prop :=
  ∀ n, P692201653505812156.a n = (A193843 n : ℚ)

end A193843

/-! ## A193843.P13618379618771990663

`A193842(∑[char[∑[n]]]²-(n+1))`
-/

namespace A193843.P13618379618771990663
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193842 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - (n + 1))

end

end A193843.P13618379618771990663

namespace A193843

/-- `A193842(∑[char[∑[n]]]²-(n+1))` -/
def P13618379618771990663.Spec : Prop :=
  ∀ n, P13618379618771990663.a n = A193843 n

end A193843

/-! ## A193843.P5817820797381417747

`A119673(A099375(n)+n)`
-/

namespace A193843.P5817820797381417747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119673 (A099375 n + (n : ℤ)).toNat

end

end A193843.P5817820797381417747

namespace A193843

/-- `A119673(A099375(n)+n)` -/
def P5817820797381417747.Spec : Prop :=
  ∀ n, P5817820797381417747.a n = A193843 n

end A193843

/-! ## A193843.P12768604107576235998

`A119673(A380649(n+1))`
-/

namespace A193843.P12768604107576235998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119673 (A380649 (n + 1)).toNat

end

end A193843.P12768604107576235998

namespace A193843

/-- `A119673(A380649(n+1))` -/
def P12768604107576235998.Spec : Prop :=
  ∀ n, P12768604107576235998.a n = A193843 n

end A193843

/-!
# A193844: Triangular array: the fission of ((x+1)^n) by ((x+1)^n); i.e., the self-fission of Pascal's triangle.

The programs for A193844, the canonical program `A193844.P16462343989792367125` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193844 has offset 0).

The definition of A193844 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193844.P16462343989792367125

`T(n-1,k)+3*T(n-1,k-1)-T(n-2,k-1)-2*T(row(n)-2, col(n)-2)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A193844

/-- `T(n-1,k)+3*T(n-1,k-1)-T(n-2,k-1)-2*T(row(n)-2, col(n)-2)` -/
def P16462343989792367125.Spec : Prop :=
  ∀ n, P16462343989792367125.a n = A193844 n

theorem P16462343989792367125.correct : P16462343989792367125.Spec := by
  intro n
  simp only [A193844]

end A193844

/-! ## A193844.P12050466912513598004

`or(1, 2*T(n-1,k-1)+T(n-1,k))` with `a(0)=1`
-/

namespace A193844.P12050466912513598004
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor 1 (2 * SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n)

end

end A193844.P12050466912513598004

namespace A193844

/-- `or(1, 2*T(n-1,k-1)+T(n-1,k))` -/
def P12050466912513598004.Spec : Prop :=
  ∀ n, (P12050466912513598004.a n : ℤ) = A193844 n

end A193844

/-! ## A193844.P839357089434859545

`or(1, T(n-1,k)+T(n-1,k-1)+T(n-1,k-1))` with `a(0)=1`
-/

namespace A193844.P839357089434859545
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor 1 (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUpLeft a n)

end

end A193844.P839357089434859545

namespace A193844

/-- `or(1, T(n-1,k)+T(n-1,k-1)+T(n-1,k-1))` -/
def P839357089434859545.Spec : Prop :=
  ∀ n, (P839357089434859545.a n : ℤ) = A193844 n

end A193844

/-! ## A193844.P2225135645449845507

`a(n-row(n))+2*T(n-1,k-1)` with `a(0)=1`
-/

namespace A193844.P2225135645449845507
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - SequenceMachineLib.triRow n) + 2 * SequenceMachineLib.triUpLeft a n

end

end A193844.P2225135645449845507

namespace A193844

/-- `a(n-row(n))+2*T(n-1,k-1)` -/
def P2225135645449845507.Spec : Prop :=
  ∀ n, (P2225135645449845507.a n : ℤ) = A193844 n

end A193844

/-! ## A193844.P14243160865934713775

`or(1, 3*T(n-1,k-1)-(T(n-1,k-1)-T(n-1,k)))` with `a(0)=1`
-/

namespace A193844.P14243160865934713775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor 1 (3 * SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n))

end

end A193844.P14243160865934713775

namespace A193844

/-- `or(1, 3*T(n-1,k-1)-(T(n-1,k-1)-T(n-1,k)))` -/
def P14243160865934713775.Spec : Prop :=
  ∀ n, P14243160865934713775.a n = A193844 n

end A193844

/-! ## A193844.P4482986627958135147

`T(n-1,k-1)+T(n-1,k-1)+T(n-1,k)+Δ[row(n)]` with `a(0)=1`
-/

namespace A193844.P4482986627958135147
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n + ((f1 (n + 1) : ℤ) - (f1 n : ℤ)))

end

end A193844.P4482986627958135147

namespace A193844

/-- `T(n-1,k-1)+T(n-1,k-1)+T(n-1,k)+Δ[row(n)]` -/
def P4482986627958135147.Spec : Prop :=
  ∀ n, P4482986627958135147.a n = A193844 n

end A193844

/-! ## A193844.P7640608311475529022

`T(col(n), T(n-1,k))+T(n-1,k)+2*T(n-1,k-1)` with `a(0)=1`
-/

namespace A193844.P7640608311475529022
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) ((SequenceMachineLib.triUp a n : ℕ) : ℤ) + SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n

end

end A193844.P7640608311475529022

namespace A193844

/-- `T(col(n), T(n-1,k))+T(n-1,k)+2*T(n-1,k-1)` -/
def P7640608311475529022.Spec : Prop :=
  ∀ n, (P7640608311475529022.a n : ℤ) = A193844 n

end A193844

/-! ## A193844.P535388537067374512

`(1+T(n-1,k))%2+T(n-1,k-1)+T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A193844.P535388537067374512
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (1 + SequenceMachineLib.triUp a n) % 2 + (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A193844.P535388537067374512

namespace A193844

/-- `(1+T(n-1,k))%2+T(n-1,k-1)+T(n-1,k)+T(n-1,k-1)` -/
def P535388537067374512.Spec : Prop :=
  ∀ n, (P535388537067374512.a n : ℤ) = A193844 n

end A193844

/-! ## A193844.P15924550547479395659

`T(1, 2*T(n-1,k))+T(n-1,k)+2*T(n-1,k-1)` with `a(0)=1`
-/

namespace A193844.P15924550547479395659
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a 1 (2 * SequenceMachineLib.triUp a n : ℤ) + SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n

end

end A193844.P15924550547479395659

namespace A193844

/-- `T(1, 2*T(n-1,k))+T(n-1,k)+2*T(n-1,k-1)` -/
def P15924550547479395659.Spec : Prop :=
  ∀ n, (P15924550547479395659.a n : ℤ) = A193844 n

end A193844

/-! ## A193844.P7035290518854781566

`T(n-1,k-1)+2^col(n)*C(row(n), col(n))` with `a(0)=1`
-/

namespace A193844.P7035290518854781566
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + 2 ^ SequenceMachineLib.triCol n * Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n)

end

end A193844.P7035290518854781566

namespace A193844

/-- `T(n-1,k-1)+2^col(n)*C(row(n), col(n))` -/
def P7035290518854781566.Spec : Prop :=
  ∀ n, (P7035290518854781566.a n : ℤ) = A193844 n

end A193844

/-! ## A193844.P12553444959239161651

`round(sqrt(2*n+3))-round(sqrt(2*(n+1)))+T(n-1,k)+2*T(n-1,k-1)` with `a(0)=1`
-/

namespace A193844.P12553444959239161651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.roundAway (Real.sqrt (2 * n + 3 : ℝ)) - SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ)) + (SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n)

end

end A193844.P12553444959239161651

namespace A193844

/-- `round(sqrt(2*n+3))-round(sqrt(2*(n+1)))+T(n-1,k)+2*T(n-1,k-1)` -/
def P12553444959239161651.Spec : Prop :=
  ∀ n, P12553444959239161651.a n = A193844 n

end A193844

/-! ## A193844.P12001293911245101738

`or(1, A193816(n))`
-/

namespace A193844.P12001293911245101738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A193816 n)

end

end A193844.P12001293911245101738

namespace A193844

/-- `or(1, A193816(n))` -/
def P12001293911245101738.Spec : Prop :=
  ∀ n, P12001293911245101738.a n = A193844 n

end A193844

/-! ## A193844.P3278004065660100217

`A013609(n)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A193844.P3278004065660100217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A013609 n + SequenceMachineLib.triUpLeft a n

end

end A193844.P3278004065660100217

namespace A193844

/-- `A013609(n)+T(n-1,k-1)` -/
def P3278004065660100217.Spec : Prop :=
  ∀ n, P3278004065660100217.a n = A193844 n

end A193844

/-! ## A193844.P14945394421984348747

`A276985(n)-a(n-1)` with `a(0)=1`
-/

namespace A193844.P14945394421984348747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A276985 n - a (n - 1)

end

end A193844.P14945394421984348747

namespace A193844

/-- `A276985(n)-a(n-1)` -/
def P14945394421984348747.Spec : Prop :=
  ∀ n, P14945394421984348747.a n = A193844 n

end A193844

/-! ## A193844.P14597843422124567259

`A193845(A061579(n))`
-/

namespace A193844.P14597843422124567259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193845 (A061579 n).toNat

end

end A193844.P14597843422124567259

namespace A193844

/-- `A193845(A061579(n))` -/
def P14597843422124567259.Spec : Prop :=
  ∀ n, P14597843422124567259.a n = A193844 n

end A193844

/-! ## A193844.P12868191799499871625

`A193858(n)/A130321(n)`
-/

namespace A193844.P12868191799499871625
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193858 n : ℚ) / (A130321 n : ℚ)

end

end A193844.P12868191799499871625

namespace A193844

/-- `A193858(n)/A130321(n)` -/
def P12868191799499871625.Spec : Prop :=
  ∀ n, P12868191799499871625.a n = (A193844 n : ℚ)

end A193844

/-! ## A193844.P7210966051947158082

`A119258(comp[A000096(n)])`
-/

namespace A193844.P7210966051947158082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000096 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119258 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A193844.P7210966051947158082

namespace A193844

/-- `A119258(comp[A000096(n)])` -/
def P7210966051947158082.Spec : Prop :=
  ∀ n, P7210966051947158082.a n = A193844 n

end A193844

/-! ## A193844.P7495320205594734322

`A210197(A082156(n+1))`
-/

namespace A193844.P7495320205594734322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210197 (A082156 (n + 1)).toNat

end

end A193844.P7495320205594734322

namespace A193844

/-- `A210197(A082156(n+1))` -/
def P7495320205594734322.Spec : Prop :=
  ∀ n, P7495320205594734322.a n = A193844 n

end A193844

/-!
# A193845: Mirror of the triangle A193844.

The programs for A193845, the canonical program `A193845.P798653671674501806` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193845 has offset 0).

The definition of A193845 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193845.P798653671674501806

`3*T(n-1,k)+T(n-1,k-1)-2*T(n-2,k)-T(n-2,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A193845

/-- `3*T(n-1,k)+T(n-1,k-1)-2*T(n-2,k)-T(n-2,k-1)` -/
def P798653671674501806.Spec : Prop :=
  ∀ n, P798653671674501806.a n = A193845 n

theorem P798653671674501806.correct : P798653671674501806.Spec := by
  intro n
  simp only [A193845]

end A193845

/-! ## A193845.P4985269324256030838

`A193844(C(row(n)+1, 2)+row(n)-col(n))`
-/

namespace A193845.P4985269324256030838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193844 ((Nat.choose (SequenceMachineLib.triRow n + 1) 2 : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))).toNat

end

end A193845.P4985269324256030838

namespace A193845

/-- `A193844(C(row(n)+1, 2)+row(n)-col(n))` -/
def P4985269324256030838.Spec : Prop :=
  ∀ n, P4985269324256030838.a n = A193845 n

end A193845

/-! ## A193845.P5399086514663327641

`or(1, 2*T(n-1,k)+T(n-1,k-1))` with `a(0)=1`
-/

namespace A193845.P5399086514663327641
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor 1 (2 * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A193845.P5399086514663327641

namespace A193845

/-- `or(1, 2*T(n-1,k)+T(n-1,k-1))` -/
def P5399086514663327641.Spec : Prop :=
  ∀ n, (P5399086514663327641.a n : ℤ) = A193845 n

end A193845

/-! ## A193845.P9701309239016381705

`or(1, T(n-1,k-1)+lcm(2, T(n-1,k)))` with `a(0)=1`
-/

namespace A193845.P9701309239016381705
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor 1 (SequenceMachineLib.triUpLeft a n + Nat.lcm 2 (SequenceMachineLib.triUp a n))

end

end A193845.P9701309239016381705

namespace A193845

/-- `or(1, T(n-1,k-1)+lcm(2, T(n-1,k)))` -/
def P9701309239016381705.Spec : Prop :=
  ∀ n, (P9701309239016381705.a n : ℤ) = A193845 n

end A193845

/-! ## A193845.P12455412810645922815

`or(1, T(n-1,k)+T(n-1,k)+T(n-1,k-1))` with `a(0)=1`
-/

namespace A193845.P12455412810645922815
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor 1 (SequenceMachineLib.triUp a n + (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n))

end

end A193845.P12455412810645922815

namespace A193845

/-- `or(1, T(n-1,k)+T(n-1,k)+T(n-1,k-1))` -/
def P12455412810645922815.Spec : Prop :=
  ∀ n, (P12455412810645922815.a n : ℤ) = A193845 n

end A193845

/-! ## A193845.P5324386403759832716

`char[∑[n]]+2*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A193845.P5324386403759832716
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (if ∃ j, f1 j = n then 1 else 0) + (2 * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A193845.P5324386403759832716

namespace A193845

/-- `char[∑[n]]+2*T(n-1,k)+T(n-1,k-1)` -/
def P5324386403759832716.Spec : Prop :=
  ∀ n, (P5324386403759832716.a n : ℤ) = A193845 n

end A193845

/-! ## A193845.P10766789451310011936

`and(2*T(n-1,k)+T(n-1,k-1), -2)+1` with `a(0)=1`
-/

namespace A193845.P10766789451310011936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.land (2 * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n) (-2) + 1

end

end A193845.P10766789451310011936

namespace A193845

/-- `and(2*T(n-1,k)+T(n-1,k-1), -2)+1` -/
def P10766789451310011936.Spec : Prop :=
  ∀ n, P10766789451310011936.a n = A193845 n

end A193845

/-! ## A193845.P3325992026819785803

`T(T(n-1,k-1), 2*T(n-1,k-1))+T(n-1,k-1)+2*T(n-1,k)` with `a(0)=1`
-/

namespace A193845.P3325992026819785803
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) (2 * SequenceMachineLib.triUpLeft a n : ℤ) + SequenceMachineLib.triUpLeft a n + 2 * SequenceMachineLib.triUp a n

end

end A193845.P3325992026819785803

namespace A193845

/-- `T(T(n-1,k-1), 2*T(n-1,k-1))+T(n-1,k-1)+2*T(n-1,k)` -/
def P3325992026819785803.Spec : Prop :=
  ∀ n, (P3325992026819785803.a n : ℤ) = A193845 n

end A193845

/-! ## A193845.P4589213657121784911

`or(1, A193817(n))`
-/

namespace A193845.P4589213657121784911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A193817 n)

end

end A193845.P4589213657121784911

namespace A193845

/-- `or(1, A193817(n))` -/
def P4589213657121784911.Spec : Prop :=
  ∀ n, P4589213657121784911.a n = A193845 n

end A193845

/-! ## A193845.P7949129014156657657

`A038207(n)+T(n-1,k)` with `a(0)=1`
-/

namespace A193845.P7949129014156657657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A038207 n + SequenceMachineLib.triUp a n

end

end A193845.P7949129014156657657

namespace A193845

/-- `A038207(n)+T(n-1,k)` -/
def P7949129014156657657.Spec : Prop :=
  ∀ n, P7949129014156657657.a n = A193845 n

end A193845

/-! ## A193845.P899702881904091948

`A193817(n)+A073424(n)`
-/

namespace A193845.P899702881904091948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193817 n + A073424 n

end

end A193845.P899702881904091948

namespace A193845

/-- `A193817(n)+A073424(n)` -/
def P899702881904091948.Spec : Prop :=
  ∀ n, P899702881904091948.a n = A193845 n

end A193845

/-! ## A193845.P1885505897644587952

`A399742(n)+A038207(n)`
-/

namespace A193845.P1885505897644587952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399742 n + A038207 n

end

end A193845.P1885505897644587952

namespace A193845

/-- `A399742(n)+A038207(n)` -/
def P1885505897644587952.Spec : Prop :=
  ∀ n, P1885505897644587952.a n = A193845 n

/-- Found by the tactic `unfold_references`. -/
theorem P1885505897644587952.correct : P1885505897644587952.Spec := by
  sequence_tactic Tactics.unfold_references [A193845] [A193845.P1885505897644587952.a, A193845.P798653671674501806.a] [A038207, A038207.P8041717625759374227.a, A399742, A399742.P12674386564686535397.a] {features := []}

end A193845

/-! ## A193845.P15337353381769651375

`A193859(n)/A059268(n)`
-/

namespace A193845.P15337353381769651375
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193859 n : ℚ) / (A059268 n : ℚ)

end

end A193845.P15337353381769651375

namespace A193845

/-- `A193859(n)/A059268(n)` -/
def P15337353381769651375.Spec : Prop :=
  ∀ n, P15337353381769651375.a n = (A193845 n : ℚ)

end A193845

/-! ## A193845.P9516992958703024881

`2*A038207(n)-A112857(n)`
-/

namespace A193845.P9516992958703024881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A038207 n - A112857 n

end

end A193845.P9516992958703024881

namespace A193845

/-- `2*A038207(n)-A112857(n)` -/
def P9516992958703024881.Spec : Prop :=
  ∀ n, P9516992958703024881.a n = A193845 n

end A193845

/-! ## A193845.P17627400831053026401

`A115068(n+1)+A038207(n)-A105728(n+1)`
-/

namespace A193845.P17627400831053026401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115068 (n + 1) + (A038207 n - A105728 (n + 1))

end

end A193845.P17627400831053026401

namespace A193845

/-- `A115068(n+1)+A038207(n)-A105728(n+1)` -/
def P17627400831053026401.Spec : Prop :=
  ∀ n, P17627400831053026401.a n = A193845 n

end A193845

/-! ## A193845.P17864485968934286998

`A399742(A007401(n+1))`
-/

namespace A193845.P17864485968934286998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399742 (A007401 (n + 1)).toNat

end

end A193845.P17864485968934286998

namespace A193845

/-- `A399742(A007401(n+1))` -/
def P17864485968934286998.Spec : Prop :=
  ∀ n, P17864485968934286998.a n = A193845 n

end A193845

/-! ## A193845.P14032777308302464653

`A112857(comp[∑[n]])`
-/

namespace A193845.P14032777308302464653
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112857 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A193845.P14032777308302464653

namespace A193845

/-- `A112857(comp[∑[n]])` -/
def P14032777308302464653.Spec : Prop :=
  ∀ n, P14032777308302464653.a n = A193845 n

end A193845

/-! ## A193845.P2908395686424488735

`A210197(A056537(n+1))`
-/

namespace A193845.P2908395686424488735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210197 (A056537 (n + 1)).toNat

end

end A193845.P2908395686424488735

namespace A193845

/-- `A210197(A056537(n+1))` -/
def P2908395686424488735.Spec : Prop :=
  ∀ n, P2908395686424488735.a n = A193845 n

end A193845

/-!
# A193846: Triangular array: the fission of ((x+2)^n) by ((x+1)^n).

The programs for A193846, the canonical program `A193846.P9935074766537536262` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193846 has offset 0).

The definition of A193846 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193846.P15741120521817566626

`T(n-1,k-1)+T(T(n-1,k), 2*T(n-1,k))+2*(T(n-1,k-1)+T(n-1,k))` with `a(0)=2`
-/

namespace A193846.P15741120521817566626
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triAt a ((SequenceMachineLib.triUp a n : ℕ) : ℤ) (2 * SequenceMachineLib.triUp a n : ℤ) + 2 * (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n))

end

end A193846.P15741120521817566626

namespace A193846

/-- `T(n-1,k-1)+T(T(n-1,k), 2*T(n-1,k))+2*(T(n-1,k-1)+T(n-1,k))` -/
def P15741120521817566626.Spec : Prop :=
  ∀ n, (P15741120521817566626.a n : ℤ) = A193846 n

end A193846

/-! ## A193846.P14867793575820177891

`2*A193848(n)`
-/

namespace A193846.P14867793575820177891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A193848 n

end

end A193846.P14867793575820177891

namespace A193846

/-- `2*A193848(n)` -/
def P14867793575820177891.Spec : Prop :=
  ∀ n, P14867793575820177891.a n = A193846 n

end A193846

/-! ## A193846.P4034072754547589920

`2^(C(comp[∑[n]]-n, 2)-n)*A193842(n)`
-/

namespace A193846.P4034072754547589920
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ) : ℤ) * (A193842 n : ℚ)

end

end A193846.P4034072754547589920

namespace A193846

/-- `2^(C(comp[∑[n]]-n, 2)-n)*A193842(n)` -/
def P4034072754547589920.Spec : Prop :=
  ∀ n, P4034072754547589920.a n = (A193846 n : ℚ)

end A193846

/-! ## A193846.P9935074766537536262

`A090988(n+1)*A193842(n)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A193846

/-- `A090988(n+1)*A193842(n)` -/
def P9935074766537536262.Spec : Prop :=
  ∀ n, P9935074766537536262.a n = A193846 n

theorem P9935074766537536262.correct : P9935074766537536262.Spec := by
  intro n
  simp only [A193846]

end A193846

/-! ## A193846.P17697724861829749140

`2*A130321(n)*A193842(n)`
-/

namespace A193846.P17697724861829749140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A130321 n * A193842 n)

end

end A193846.P17697724861829749140

namespace A193846

/-- `2*A130321(n)*A193842(n)` -/
def P17697724861829749140.Spec : Prop :=
  ∀ n, P17697724861829749140.a n = A193846 n

end A193846

/-! ## A193846.P4347179996045493724

`2*A193849(∑[2*n]%comp[∑[n]])`
-/

namespace A193846.P4347179996045493724
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A193849 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

end

end A193846.P4347179996045493724

namespace A193846

/-- `2*A193849(∑[2*n]%comp[∑[n]])` -/
def P4347179996045493724.Spec : Prop :=
  ∀ n, P4347179996045493724.a n = A193846 n

end A193846

/-! ## A193846.P15148605932398234709

`A193847(A061579(n))`
-/

namespace A193846.P15148605932398234709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193847 (A061579 n).toNat

end

end A193846.P15148605932398234709

namespace A193846

/-- `A193847(A061579(n))` -/
def P15148605932398234709.Spec : Prop :=
  ∀ n, P15148605932398234709.a n = A193846 n

end A193846

/-!
# A193847: Mirror of the triangle A193846.

The programs for A193847, the canonical program `A193847.P7858535319399197501` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193847 has offset 0).

The definition of A193847 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193847.P7858535319399197501

`T(col(n), T(n-1,k-1))+T(n-1,k)+2*(T(n-1,k-1)+T(n-1,k))` with `a(0)=2`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A193847

/-- `T(col(n), T(n-1,k-1))+T(n-1,k)+2*(T(n-1,k-1)+T(n-1,k))` -/
def P7858535319399197501.Spec : Prop :=
  ∀ n, (P7858535319399197501.a n : ℤ) = A193847 n

theorem P7858535319399197501.correct : P7858535319399197501.Spec := by
  intro n
  simp only [A193847]

end A193847

/-! ## A193847.P12490396991106318383

`2*A193849(n)`
-/

namespace A193847.P12490396991106318383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A193849 n

end

end A193847.P12490396991106318383

namespace A193847

/-- `2*A193849(n)` -/
def P12490396991106318383.Spec : Prop :=
  ∀ n, P12490396991106318383.a n = A193847 n

end A193847

/-! ## A193847.P15232471116078639130

`2^(col(n)+1)*A193843(n)`
-/

namespace A193847.P15232471116078639130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (SequenceMachineLib.triCol n + 1) : ℤ) * A193843 n

end

end A193847.P15232471116078639130

namespace A193847

/-- `2^(col(n)+1)*A193843(n)` -/
def P15232471116078639130.Spec : Prop :=
  ∀ n, P15232471116078639130.a n = A193847 n

end A193847

/-! ## A193847.P2136941734912059635

`A193846(∑[2*n]%comp[∑[n]])`
-/

namespace A193847.P2136941734912059635
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193846 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

end

end A193847.P2136941734912059635

namespace A193847

/-- `A193846(∑[2*n]%comp[∑[n]])` -/
def P2136941734912059635.Spec : Prop :=
  ∀ n, P2136941734912059635.a n = A193847 n

end A193847

/-! ## A193847.P18220935190991496031

`A004277(A193849(n))`
-/

namespace A193847.P18220935190991496031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A193849 n).toNat

end

end A193847.P18220935190991496031

namespace A193847

/-- `A004277(A193849(n))` -/
def P18220935190991496031.Spec : Prop :=
  ∀ n, P18220935190991496031.a n = A193847 n

end A193847

/-!
# A193848: Triangular array: (1/2)*A193846.

The programs for A193848, the canonical program `A193848.P11847408491001959917` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193848 has offset 0).

The definition of A193848 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193848.P5647609073617431919

`T(n-1,k)+2*T(n-1,k-1)+T(n-1,k-1)+T(n-1,k)+Δ[row(n)]` with `a(0)=1`
-/

namespace A193848.P5647609073617431919
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n + ((f1 (n + 1) : ℤ) - (f1 n : ℤ)))

end

end A193848.P5647609073617431919

namespace A193848

/-- `T(n-1,k)+2*T(n-1,k-1)+T(n-1,k-1)+T(n-1,k)+Δ[row(n)]` -/
def P5647609073617431919.Spec : Prop :=
  ∀ n, P5647609073617431919.a n = A193848 n

end A193848

/-! ## A193848.P15978812638428639036

`T(n-1,k-1)+T(T(n-1,k), 2*T(n-1,k))+2*(T(n-1,k-1)+T(n-1,k))` with `a(0)=1`
-/

namespace A193848.P15978812638428639036
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triAt a ((SequenceMachineLib.triUp a n : ℕ) : ℤ) (2 * SequenceMachineLib.triUp a n : ℤ) + 2 * (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n))

end

end A193848.P15978812638428639036

namespace A193848

/-- `T(n-1,k-1)+T(T(n-1,k), 2*T(n-1,k))+2*(T(n-1,k-1)+T(n-1,k))` -/
def P15978812638428639036.Spec : Prop :=
  ∀ n, (P15978812638428639036.a n : ℤ) = A193848 n

end A193848

/-! ## A193848.P11480041465883489239

`A193846(n)/2`
-/

namespace A193848.P11480041465883489239
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193846 n : ℚ) / 2

end

end A193848.P11480041465883489239

namespace A193848

/-- `A193846(n)/2` -/
def P11480041465883489239.Spec : Prop :=
  ∀ n, P11480041465883489239.a n = (A193848 n : ℚ)

end A193848

/-! ## A193848.P3209293343894654672

`A013620(n)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A193848.P3209293343894654672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A013620 n + SequenceMachineLib.triUpLeft a n

end

end A193848.P3209293343894654672

namespace A193848

/-- `A013620(n)+T(n-1,k-1)` -/
def P3209293343894654672.Spec : Prop :=
  ∀ n, P3209293343894654672.a n = A193848 n

end A193848

/-! ## A193848.P17205136212507856034

`2^(row(n)-col(n))*A193842(n)`
-/

namespace A193848.P17205136212507856034
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) * (A193842 n : ℚ)

end

end A193848.P17205136212507856034

namespace A193848

/-- `2^(row(n)-col(n))*A193842(n)` -/
def P17205136212507856034.Spec : Prop :=
  ∀ n, P17205136212507856034.a n = (A193848 n : ℚ)

end A193848

/-! ## A193848.P11847408491001959917

`A130321(n)*A193842(n)`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A193848

/-- `A130321(n)*A193842(n)` -/
def P11847408491001959917.Spec : Prop :=
  ∀ n, P11847408491001959917.a n = A193848 n

theorem P11847408491001959917.correct : P11847408491001959917.Spec := by
  intro n
  simp only [A193848]

end A193848

/-! ## A193848.P7098733972307523445

`sqrt(A262616(n))*A193842(n)`
-/

namespace A193848.P7098733972307523445
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A262616 n : ℝ) * (A193842 n : ℝ)

end

end A193848.P7098733972307523445

namespace A193848

/-- `sqrt(A262616(n))*A193842(n)` -/
def P7098733972307523445.Spec : Prop :=
  ∀ n, P7098733972307523445.a n = (A193848 n : ℝ)

end A193848

/-! ## A193848.P3529474262384321601

`2^A025581(n)*A193842(n)`
-/

namespace A193848.P3529474262384321601
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A025581 n : ℤ) * (A193842 n : ℚ)

end

end A193848.P3529474262384321601

namespace A193848

/-- `2^A025581(n)*A193842(n)` -/
def P3529474262384321601.Spec : Prop :=
  ∀ n, P3529474262384321601.a n = (A193848 n : ℚ)

end A193848

/-! ## A193848.P15701919888964104735

`A090988(n+1)/2*A193842(n)`
-/

namespace A193848.P15701919888964104735
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090988 (n + 1) : ℚ) / 2 * (A193842 n : ℚ)

end

end A193848.P15701919888964104735

namespace A193848

/-- `A090988(n+1)/2*A193842(n)` -/
def P15701919888964104735.Spec : Prop :=
  ∀ n, P15701919888964104735.a n = (A193848 n : ℚ)

end A193848

/-! ## A193848.P16428019312374694539

`A059268(A061579(n))*A193842(n)`
-/

namespace A193848.P16428019312374694539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 (A061579 n).toNat * A193842 n

end

end A193848.P16428019312374694539

namespace A193848

/-- `A059268(A061579(n))*A193842(n)` -/
def P16428019312374694539.Spec : Prop :=
  ∀ n, P16428019312374694539.a n = A193848 n

end A193848

/-! ## A193848.P8761711986548677689

`A038207(n)/A007318(n)*A193842(n)`
-/

namespace A193848.P8761711986548677689
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038207 n : ℚ) / (A007318 n : ℚ) * (A193842 n : ℚ)

end

end A193848.P8761711986548677689

namespace A193848

/-- `A038207(n)/A007318(n)*A193842(n)` -/
def P8761711986548677689.Spec : Prop :=
  ∀ n, P8761711986548677689.a n = (A193848 n : ℚ)

end A193848

/-! ## A193848.P9175310296123038722

`A193842(n)/A193844(n)*A193858(n)`
-/

namespace A193848.P9175310296123038722
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193842 n : ℚ) / (A193844 n : ℚ) * (A193858 n : ℚ)

end

end A193848.P9175310296123038722

namespace A193848

/-- `A193842(n)/A193844(n)*A193858(n)` -/
def P9175310296123038722.Spec : Prop :=
  ∀ n, P9175310296123038722.a n = (A193848 n : ℚ)

end A193848

/-! ## A193848.P3952619094094480362

`A193849(∑[2*n]%comp[∑[n]])`
-/

namespace A193848.P3952619094094480362
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193849 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

end

end A193848.P3952619094094480362

namespace A193848

/-- `A193849(∑[2*n]%comp[∑[n]])` -/
def P3952619094094480362.Spec : Prop :=
  ∀ n, P3952619094094480362.a n = A193848 n

end A193848

/-!
# A193849: Triangular array: (1/2)*A193847.

The programs for A193849, the canonical program `A193849.P10773639131772552231` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193849 has offset 0).

The definition of A193849 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193849.P8793283870330819605

`T(n-1,k)+char[∑[n]]+2*(T(n-1,k-1)+T(n-1,k))` with `a(0)=1`
-/

namespace A193849.P8793283870330819605
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + ((if ∃ j, f1 j = n then 1 else 0) + 2 * (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n))

end

end A193849.P8793283870330819605

namespace A193849

/-- `T(n-1,k)+char[∑[n]]+2*(T(n-1,k-1)+T(n-1,k))` -/
def P8793283870330819605.Spec : Prop :=
  ∀ n, (P8793283870330819605.a n : ℤ) = A193849 n

end A193849

/-! ## A193849.P16176772775402861913

`A193847(n)/2`
-/

namespace A193849.P16176772775402861913
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193847 n : ℚ) / 2

end

end A193849.P16176772775402861913

namespace A193849

/-- `A193847(n)/2` -/
def P16176772775402861913.Spec : Prop :=
  ∀ n, P16176772775402861913.a n = (A193849 n : ℚ)

end A193849

/-! ## A193849.P7284036592119254208

`A038220(n)+T(n-1,k)` with `a(0)=1`
-/

namespace A193849.P7284036592119254208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A038220 n + SequenceMachineLib.triUp a n

end

end A193849.P7284036592119254208

namespace A193849

/-- `A038220(n)+T(n-1,k)` -/
def P7284036592119254208.Spec : Prop :=
  ∀ n, P7284036592119254208.a n = A193849 n

end A193849

/-! ## A193849.P3657899058171002250

`2^col(n)*A193843(n)`
-/

namespace A193849.P3657899058171002250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ SequenceMachineLib.triCol n : ℤ) * A193843 n

end

end A193849.P3657899058171002250

namespace A193849

/-- `2^col(n)*A193843(n)` -/
def P3657899058171002250.Spec : Prop :=
  ∀ n, P3657899058171002250.a n = A193849 n

end A193849

/-! ## A193849.P10773639131772552231

`A059268(n)*A193843(n)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A193849

/-- `A059268(n)*A193843(n)` -/
def P10773639131772552231.Spec : Prop :=
  ∀ n, P10773639131772552231.a n = A193849 n

theorem P10773639131772552231.correct : P10773639131772552231.Spec := by
  intro n
  simp only [A193849]

end A193849

/-! ## A193849.P5436529065890123253

`2^A002262(n)*A193843(n)`
-/

namespace A193849.P5436529065890123253
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A002262 n : ℤ) * (A193843 n : ℚ)

end

end A193849.P5436529065890123253

namespace A193849

/-- `2^A002262(n)*A193843(n)` -/
def P5436529065890123253.Spec : Prop :=
  ∀ n, P5436529065890123253.a n = (A193849 n : ℚ)

end A193849

/-! ## A193849.P11073554742637974104

`2^A002260(n+1)*A193843(n)/2`
-/

namespace A193849.P11073554742637974104
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A002260 (n + 1) : ℤ) * (A193843 n : ℚ) / 2

end

end A193849.P11073554742637974104

namespace A193849

/-- `2^A002260(n+1)*A193843(n)/2` -/
def P11073554742637974104.Spec : Prop :=
  ∀ n, P11073554742637974104.a n = (A193849 n : ℚ)

end A193849

/-! ## A193849.P13069622977886283805

`A000079(A002262(n))*A193843(n)`
-/

namespace A193849.P13069622977886283805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A002262 n).toNat * A193843 n

end

end A193849.P13069622977886283805

namespace A193849

/-- `A000079(A002262(n))*A193843(n)` -/
def P13069622977886283805.Spec : Prop :=
  ∀ n, P13069622977886283805.a n = A193849 n

end A193849

/-! ## A193849.P5609004338898913045

`A193848(A061579(n))`
-/

namespace A193849.P5609004338898913045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193848 (A061579 n).toNat

end

end A193849.P5609004338898913045

namespace A193849

/-- `A193848(A061579(n))` -/
def P5609004338898913045.Spec : Prop :=
  ∀ n, P5609004338898913045.a n = A193849 n

end A193849

/-! ## A193849.P6297120370367871003

`A059268(n)*A193842(A061579(n))`
-/

namespace A193849.P6297120370367871003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A193842 (A061579 n).toNat

end

end A193849.P6297120370367871003

namespace A193849

/-- `A059268(n)*A193842(A061579(n))` -/
def P6297120370367871003.Spec : Prop :=
  ∀ n, P6297120370367871003.a n = A193849 n

end A193849

/-!
# A193850: Triangular array: the fission of ((x+2)^n) by (q(n,x)) given by q(n,x)=x^n+x^(n-1)+...+x+1.

The programs for A193850, the canonical program `A193850.P9677613082478403783` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193850 has offset 0).

The definition of A193850 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193850.P9677613082478403783

`2*A193852(n)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A193850

/-- `2*A193852(n)` -/
def P9677613082478403783.Spec : Prop :=
  ∀ n, P9677613082478403783.a n = A193850 n

theorem P9677613082478403783.correct : P9677613082478403783.Spec := by
  intro n
  simp only [A193850]

end A193850

/-! ## A193850.P11772784224458964734

`A193851(A061579(n))`
-/

namespace A193850.P11772784224458964734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193851 (A061579 n).toNat

end

end A193850.P11772784224458964734

namespace A193850

/-- `A193851(A061579(n))` -/
def P11772784224458964734.Spec : Prop :=
  ∀ n, P11772784224458964734.a n = A193850 n

end A193850

/-! ## A193850.P16778314437534651297

`filter[A193821(n), A327532(#)]`
-/

namespace A193850.P16778314437534651297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193821 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A327532 (f1 j).toNat = 1) n)

end

end A193850.P16778314437534651297

namespace A193850

/-- `filter[A193821(n), A327532(#)]` -/
def P16778314437534651297.Spec : Prop :=
  ∀ n, P16778314437534651297.a n = A193850 n

end A193850

/-! ## A193850.P3047642131646920518

`A004277(A193852(n))`
-/

namespace A193850.P3047642131646920518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A193852 n).toNat

end

end A193850.P3047642131646920518

namespace A193850

/-- `A004277(A193852(n))` -/
def P3047642131646920518.Spec : Prop :=
  ∀ n, P3047642131646920518.a n = A193850 n

end A193850

/-! ## A193850.P11051353509864897061

`A004275(A193852(n)+1)`
-/

namespace A193850.P11051353509864897061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (A193852 n + 1).toNat

end

end A193850.P11051353509864897061

namespace A193850

/-- `A004275(A193852(n)+1)` -/
def P11051353509864897061.Spec : Prop :=
  ∀ n, P11051353509864897061.a n = A193850 n

end A193850

/-!
# A193851: Mirror of the triangle A193850.

The programs for A193851, the canonical program `A193851.P5586489644359783945` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193851 has offset 0).

The definition of A193851 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193851.P5586489644359783945

`2*A193853(n)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A193851

/-- `2*A193853(n)` -/
def P5586489644359783945.Spec : Prop :=
  ∀ n, P5586489644359783945.a n = A193851 n

theorem P5586489644359783945.correct : P5586489644359783945.Spec := by
  intro n
  simp only [A193851]

end A193851

/-! ## A193851.P14453051867097312582

`3*A098355(n)-A193860(n)`
-/

namespace A193851.P14453051867097312582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A098355 n - A193860 n

end

end A193851.P14453051867097312582

namespace A193851

/-- `3*A098355(n)-A193860(n)` -/
def P14453051867097312582.Spec : Prop :=
  ∀ n, P14453051867097312582.a n = A193851 n

end A193851

/-! ## A193851.P1232915267899615402

`A193850(A061579(n))`
-/

namespace A193851.P1232915267899615402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193850 (A061579 n).toNat

end

end A193851.P1232915267899615402

namespace A193851

/-- `A193850(A061579(n))` -/
def P1232915267899615402.Spec : Prop :=
  ∀ n, P1232915267899615402.a n = A193851 n

end A193851

/-! ## A193851.P15325707631931897626

`2*A193852(A114327(n)+n)`
-/

namespace A193851.P15325707631931897626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A193852 (A114327 n + (n : ℤ)).toNat

end

end A193851.P15325707631931897626

namespace A193851

/-- `2*A193852(A114327(n)+n)` -/
def P15325707631931897626.Spec : Prop :=
  ∀ n, P15325707631931897626.a n = A193851 n

end A193851

/-! ## A193851.P9197308544434514252

`filter[A193822(n), A327532(#)]`
-/

namespace A193851.P9197308544434514252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193822 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A327532 (f1 j).toNat = 1) n)

end

end A193851.P9197308544434514252

namespace A193851

/-- `filter[A193822(n), A327532(#)]` -/
def P9197308544434514252.Spec : Prop :=
  ∀ n, P9197308544434514252.a n = A193851 n

end A193851

/-!
# A193852: Triangular array: (1/2)*A193850.

The programs for A193852, the canonical program `A193852.P12383301890878815459` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193852 has offset 0).

The definition of A193852 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9870 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193852.P7325836021966734778

`A193850(n)/2`
-/

namespace A193852.P7325836021966734778
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193850 n : ℚ) / 2

end

end A193852.P7325836021966734778

namespace A193852

/-- `A193850(n)/2` -/
def P7325836021966734778.Spec : Prop :=
  ∀ n, P7325836021966734778.a n = (A193852 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7325836021966734778.correct : P7325836021966734778.Spec := by
  sequence_tactic Tactics.unfold_references [A193852] [A193852.P7325836021966734778.a, A193852.P12383301890878815459.f3, A193852.P12383301890878815459.f2, A193852.P12383301890878815459.f1, A193852.P12383301890878815459.a] [A193850, A193850.P9677613082478403783.a, A193853, A193853.P9377099089315167757.a, A014132, A014132.P14290115325126423420.a, A059268, A059268.P15217573790077737885.a, A106516, A106516.P15622177211403939798.a, A018900, A018900.P2868698677378612256.a, A140513, A140513.P13579608035938851890.a, A002024, A002024.P11700297927830783882.a, A002262, A002262.P17823619022233514403.a, A137688, A137688.P9746695207037186753.a] {features := ["zpow", "sqrt"]}

end A193852

/-! ## A193852.P5679846752776037222

`A115068(1+n)+T(n,k-1)` with `a(0)=1`
-/

namespace A193852.P5679846752776037222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A115068 (1 + n) + SequenceMachineLib.triLeft a n

end

end A193852.P5679846752776037222

namespace A193852

/-- `A115068(1+n)+T(n,k-1)` -/
def P5679846752776037222.Spec : Prop :=
  ∀ n, P5679846752776037222.a n = A193852 n

end A193852

/-! ## A193852.P18445794998179847093

`A038207(n)+3*T(n-1,k-1)` with `a(0)=1`
-/

namespace A193852.P18445794998179847093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A038207 n + 3 * SequenceMachineLib.triUpLeft a n

end

end A193852.P18445794998179847093

namespace A193852

/-- `A038207(n)+3*T(n-1,k-1)` -/
def P18445794998179847093.Spec : Prop :=
  ∀ n, P18445794998179847093.a n = A193852 n

end A193852

/-! ## A193852.P12383301890878815459

`A193853(∑[char[∑[n]]]²-(n+1))`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A193852

/-- `A193853(∑[char[∑[n]]]²-(n+1))` -/
def P12383301890878815459.Spec : Prop :=
  ∀ n, P12383301890878815459.a n = A193852 n

theorem P12383301890878815459.correct : P12383301890878815459.Spec := by
  intro n
  simp only [A193852]

end A193852

/-! ## A193852.P1439769318783290036

`A014682(A193850(n))`
-/

namespace A193852.P1439769318783290036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A193850 n).toNat

end

end A193852.P1439769318783290036

namespace A193852

/-- `A014682(A193850(n))` -/
def P1439769318783290036.Spec : Prop :=
  ∀ n, P1439769318783290036.a n = A193852 n

end A193852

/-!
# A193853: Triangular array: (1/2)*A193851.

The programs for A193853, the canonical program `A193853.P9377099089315167757` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193853 has offset 0).

The definition of A193853 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9859 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193853.P5576452391343186092

`A193851(n)/2`
-/

namespace A193853.P5576452391343186092
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193851 n : ℚ) / 2

end

end A193853.P5576452391343186092

namespace A193853

/-- `A193851(n)/2` -/
def P5576452391343186092.Spec : Prop :=
  ∀ n, P5576452391343186092.a n = (A193853 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5576452391343186092.correct : P5576452391343186092.Spec := by
  sequence_tactic Tactics.unfold_references [A193853] [A193853.P5576452391343186092.a, A193853.P9377099089315167757.a] [A014132, A014132.P14290115325126423420.a, A059268, A059268.P15217573790077737885.a, A106516, A106516.P15622177211403939798.a, A193851, A193851.P5586489644359783945.a, A018900, A018900.P2868698677378612256.a, A140513, A140513.P13579608035938851890.a, A002024, A002024.P11700297927830783882.a, A002262, A002262.P17823619022233514403.a, A137688, A137688.P9746695207037186753.a, A003056, A003056.P5318256527314048597.a] {features := ["zpow", "sqrt"]}

end A193853

/-! ## A193853.P10991864098347739367

`(3*A098355(n)-A193860(n))/2`
-/

namespace A193853.P10991864098347739367
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * A098355 n - A193860 n : ℚ) / 2

end

end A193853.P10991864098347739367

namespace A193853

/-- `(3*A098355(n)-A193860(n))/2` -/
def P10991864098347739367.Spec : Prop :=
  ∀ n, P10991864098347739367.a n = (A193853 n : ℚ)

end A193853

/-! ## A193853.P3025840059019239993

`A193852(A061579(n))`
-/

namespace A193853.P3025840059019239993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193852 (A061579 n).toNat

end

end A193853.P3025840059019239993

namespace A193853

/-- `A193852(A061579(n))` -/
def P3025840059019239993.Spec : Prop :=
  ∀ n, P3025840059019239993.a n = A193853 n

end A193853

/-! ## A193853.P16529278629555717340

`A038207(A114327(n)+n)+3*T(n-1,k)` with `a(0)=1`
-/

namespace A193853.P16529278629555717340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A038207 (A114327 n + (n : ℤ)).toNat + 3 * SequenceMachineLib.triUp a n

end

end A193853.P16529278629555717340

namespace A193853

/-- `A038207(A114327(n)+n)+3*T(n-1,k)` -/
def P16529278629555717340.Spec : Prop :=
  ∀ n, P16529278629555717340.a n = A193853 n

end A193853

/-! ## A193853.P3056899570539774107

`(A098355(A007401(n+1))-A193860(n))/2`
-/

namespace A193853.P3056899570539774107
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A098355 (A007401 (n + 1)).toNat - A193860 n : ℚ) / 2

end

end A193853.P3056899570539774107

namespace A193853

/-- `(A098355(A007401(n+1))-A193860(n))/2` -/
def P3056899570539774107.Spec : Prop :=
  ∀ n, P3056899570539774107.a n = (A193853 n : ℚ)

end A193853

/-! ## A193853.P9377099089315167757

`A059268(n)*A106516(A014132(n+1))`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A193853

/-- `A059268(n)*A106516(A014132(n+1))` -/
def P9377099089315167757.Spec : Prop :=
  ∀ n, P9377099089315167757.a n = A193853 n

theorem P9377099089315167757.correct : P9377099089315167757.Spec := by
  intro n
  simp only [A193853]

end A193853

/-! ## A193853.P13323625773063498258

`A014682(A193851(n))`
-/

namespace A193853.P13323625773063498258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A193851 n).toNat

end

end A193853.P13323625773063498258

namespace A193853

/-- `A014682(A193851(n))` -/
def P13323625773063498258.Spec : Prop :=
  ∀ n, P13323625773063498258.a n = A193853 n

end A193853

/-! ## A193853.P10780981914550404537

`A273943(3*A098355(n)-A193860(n))`
-/

namespace A193853.P10780981914550404537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (3 * A098355 n - A193860 n).toNat

end

end A193853.P10780981914550404537

namespace A193853

/-- `A273943(3*A098355(n)-A193860(n))` -/
def P10780981914550404537.Spec : Prop :=
  ∀ n, P10780981914550404537.a n = A193853 n

end A193853

/-!
# A193854: Numbers m such that A062039(m) = 1.

The programs for A193854, there is no canonical definition to state claims against.
-/

/-! ## A193854.P726320035199369431

`eq[1, A062039(n)]`
-/

namespace A193854.P726320035199369431
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062039 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A193854.P726320035199369431

/-! ## A193854.P12689293472123392729

`lt[A062039(round(sqrt(n²+1))), 2]`
-/

namespace A193854.P12689293472123392729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062039 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A193854.P12689293472123392729

/-! ## A193854.P5677042418023915501

`eq[0, A193926(n-1)+a(n-1)]` with `a(0)=0`
-/

namespace A193854.P5677042418023915501
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  A193926 (n - 1) + f2 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A193854.P5677042418023915501

/-! ## A193854.P9399034410085817209

`lt[A000217(A062039(n)+2), 9]`
-/

namespace A193854.P9399034410085817209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A062039 n + 2).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A193854.P9399034410085817209

/-!
# A193856: Triangular array: the fission of (p(n,x)) by ((2x+1)^n), where p(n,x)=(x+1)^n.

The programs for A193856, the canonical program `A193856.P17185775944446071080` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193856 has offset 0).

The definition of A193856 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193856.P17185775944446071080

`A013610(n)+2*T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A193856

/-- `A013610(n)+2*T(n-1,k-1)` -/
def P17185775944446071080.Spec : Prop :=
  ∀ n, P17185775944446071080.a n = A193856 n

theorem P17185775944446071080.correct : P17185775944446071080.Spec := by
  intro n
  simp only [A193856]

end A193856

/-! ## A193856.P12158094405981068281

`A193857(char[A014132(n+1)]*A061579(n))`
-/

namespace A193856.P12158094405981068281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014132 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193857 (((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A061579 n).toNat

end

end A193856.P12158094405981068281

namespace A193856

/-- `A193857(char[A014132(n+1)]*A061579(n))` -/
def P12158094405981068281.Spec : Prop :=
  ∀ n, P12158094405981068281.a n = A193856 n

end A193856

/-! ## A193856.P10276125391408491702

`A193857(A061579(n))`
-/

namespace A193856.P10276125391408491702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193857 (A061579 n).toNat

end

end A193856.P10276125391408491702

namespace A193856

/-- `A193857(A061579(n))` -/
def P10276125391408491702.Spec : Prop :=
  ∀ n, P10276125391408491702.a n = A193856 n

end A193856

/-! ## A193856.P12140901253930434633

`A218979(A370380(n))`
-/

namespace A193856.P12140901253930434633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218979 (A370380 n).toNat

end

end A193856.P12140901253930434633

namespace A193856

/-- `A218979(A370380(n))` -/
def P12140901253930434633.Spec : Prop :=
  ∀ n, P12140901253930434633.a n = A193856 n

end A193856

/-!
# A193857: Mirror of the triangle A193856.

The programs for A193857, the canonical program `A193857.P17084923257493109386` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193857 has offset 0).

The definition of A193857 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193857.P17084923257493109386

`A027465(n)+2*T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A193857

/-- `A027465(n)+2*T(n-1,k)` -/
def P17084923257493109386.Spec : Prop :=
  ∀ n, P17084923257493109386.a n = A193857 n

theorem P17084923257493109386.correct : P17084923257493109386.Spec := by
  intro n
  simp only [A193857]

end A193857

/-! ## A193857.P6790699871647059023

`A193856(A061579(n))`
-/

namespace A193857.P6790699871647059023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193856 (A061579 n).toNat

end

end A193857.P6790699871647059023

namespace A193857

/-- `A193856(A061579(n))` -/
def P6790699871647059023.Spec : Prop :=
  ∀ n, P6790699871647059023.a n = A193857 n

end A193857

/-!
# A193858: Triangular array: the fission of ((x+1)^n) by ((2x+1)^n).

The programs for A193858, the canonical program `A193858.P7170798059563055956` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193858 has offset 0).

The definition of A193858 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193858.P6682773165627616612

`Δ[row(n)]+2*(T(n-1,k-1)+T(n-1,k))` with `a(0)=1`
-/

namespace A193858.P6682773165627616612
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + 2 * (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n)

end

end A193858.P6682773165627616612

namespace A193858

/-- `Δ[row(n)]+2*(T(n-1,k-1)+T(n-1,k))` -/
def P6682773165627616612.Spec : Prop :=
  ∀ n, P6682773165627616612.a n = A193858 n

end A193858

/-! ## A193858.P14174831348755897172

`T(n-1,k)+T(n-1,k-1)+T(n-1,k-1)+T(n-1,k)+Δ[row(n)]` with `a(0)=1`
-/

namespace A193858.P14174831348755897172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n + ((f1 (n + 1) : ℤ) - (f1 n : ℤ)))

end

end A193858.P14174831348755897172

namespace A193858

/-- `T(n-1,k)+T(n-1,k-1)+T(n-1,k-1)+T(n-1,k)+Δ[row(n)]` -/
def P14174831348755897172.Spec : Prop :=
  ∀ n, P14174831348755897172.a n = A193858 n

end A193858

/-! ## A193858.P16146416826714175001

`T(T(n-1,k), 2*T(n-1,k))+2*(T(n-1,k-1)+T(n-1,k))` with `a(0)=1`
-/

namespace A193858.P16146416826714175001
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUp a n : ℕ) : ℤ) (2 * SequenceMachineLib.triUp a n : ℤ) + 2 * (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n)

end

end A193858.P16146416826714175001

namespace A193858

/-- `T(T(n-1,k), 2*T(n-1,k))+2*(T(n-1,k-1)+T(n-1,k))` -/
def P16146416826714175001.Spec : Prop :=
  ∀ n, (P16146416826714175001.a n : ℤ) = A193858 n

end A193858

/-! ## A193858.P15888757419972137149

`or(2*(T(n-1,k)+T(n-1,k-1)), 2^(row(n)-col(n)))` with `a(0)=1`
-/

namespace A193858.P15888757419972137149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (2 * (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)) (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ)))

end

end A193858.P15888757419972137149

namespace A193858

/-- `or(2*(T(n-1,k)+T(n-1,k-1)), 2^(row(n)-col(n)))` -/
def P15888757419972137149.Spec : Prop :=
  ∀ n, P15888757419972137149.a n = A193858 n

end A193858

/-! ## A193858.P7105614574185081502

`A038208(n)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A193858.P7105614574185081502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A038208 n + SequenceMachineLib.triUpLeft a n

end

end A193858.P7105614574185081502

namespace A193858

/-- `A038208(n)+T(n-1,k-1)` -/
def P7105614574185081502.Spec : Prop :=
  ∀ n, P7105614574185081502.a n = A193858 n

end A193858

/-! ## A193858.P6840048618209986758

`2^(C(comp[∑[n]]-n, 2)-(n+1))*A193844(n)`
-/

namespace A193858.P6840048618209986758
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n + 1 : ℤ) : ℤ) * (A193844 n : ℚ)

end

end A193858.P6840048618209986758

namespace A193858

/-- `2^(C(comp[∑[n]]-n, 2)-(n+1))*A193844(n)` -/
def P6840048618209986758.Spec : Prop :=
  ∀ n, P6840048618209986758.a n = (A193858 n : ℚ)

end A193858

/-! ## A193858.P7170798059563055956

`A130321(n)*A193844(n)`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A193858

/-- `A130321(n)*A193844(n)` -/
def P7170798059563055956.Spec : Prop :=
  ∀ n, P7170798059563055956.a n = A193858 n

theorem P7170798059563055956.correct : P7170798059563055956.Spec := by
  intro n
  simp only [A193858]

end A193858

/-! ## A193858.P4351343277035624843

`sqrt(A262616(n))*A193844(n)`
-/

namespace A193858.P4351343277035624843
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A262616 n : ℝ) * (A193844 n : ℝ)

end

end A193858.P4351343277035624843

namespace A193858

/-- `sqrt(A262616(n))*A193844(n)` -/
def P4351343277035624843.Spec : Prop :=
  ∀ n, P4351343277035624843.a n = (A193858 n : ℝ)

end A193858

/-! ## A193858.P17638876878152225240

`A000079(A025581(n))*A193844(n)`
-/

namespace A193858.P17638876878152225240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A025581 n).toNat * A193844 n

end

end A193858.P17638876878152225240

namespace A193858

/-- `A000079(A025581(n))*A193844(n)` -/
def P17638876878152225240.Spec : Prop :=
  ∀ n, P17638876878152225240.a n = A193858 n

end A193858

/-! ## A193858.P15044966385189159821

`A059268(A061579(n))*A193844(n)`
-/

namespace A193858.P15044966385189159821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 (A061579 n).toNat * A193844 n

end

end A193858.P15044966385189159821

namespace A193858

/-- `A059268(A061579(n))*A193844(n)` -/
def P15044966385189159821.Spec : Prop :=
  ∀ n, P15044966385189159821.a n = A193858 n

end A193858

/-! ## A193858.P18115123606920979079

`A130321(n)*A193845(A061579(n))`
-/

namespace A193858.P18115123606920979079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130321 n * A193845 (A061579 n).toNat

end

end A193858.P18115123606920979079

namespace A193858

/-- `A130321(n)*A193845(A061579(n))` -/
def P18115123606920979079.Spec : Prop :=
  ∀ n, P18115123606920979079.a n = A193858 n

end A193858

/-! ## A193858.P8282830376189177202

`A193859(A061579(n))`
-/

namespace A193858.P8282830376189177202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193859 (A061579 n).toNat

end

end A193858.P8282830376189177202

namespace A193858

/-- `A193859(A061579(n))` -/
def P8282830376189177202.Spec : Prop :=
  ∀ n, P8282830376189177202.a n = A193858 n

end A193858

/-!
# A193859: Mirror of the triangle A193858.

The programs for A193859, the canonical program `A193859.P4797482589767653868` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193859 has offset 0).

The definition of A193859 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193859.P13090265650806964963

`char[∑[n]]+2*(T(n-1,k-1)+T(n-1,k))` with `a(0)=1`
-/

namespace A193859.P13090265650806964963
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (if ∃ j, f1 j = n then 1 else 0) + 2 * (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n)

end

end A193859.P13090265650806964963

namespace A193859

/-- `char[∑[n]]+2*(T(n-1,k-1)+T(n-1,k))` -/
def P13090265650806964963.Spec : Prop :=
  ∀ n, (P13090265650806964963.a n : ℤ) = A193859 n

end A193859

/-! ## A193859.P17173711848589754394

`or(2*(T(n-1,k)+T(n-1,k-1)), 2^col(n))` with `a(0)=1`
-/

namespace A193859.P17173711848589754394
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor (2 * (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)) (2 ^ SequenceMachineLib.triCol n)

end

end A193859.P17173711848589754394

namespace A193859

/-- `or(2*(T(n-1,k)+T(n-1,k-1)), 2^col(n))` -/
def P17173711848589754394.Spec : Prop :=
  ∀ n, (P17173711848589754394.a n : ℤ) = A193859 n

end A193859

/-! ## A193859.P9013421841944403972

`char[∑[n]]+T(n-1,k)+T(n-1,k-1)+T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A193859.P9013421841944403972
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (if ∃ j, f1 j = n then 1 else 0) + (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n) + (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A193859.P9013421841944403972

namespace A193859

/-- `char[∑[n]]+T(n-1,k)+T(n-1,k-1)+T(n-1,k)+T(n-1,k-1)` -/
def P9013421841944403972.Spec : Prop :=
  ∀ n, (P9013421841944403972.a n : ℤ) = A193859 n

end A193859

/-! ## A193859.P4580669242693494030

`T(n-1,k)+2*(T(n-1,k-1)+T(n-1,k)-(T(n-2,k-1)+T(n-2,k)))` with `a(0)=1`
-/

namespace A193859.P4580669242693494030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + 2 * (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n - (SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triUp2 a n))

end

end A193859.P4580669242693494030

namespace A193859

/-- `T(n-1,k)+2*(T(n-1,k-1)+T(n-1,k)-(T(n-2,k-1)+T(n-2,k)))` -/
def P4580669242693494030.Spec : Prop :=
  ∀ n, P4580669242693494030.a n = A193859 n

end A193859

/-! ## A193859.P15850711082407740310

`2*(T(n-1,k-1)+T(n-1,k))+round(sqrt(2*n+1))-round(sqrt(2*n))` with `a(0)=1`
-/

namespace A193859.P15850711082407740310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n) + (SequenceMachineLib.roundAway (Real.sqrt (2 * n + 1 : ℝ)) - SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ)))

end

end A193859.P15850711082407740310

namespace A193859

/-- `2*(T(n-1,k-1)+T(n-1,k))+round(sqrt(2*n+1))-round(sqrt(2*n))` -/
def P15850711082407740310.Spec : Prop :=
  ∀ n, P15850711082407740310.a n = A193859 n

end A193859

/-! ## A193859.P14140132779321634677

`A038208(n)+T(n-1,k)` with `a(0)=1`
-/

namespace A193859.P14140132779321634677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A038208 n + SequenceMachineLib.triUp a n

end

end A193859.P14140132779321634677

namespace A193859

/-- `A038208(n)+T(n-1,k)` -/
def P14140132779321634677.Spec : Prop :=
  ∀ n, P14140132779321634677.a n = A193859 n

end A193859

/-! ## A193859.P10375622355373385614

`2^(n-C(∑[char[∑[n]]], 2))*A193845(n)`
-/

namespace A193859.P10375622355373385614
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ) : ℤ) * (A193845 n : ℚ)

end

end A193859.P10375622355373385614

namespace A193859

/-- `2^(n-C(∑[char[∑[n]]], 2))*A193845(n)` -/
def P10375622355373385614.Spec : Prop :=
  ∀ n, P10375622355373385614.a n = (A193859 n : ℚ)

end A193859

/-! ## A193859.P4797482589767653868

`A059268(n)*A193845(n)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A193859

/-- `A059268(n)*A193845(n)` -/
def P4797482589767653868.Spec : Prop :=
  ∀ n, P4797482589767653868.a n = A193859 n

theorem P4797482589767653868.correct : P4797482589767653868.Spec := by
  intro n
  simp only [A193859]

end A193859

/-! ## A193859.P4718531191825635957

`2^A002262(n)*A193845(n)`
-/

namespace A193859.P4718531191825635957
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A002262 n : ℤ) * (A193845 n : ℚ)

end

end A193859.P4718531191825635957

namespace A193859

/-- `2^A002262(n)*A193845(n)` -/
def P4718531191825635957.Spec : Prop :=
  ∀ n, P4718531191825635957.a n = (A193859 n : ℚ)

end A193859

/-! ## A193859.P14376091355322808645

`or(1, A193817(n))*A059268(n)`
-/

namespace A193859.P14376091355322808645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A193817 n) * A059268 n

end

end A193859.P14376091355322808645

namespace A193859

/-- `or(1, A193817(n))*A059268(n)` -/
def P14376091355322808645.Spec : Prop :=
  ∀ n, P14376091355322808645.a n = A193859 n

end A193859

/-! ## A193859.P6268166780582080183

`A193858(A061579(n))`
-/

namespace A193859.P6268166780582080183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193858 (A061579 n).toNat

end

end A193859.P6268166780582080183

namespace A193859

/-- `A193858(A061579(n))` -/
def P6268166780582080183.Spec : Prop :=
  ∀ n, P6268166780582080183.a n = A193859 n

end A193859

/-! ## A193859.P10970886082834149645

`A059268(n)*A193844(A061579(n))`
-/

namespace A193859.P10970886082834149645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A193844 (A061579 n).toNat

end

end A193859.P10970886082834149645

namespace A193859

/-- `A059268(n)*A193844(A061579(n))` -/
def P10970886082834149645.Spec : Prop :=
  ∀ n, P10970886082834149645.a n = A193859 n

end A193859

/-! ## A193859.P3489539635762177879

`A130321(A061579(n))*A193845(n)`
-/

namespace A193859.P3489539635762177879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130321 (A061579 n).toNat * A193845 n

end

end A193859.P3489539635762177879

namespace A193859

/-- `A130321(A061579(n))*A193845(n)` -/
def P3489539635762177879.Spec : Prop :=
  ∀ n, P3489539635762177879.a n = A193859 n

end A193859

/-! ## A193859.P2913672507623946592

`A059268(n)*A112857(comp[∑[n]])`
-/

namespace A193859.P2913672507623946592
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A112857 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A193859.P2913672507623946592

namespace A193859

/-- `A059268(n)*A112857(comp[∑[n]])` -/
def P2913672507623946592.Spec : Prop :=
  ∀ n, P2913672507623946592.a n = A193859 n

end A193859

/-!
# A193860: Triangular array: the fission of ((2x+1)^n) by (q(n,x)), where q(n,x)=x^n+x^(n-1)+...+x+1.

The programs for A193860, the canonical program `A193860.P5778582690362671137` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193860 has offset 0).

The definition of A193860 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9730 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193860.P7177234578356419299

`A193861(A061579(n))`
-/

namespace A193860.P7177234578356419299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193861 (A061579 n).toNat

end

end A193860.P7177234578356419299

namespace A193860

/-- `A193861(A061579(n))` -/
def P7177234578356419299.Spec : Prop :=
  ∀ n, P7177234578356419299.a n = A193860 n

end A193860

/-! ## A193860.P5778582690362671137

`A112626(A099375(n)+1+n)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A193860

/-- `A112626(A099375(n)+1+n)` -/
def P5778582690362671137.Spec : Prop :=
  ∀ n, P5778582690362671137.a n = A193860 n

theorem P5778582690362671137.correct : P5778582690362671137.Spec := by
  intro n
  simp only [A193860]

end A193860

/-! ## A193860.P15479142779252145045

`A193823(lt[1, T(n-1,k-1)+T(n-1,k)])` with `a(0)=0, a(1)=0, a(2)=1, a(3)=3, a(4)=0, a(5)=0`
-/

namespace A193860.P15479142779252145045
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1, 3, 0, 0] fun n f2 =>
  SequenceMachineLib.triUpLeft f2 n + SequenceMachineLib.triUp f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193823 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A193860.P15479142779252145045

namespace A193860

/-- `A193823(lt[1, T(n-1,k-1)+T(n-1,k)])` -/
def P15479142779252145045.Spec : Prop :=
  ∀ n, P15479142779252145045.a n = A193860 n

end A193860

/-! ## A193860.P9918997729030110642

`A123883(A343599(n))`
-/

namespace A193860.P9918997729030110642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123883 (A343599 n).toNat

end

end A193860.P9918997729030110642

namespace A193860

/-- `A123883(A343599(n))` -/
def P9918997729030110642.Spec : Prop :=
  ∀ n, P9918997729030110642.a n = A193860 n

end A193860

/-! ## A193860.P14213294193769177330

`A167047(A153278(n+1))`
-/

namespace A193860.P14213294193769177330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167047 (A153278 (n + 1)).toNat

end

end A193860.P14213294193769177330

namespace A193860

/-- `A167047(A153278(n+1))` -/
def P14213294193769177330.Spec : Prop :=
  ∀ n, P14213294193769177330.a n = A193860 n

end A193860

/-!
# A193861: Mirror of the triangle A193860.

The programs for A193861, the canonical program `A193861.P1411449374164713067` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193861 has offset 0).

The definition of A193861 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193861.P1411449374164713067

`A038207(n)+3*T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A193861

/-- `A038207(n)+3*T(n-1,k)` -/
def P1411449374164713067.Spec : Prop :=
  ∀ n, P1411449374164713067.a n = A193861 n

theorem P1411449374164713067.correct : P1411449374164713067.Spec := by
  intro n
  simp only [A193861]

end A193861

/-! ## A193861.P9128705314445459784

`A193860(row(n)-2*col(n)+n)`
-/

namespace A193861.P9128705314445459784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193860 ((SequenceMachineLib.triRow n : ℤ) - (2 * SequenceMachineLib.triCol n : ℤ) + (n : ℤ)).toNat

end

end A193861.P9128705314445459784

namespace A193861

/-- `A193860(row(n)-2*col(n)+n)` -/
def P9128705314445459784.Spec : Prop :=
  ∀ n, P9128705314445459784.a n = A193861 n

end A193861

/-! ## A193861.P12529889381830709801

`A112626(comp[∑[n]])`
-/

namespace A193861.P12529889381830709801
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112626 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A193861.P12529889381830709801

namespace A193861

/-- `A112626(comp[∑[n]])` -/
def P12529889381830709801.Spec : Prop :=
  ∀ n, P12529889381830709801.a n = A193861 n

end A193861

/-! ## A193861.P7345561815897491283

`A193824(lt[1, A002262(n)])`
-/

namespace A193861.P7345561815897491283
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193824 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A193861.P7345561815897491283

namespace A193861

/-- `A193824(lt[1, A002262(n)])` -/
def P7345561815897491283.Spec : Prop :=
  ∀ n, P7345561815897491283.a n = A193861 n

end A193861

/-!
# A193862: Mirror of the triangle A115068.

The programs for A193862, the canonical program `A193862.P3137532097195039250` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193862 has offset 0).

The definition of A193862 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193862.P11100926325434170157

`C(row(n)+1, col(n)+1)/2*2^(col(n)+1)`
-/

namespace A193862.P11100926325434170157
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n + 1) (SequenceMachineLib.triCol n + 1) : ℚ) / 2 * (2 ^ (SequenceMachineLib.triCol n + 1) : ℚ)

end

end A193862.P11100926325434170157

namespace A193862

/-- `C(row(n)+1, col(n)+1)/2*2^(col(n)+1)` -/
def P11100926325434170157.Spec : Prop :=
  ∀ n, P11100926325434170157.a n = (A193862 n : ℚ)

/-- Found by the tactic `unfold_ring`. -/
theorem P11100926325434170157.correct : P11100926325434170157.Spec := by
  sequence_tactic Tactics.unfold_ring [A193862] [A193862.P11100926325434170157.a, A193862.P3137532097195039250.a] []

end A193862

/-! ## A193862.P4761275302760284029

`T(n-1,k)+2*T(n-1,k-1)+char[∑[n]]` with `a(0)=1`
-/

namespace A193862.P4761275302760284029
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (2 * SequenceMachineLib.triUpLeft a n + (if ∃ j, f1 j = n then 1 else 0))

end

end A193862.P4761275302760284029

namespace A193862

/-- `T(n-1,k)+2*T(n-1,k-1)+char[∑[n]]` -/
def P4761275302760284029.Spec : Prop :=
  ∀ n, (P4761275302760284029.a n : ℤ) = A193862 n

end A193862

/-! ## A193862.P8162687777270587630

`char[∑[n]]+T(n-1,k-1)+T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A193862.P8162687777270587630
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (if ∃ j, f1 j = n then 1 else 0) + (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A193862.P8162687777270587630

namespace A193862

/-- `char[∑[n]]+T(n-1,k-1)+T(n-1,k)+T(n-1,k-1)` -/
def P8162687777270587630.Spec : Prop :=
  ∀ n, (P8162687777270587630.a n : ℤ) = A193862 n

end A193862

/-! ## A193862.P7909521389136092947

`2*(T(n-1,k-1)+T(n-1,k)-T(n-2,k-1))-T(n-2,k)` with `a(0)=1`
-/

namespace A193862.P7909521389136092947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n - SequenceMachineLib.triUp2Left a n) - SequenceMachineLib.triUp2 a n

end

end A193862.P7909521389136092947

namespace A193862

/-- `2*(T(n-1,k-1)+T(n-1,k)-T(n-2,k-1))-T(n-2,k)` -/
def P7909521389136092947.Spec : Prop :=
  ∀ n, P7909521389136092947.a n = A193862 n

end A193862

/-! ## A193862.P15088693683638509116

`T(T(n-1,k-1), 2*T(n-1,k-1))+T(n-1,k)+2*T(n-1,k-1)` with `a(0)=1`
-/

namespace A193862.P15088693683638509116
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) (2 * SequenceMachineLib.triUpLeft a n : ℤ) + SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n

end

end A193862.P15088693683638509116

namespace A193862

/-- `T(T(n-1,k-1), 2*T(n-1,k-1))+T(n-1,k)+2*T(n-1,k-1)` -/
def P15088693683638509116.Spec : Prop :=
  ∀ n, (P15088693683638509116.a n : ℤ) = A193862 n

end A193862

/-! ## A193862.P6927481027424225012

`T(n-1,k)+2^col(n)*C(row(n), col(n))` with `a(0)=1`
-/

namespace A193862.P6927481027424225012
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + 2 ^ SequenceMachineLib.triCol n * Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n)

end

end A193862.P6927481027424225012

namespace A193862

/-- `T(n-1,k)+2^col(n)*C(row(n), col(n))` -/
def P6927481027424225012.Spec : Prop :=
  ∀ n, (P6927481027424225012.a n : ℤ) = A193862 n

end A193862

/-! ## A193862.P3137532097195039250

`2^col(n)*C(row(n)+1, col(n)+1)`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A193862

/-- `2^col(n)*C(row(n)+1, col(n)+1)` -/
def P3137532097195039250.Spec : Prop :=
  ∀ n, (P3137532097195039250.a n : ℤ) = A193862 n

theorem P3137532097195039250.correct : P3137532097195039250.Spec := by
  intro n
  simp only [A193862]

end A193862

/-! ## A193862.P16832138316196581514

`round(sqrt(2*n+1))-round(sqrt(2*n))+2*T(n-1,k-1)+T(n-1,k)` with `a(0)=1`
-/

namespace A193862.P16832138316196581514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.roundAway (Real.sqrt (2 * n + 1 : ℝ)) - SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ)) + (2 * SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n)

end

end A193862.P16832138316196581514

namespace A193862

/-- `round(sqrt(2*n+1))-round(sqrt(2*n))+2*T(n-1,k-1)+T(n-1,k)` -/
def P16832138316196581514.Spec : Prop :=
  ∀ n, P16832138316196581514.a n = A193862 n

end A193862

/-! ## A193862.P13581982186349239620

`A013609(n)+T(n-1,k)` with `a(0)=1`
-/

namespace A193862.P13581982186349239620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A013609 n + SequenceMachineLib.triUp a n

end

end A193862.P13581982186349239620

namespace A193862

/-- `A013609(n)+T(n-1,k)` -/
def P13581982186349239620.Spec : Prop :=
  ∀ n, P13581982186349239620.a n = A193862 n

end A193862

/-! ## A193862.P10911702425125676029

`A276985(n+1)/2`
-/

namespace A193862.P10911702425125676029
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276985 (n + 1) : ℚ) / 2

end

end A193862.P10911702425125676029

namespace A193862

/-- `A276985(n+1)/2` -/
def P10911702425125676029.Spec : Prop :=
  ∀ n, P10911702425125676029.a n = (A193862 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10911702425125676029.correct : P10911702425125676029.Spec := by
  sequence_tactic Tactics.unfold_references [A193862] [A193862.P10911702425125676029.a, A193862.P3137532097195039250.a] [A276985, A276985.P13607945102415289488.a] {features := ["choose"]}

end A193862

/-! ## A193862.P9878258552199224584

`A193819(n)+char[∑[n+1]]`
-/

namespace A193862.P9878258552199224584
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193819 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A193862.P9878258552199224584

namespace A193862

/-- `A193819(n)+char[∑[n+1]]` -/
def P9878258552199224584.Spec : Prop :=
  ∀ n, P9878258552199224584.a n = A193862 n

end A193862

/-! ## A193862.P608042678390646429

`A059268(n)*A135278(n)`
-/

namespace A193862.P608042678390646429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A135278 n

end

end A193862.P608042678390646429

namespace A193862

/-- `A059268(n)*A135278(n)` -/
def P608042678390646429.Spec : Prop :=
  ∀ n, P608042678390646429.a n = A193862 n

end A193862

/-! ## A193862.P5311905234433237705

`A133341(n)*A238303(n)`
-/

namespace A193862.P5311905234433237705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133341 n * A238303 n

end

end A193862.P5311905234433237705

namespace A193862

/-- `A133341(n)*A238303(n)` -/
def P5311905234433237705.Spec : Prop :=
  ∀ n, P5311905234433237705.a n = A193862 n

end A193862

/-! ## A193862.P11608592595054882092

`A059268(n)*A074909(n+1)`
-/

namespace A193862.P11608592595054882092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A074909 (n + 1)

end

end A193862.P11608592595054882092

namespace A193862

/-- `A059268(n)*A074909(n+1)` -/
def P11608592595054882092.Spec : Prop :=
  ∀ n, P11608592595054882092.a n = A193862 n

end A193862

/-! ## A193862.P1824126250383449745

`A143376(n+1)/A130321(n)`
-/

namespace A193862.P1824126250383449745
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A143376 (n + 1) : ℚ) / (A130321 n : ℚ)

end

end A193862.P1824126250383449745

namespace A193862

/-- `A143376(n+1)/A130321(n)` -/
def P1824126250383449745.Spec : Prop :=
  ∀ n, P1824126250383449745.a n = (A193862 n : ℚ)

end A193862

/-! ## A193862.P15352205589935891095

`A007318(comp[∑[n]])*A059268(n)`
-/

namespace A193862.P15352205589935891095
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) * A059268 n

end

end A193862.P15352205589935891095

namespace A193862

/-- `A007318(comp[∑[n]])*A059268(n)` -/
def P15352205589935891095.Spec : Prop :=
  ∀ n, P15352205589935891095.a n = A193862 n

end A193862

/-! ## A193862.P12608074657288360025

`(A209757(n+1)+A013609(n))/2`
-/

namespace A193862.P12608074657288360025
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A209757 (n + 1) + A013609 n : ℚ) / 2

end

end A193862.P12608074657288360025

namespace A193862

/-- `(A209757(n+1)+A013609(n))/2` -/
def P12608074657288360025.Spec : Prop :=
  ∀ n, P12608074657288360025.a n = (A193862 n : ℚ)

end A193862

/-! ## A193862.P4162229941810707150

`(A209761(n+1)+A209706(n+1))/2`
-/

namespace A193862.P4162229941810707150
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A209761 (n + 1) + A209706 (n + 1) : ℚ) / 2

end

end A193862.P4162229941810707150

namespace A193862

/-- `(A209761(n+1)+A209706(n+1))/2` -/
def P4162229941810707150.Spec : Prop :=
  ∀ n, P4162229941810707150.a n = (A193862 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4162229941810707150.correct : P4162229941810707150.Spec := by
  sequence_tactic Tactics.unfold_references [A193862] [A193862.P4162229941810707150.a, A193862.P3137532097195039250.a] [A209706, A209706.P17699265836413530497.a, A209761, A209761.P11541625464705178303.a, A276985, A276985.P13607945102415289488.a] {features := ["choose"]}

end A193862

/-! ## A193862.P8924904047799687883

`(A210234(n+1)+A210233(n+1))/2`
-/

namespace A193862.P8924904047799687883
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A210234 (n + 1) + A210233 (n + 1) : ℚ) / 2

end

end A193862.P8924904047799687883

namespace A193862

/-- `(A210234(n+1)+A210233(n+1))/2` -/
def P8924904047799687883.Spec : Prop :=
  ∀ n, P8924904047799687883.a n = (A193862 n : ℚ)

end A193862

/-! ## A193862.P4531523050766541660

`A193844(n)+Δ[A193844(n)/2]`
-/

namespace A193862.P4531523050766541660
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193844 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193844 n : ℚ) + (f1 (n + 1) - f1 n)

end

end A193862.P4531523050766541660

namespace A193862

/-- `A193844(n)+Δ[A193844(n)/2]` -/
def P4531523050766541660.Spec : Prop :=
  ∀ n, P4531523050766541660.a n = (A193862 n : ℚ)

end A193862

/-!
# A193865: a(n) = (A187108(n+1)-A187108(n))/2.

The programs for A193865, there is no canonical definition to state claims against.
-/

/-! ## A193865.P4429946743940621102

`(A187108(n+2)-A187108(n+1))/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A193865.P4429946743940621102
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A187108 (n + 2) - A187108 (n + 1) : ℚ) / 2

end

end A193865.P4429946743940621102

/-! ## A193865.P5177079735107290876

`runs[∑[A213672(2*n+1)]]`
-/

namespace A193865.P5177079735107290876
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213672 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A193865.P5177079735107290876

/-! ## A193865.P14759332061232439743

`runs[∑[A222118(2*n+1)]]`
-/

namespace A193865.P14759332061232439743
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222118 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A193865.P14759332061232439743

/-! ## A193865.P6268611830525810425

`Δ[record[A070167(2*n+1)/2]]`
-/

namespace A193865.P6268611830525810425
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A070167 (2 * n + 1) : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A193865.P6268611830525810425

/-! ## A193865.P2550504248171895392

`Δ[∩[2*n+1, A061641(n+1)]/2]`
-/

namespace A193865.P2550504248171895392
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061641 (n + 1)

open Classical in
def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∧ ∃ j, f3 j = (x : ℤ)) n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A193865.P2550504248171895392

/-! ## A193865.P5416265698592989969

`Δ[∩[2*n+1, A177729(n+1)]/2]`
-/

namespace A193865.P5416265698592989969
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177729 (n + 1)

open Classical in
def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∧ ∃ j, f3 j = (x : ℤ)) n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A193865.P5416265698592989969

/-! ## A193865.P13994533466333025952

`A000006(Δ[∩[2*n+1, A177729(n+1)]])`
-/

namespace A193865.P13994533466333025952
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177729 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∧ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000006 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A193865.P13994533466333025952

/-! ## A193865.P18116907423728415865

`A000720(Δ[∩[2*n+1, A177729(n+1)]])`
-/

namespace A193865.P18116907423728415865
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177729 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∧ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A193865.P18116907423728415865

/-! ## A193865.P970569679998704543

`A001221(Δ[∩[2*n+1, A061641(n+1)]]!)`
-/

namespace A193865.P970569679998704543
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061641 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∧ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (Nat.factorial ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat)

end

end A193865.P970569679998704543

/-! ## A193865.P17701305703388460580

`Δ[A187108(n+1)]/2`
-/

namespace A193865.P17701305703388460580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187108 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / 2

end

end A193865.P17701305703388460580

/-!
# A193866: Even pentagonal numbers divided by 2.

The programs for A193866, the canonical program `A193866.P8340605696835954279` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193866 has offset 0).

The definition of A193866 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193866.P5633482880369532027

`ogf((6x+5x^2+12x^3+x^4)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A193866.P5633482880369532027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6, 5, 12, 1] [1, -1, -2, 2, 1, -1] n

end

end A193866.P5633482880369532027

namespace A193866

/-- `ogf((6x+5x^2+12x^3+x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P5633482880369532027.Spec : Prop :=
  ∀ n, P5633482880369532027.a n = A193866 n

/-- Found by the tactic `generating_function`. -/
theorem P5633482880369532027.correct : P5633482880369532027.Spec := by
  sequence_tactic Tactics.generating_function [A193866] [A193866.P5633482880369532027.a, A193866.P8340605696835954279.a] [] {numerator := [0, 6, 5, 12, 1], denominator := [1, -1, -2, 2, 1, -1], expansion := "program", seeds := 5, shifts := [1, 2, 3, 4, 5], features := []}

end A193866

/-! ## A193866.P9500215189438324938

`1/16*(1-3*(-1)^n+12*n)*(1-(-1)^n+4*n)`
-/

namespace A193866.P9500215189438324938
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 16 * (1 - 3 * (-1) ^ n + (12 * n : ℤ) : ℚ) * (1 - (-1) ^ n + (4 * n : ℤ) : ℚ)

end

end A193866.P9500215189438324938

namespace A193866

/-- `1/16*(1-3*(-1)^n+12*n)*(1-(-1)^n+4*n)` -/
def P9500215189438324938.Spec : Prop :=
  ∀ n, P9500215189438324938.a n = (A193866 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P9500215189438324938.correct : P9500215189438324938.Spec := by
  sequence_tactic Tactics.recursion_induction [A193866] [A193866.P9500215189438324938.a, A193866.P8340605696835954279.a] [] {seeds := 5, shifts := [1, 2, 3, 4, 5], recursive := "canonical"}

end A193866

/-! ## A193866.P8340605696835954279

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=6, a(2)=11, a(3)=35, a(4)=46`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A193866

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P8340605696835954279.Spec : Prop :=
  ∀ n, P8340605696835954279.a n = A193866 n

theorem P8340605696835954279.correct : P8340605696835954279.Spec := by
  intro n
  simp only [A193866]

end A193866

/-! ## A193866.P18047041084562276404

`A014633(n)/2`
-/

namespace A193866.P18047041084562276404
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014633 n : ℚ) / 2

end

end A193866.P18047041084562276404

namespace A193866

/-- `A014633(n)/2` -/
def P18047041084562276404.Spec : Prop :=
  ∀ n, P18047041084562276404.a n = (A193866 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18047041084562276404.correct : P18047041084562276404.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193866] [A193866.P18047041084562276404.a, A193866.P8340605696835954279.a] [A014633, A014633.P11082921280104602440.a]

end A193866

/-! ## A193866.P12691488487226212340

`∑[(3*n)²]/or(1, n)-comp[or(2, n)-1]`
-/

namespace A193866.P12691488487226212340
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (3 * n) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 2 n : ℤ) - 1

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (Nat.lor 1 n : ℚ) - (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℚ)

end

end A193866.P12691488487226212340

namespace A193866

/-- `∑[(3*n)²]/or(1, n)-comp[or(2, n)-1]` -/
def P12691488487226212340.Spec : Prop :=
  ∀ n, P12691488487226212340.a n = (A193866 n : ℚ)

end A193866

/-! ## A193866.P10454430400457877154

`3*∑[2*lcm(2, n)]+1-∑[∑[5^(n%2)]]`
-/

namespace A193866.P10454430400457877154
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.lcm 2 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 ^ (n % 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((3 * (∑ j ∈ Finset.range (n + 1), f1 j) + 1 : ℕ) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A193866.P10454430400457877154

namespace A193866

/-- `3*∑[2*lcm(2, n)]+1-∑[∑[5^(n%2)]]` -/
def P10454430400457877154.Spec : Prop :=
  ∀ n, P10454430400457877154.a n = A193866 n

end A193866

/-! ## A193866.P4919183631095714956

`sqrt(A014770(n))/2`
-/

namespace A193866.P4919183631095714956
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A014770 n : ℝ) / 2

end

end A193866.P4919183631095714956

namespace A193866

/-- `sqrt(A014770(n))/2` -/
def P4919183631095714956.Spec : Prop :=
  ∀ n, P4919183631095714956.a n = (A193866 n : ℝ)

end A193866

/-! ## A193866.P10610580940487989385

`A062725(n)-A322462(n)`
-/

namespace A193866.P10610580940487989385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062725 n - A322462 n

end

end A193866.P10610580940487989385

namespace A193866

/-- `A062725(n)-A322462(n)` -/
def P10610580940487989385.Spec : Prop :=
  ∀ n, P10610580940487989385.a n = A193866 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10610580940487989385.correct : P10610580940487989385.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193866] [A193866.P10610580940487989385.a, A193866.P8340605696835954279.a] [A062725, A062725.P4340676513485192541.a, A322462, A322462.P17833374923224198763.a]

end A193866

/-! ## A193866.P18408568598132112716

`A298037(n)-A095894(n)`
-/

namespace A193866.P18408568598132112716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298037 n - A095894 n

end

end A193866.P18408568598132112716

namespace A193866

/-- `A298037(n)-A095894(n)` -/
def P18408568598132112716.Spec : Prop :=
  ∀ n, P18408568598132112716.a n = A193866 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18408568598132112716.correct : P18408568598132112716.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193866] [A193866.P18408568598132112716.a, A193866.P8340605696835954279.a] [A095894, A095894.P12730925004535025806.a, A298037, A298037.P14775450017104398403.a]

end A193866

/-! ## A193866.P10684088478858221573

`A014601(n)²-A074378(n)`
-/

namespace A193866.P10684088478858221573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014601 n ^ 2 - A074378 n

end

end A193866.P10684088478858221573

namespace A193866

/-- `A014601(n)²-A074378(n)` -/
def P10684088478858221573.Spec : Prop :=
  ∀ n, P10684088478858221573.a n = A193866 n

end A193866

/-! ## A193866.P1841986765489649491

`A274757(n+1)-A014601(n)`
-/

namespace A193866.P1841986765489649491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274757 (n + 1) - A014601 n

end

end A193866.P1841986765489649491

namespace A193866

/-- `A274757(n+1)-A014601(n)` -/
def P1841986765489649491.Spec : Prop :=
  ∀ n, P1841986765489649491.a n = A193866 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1841986765489649491.correct : P1841986765489649491.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193866] [A193866.P1841986765489649491.a, A193866.P8340605696835954279.a] [A014601, A014601.P15167012504094999713.a, A274757, A274757.P1228697165143221078.a]

end A193866

/-! ## A193866.P12295928093384403683

`lcm(A014682(n), A153285(n+1))`
-/

namespace A193866.P12295928093384403683
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A014682 n) (A153285 (n + 1))

end

end A193866.P12295928093384403683

namespace A193866

/-- `lcm(A014682(n), A153285(n+1))` -/
def P12295928093384403683.Spec : Prop :=
  ∀ n, (P12295928093384403683.a n : ℤ) = A193866 n

end A193866

/-! ## A193866.P7485740944721311102

`A016921(n)*A110654(n)-n`
-/

namespace A193866.P7485740944721311102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016921 n * A110654 n - (n : ℤ)

end

end A193866.P7485740944721311102

namespace A193866

/-- `A016921(n)*A110654(n)-n` -/
def P7485740944721311102.Spec : Prop :=
  ∀ n, P7485740944721311102.a n = A193866 n

end A193866

/-! ## A193866.P6928883928260229855

`2*A007494(n)²-A005449(n)`
-/

namespace A193866.P6928883928260229855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007494 n ^ 2 - A005449 n

end

end A193866.P6928883928260229855

namespace A193866

/-- `2*A007494(n)²-A005449(n)` -/
def P6928883928260229855.Spec : Prop :=
  ∀ n, P6928883928260229855.a n = A193866 n

end A193866

/-! ## A193866.P10394907179613996229

`A014601(n)²-A014494(n)/2`
-/

namespace A193866.P10394907179613996229
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014601 n ^ 2 : ℚ) - (A014494 n : ℚ) / 2

end

end A193866.P10394907179613996229

namespace A193866

/-- `A014601(n)²-A014494(n)/2` -/
def P10394907179613996229.Spec : Prop :=
  ∀ n, P10394907179613996229.a n = (A193866 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10394907179613996229.correct : P10394907179613996229.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193866] [A193866.P10394907179613996229.a, A193866.P8340605696835954279.a] [A014494, A014494.P4970245120649333827.a, A014601, A014601.P15167012504094999713.a]

end A193866

/-! ## A193866.P14863980290104620334

`n*A168328(n+1)-A004526(n)`
-/

namespace A193866.P14863980290104620334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A168328 (n + 1) - A004526 n

end

end A193866.P14863980290104620334

namespace A193866

/-- `n*A168328(n+1)-A004526(n)` -/
def P14863980290104620334.Spec : Prop :=
  ∀ n, P14863980290104620334.a n = A193866 n

end A193866

/-! ## A193866.P4952986086182442490

`A014494(n)+A074378(n)-A014601(n)`
-/

namespace A193866.P4952986086182442490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014494 n + (A074378 n - A014601 n)

end

end A193866.P4952986086182442490

namespace A193866

/-- `A014494(n)+A074378(n)-A014601(n)` -/
def P4952986086182442490.Spec : Prop :=
  ∀ n, P4952986086182442490.a n = A193866 n

end A193866

/-! ## A193866.P8704595372684524297

`A004526(n+1)*(6*n+1)-n`
-/

namespace A193866.P8704595372684524297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (n + 1) * (6 * n + 1 : ℤ) - (n : ℤ)

end

end A193866.P8704595372684524297

namespace A193866

/-- `A004526(n+1)*(6*n+1)-n` -/
def P8704595372684524297.Spec : Prop :=
  ∀ n, P8704595372684524297.a n = A193866 n

end A193866

/-! ## A193866.P12457064096282657948

`A123108(n+1)*(6*n+1)-n`
-/

namespace A193866.P12457064096282657948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (n + 1) * (6 * n + 1 : ℤ) - (n : ℤ)

end

end A193866.P12457064096282657948

namespace A193866

/-- `A123108(n+1)*(6*n+1)-n` -/
def P12457064096282657948.Spec : Prop :=
  ∀ n, P12457064096282657948.a n = A193866 n

end A193866

/-! ## A193866.P1856154785383766481

`A005843(n)*A168237(n+1)-A004526(n)`
-/

namespace A193866.P1856154785383766481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n * A168237 (n + 1) - A004526 n

end

end A193866.P1856154785383766481

namespace A193866

/-- `A005843(n)*A168237(n+1)-A004526(n)` -/
def P1856154785383766481.Spec : Prop :=
  ∀ n, P1856154785383766481.a n = A193866 n

end A193866

/-!
# A193867: Odd central polygonal numbers.

The programs for A193867, the canonical program `A193867.P15975463476327367108` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193867 has offset 1).

The definition of A193867 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193867.P2081643532253492587

`ogf((1+6x+2x^2+6x^3+x^4)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A193867.P2081643532253492587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, 2, 6, 1] [1, -1, -2, 2, 1, -1] n

end

end A193867.P2081643532253492587

namespace A193867

/-- `ogf((1+6x+2x^2+6x^3+x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P2081643532253492587.Spec : Prop :=
  ∀ n, P2081643532253492587.a n = A193867 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2081643532253492587.correct : P2081643532253492587.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193867] [A193867.P2081643532253492587.a, A193867.P15975463476327367108.a] [A014494, A014494.P4970245120649333827.a]

end A193867

/-! ## A193867.P10990596069639619377

`(4*(n+1)²+2*(-1)^(n+1)*(n+1)-4*(n+1)-(-1)^(n+1)+3)/2`
-/

namespace A193867.P10990596069639619377
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 * (n + 1) ^ 2 : ℤ) + 2 * (-1) ^ (n + 1) * (n + 1 : ℤ) - (4 * (n + 1) : ℤ) - (-1) ^ (n + 1) + 3 : ℚ) / 2

end

end A193867.P10990596069639619377

namespace A193867

/-- `(4*(n+1)²+2*(-1)^(n+1)*(n+1)-4*(n+1)-(-1)^(n+1)+3)/2` -/
def P10990596069639619377.Spec : Prop :=
  ∀ n, P10990596069639619377.a n = (A193867 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10990596069639619377.correct : P10990596069639619377.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193867] [A193867.P10990596069639619377.a, A193867.P15975463476327367108.a] [A014494, A014494.P4970245120649333827.a]

end A193867

/-! ## A193867.P15975463476327367108

`1+A014494(n)`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A193867

/-- `1+A014494(n)` -/
def P15975463476327367108.Spec : Prop :=
  ∀ n, P15975463476327367108.a n = A193867 (n + 1)

theorem P15975463476327367108.correct : P15975463476327367108.Spec := by
  intro n
  simp only [A193867, Nat.add_sub_cancel]

end A193867

/-! ## A193867.P12213168771274361747

`A000124(A014601(n))`
-/

namespace A193867.P12213168771274361747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 (A014601 n).toNat

end

end A193867.P12213168771274361747

namespace A193867

/-- `A000124(A014601(n))` -/
def P12213168771274361747.Spec : Prop :=
  ∀ n, P12213168771274361747.a n = A193867 (n + 1)

end A193867

/-! ## A193867.P17062621818479039607

`C(∑[3^(n%2)], 2)+1`
-/

namespace A193867.P17062621818479039607
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ (n % 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 + 1

end

end A193867.P17062621818479039607

namespace A193867

/-- `C(∑[3^(n%2)], 2)+1` -/
def P17062621818479039607.Spec : Prop :=
  ∀ n, (P17062621818479039607.a n : ℤ) = A193867 (n + 1)

end A193867

/-! ## A193867.P18239655612795117370

`C(∑[3^and(1, n)], 2)+1`
-/

namespace A193867.P18239655612795117370
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ Nat.land 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 + 1

end

end A193867.P18239655612795117370

namespace A193867

/-- `C(∑[3^and(1, n)], 2)+1` -/
def P18239655612795117370.Spec : Prop :=
  ∀ n, (P18239655612795117370.a n : ℤ) = A193867 (n + 1)

end A193867

/-! ## A193867.P7052989563881206804

`record[or(1-and(2, n), C(n, 2))]`
-/

namespace A193867.P7052989563881206804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (1 - (Nat.land 2 n : ℤ)) (Nat.choose n 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A193867.P7052989563881206804

namespace A193867

/-- `record[or(1-and(2, n), C(n, 2))]` -/
def P7052989563881206804.Spec : Prop :=
  ∀ n, P7052989563881206804.a n = A193867 (n + 1)

end A193867

/-! ## A193867.P2168704685384563430

`record[xor(1-and(2, n), C(n, 2))]`
-/

namespace A193867.P2168704685384563430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (1 - (Nat.land 2 n : ℤ)) (Nat.choose n 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A193867.P2168704685384563430

namespace A193867

/-- `record[xor(1-and(2, n), C(n, 2))]` -/
def P2168704685384563430.Spec : Prop :=
  ∀ n, P2168704685384563430.a n = A193867 (n + 1)

end A193867

/-! ## A193867.P15028044925689892779

`Δ[n*gcd(2, n)]+∑[4*n]`
-/

namespace A193867.P15028044925689892779
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.gcd 2 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A193867.P15028044925689892779

namespace A193867

/-- `Δ[n*gcd(2, n)]+∑[4*n]` -/
def P15028044925689892779.Spec : Prop :=
  ∀ n, P15028044925689892779.a n = A193867 (n + 1)

end A193867

/-! ## A193867.P3883329051822789713

`C(∑[4-a(n-1)], 2)+1` with `a(0)=1`
-/

namespace A193867.P3883329051822789713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  4 - f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j).toNat 2 + 1

end

end A193867.P3883329051822789713

namespace A193867

/-- `C(∑[4-a(n-1)], 2)+1` -/
def P3883329051822789713.Spec : Prop :=
  ∀ n, (P3883329051822789713.a n : ℤ) = A193867 (n + 1)

end A193867

/-! ## A193867.P12676034079559058295

`or(1, C(∑[4-a(n-1)], 2))` with `a(0)=1`
-/

namespace A193867.P12676034079559058295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  4 - f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j).toNat 2)

end

end A193867.P12676034079559058295

namespace A193867

/-- `or(1, C(∑[4-a(n-1)], 2))` -/
def P12676034079559058295.Spec : Prop :=
  ∀ n, (P12676034079559058295.a n : ℤ) = A193867 (n + 1)

end A193867

/-! ## A193867.P2581254393740382968

`2*∑[2*lcm(2, n)-n]+1`
-/

namespace A193867.P2581254393740382968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * Nat.lcm 2 n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A193867.P2581254393740382968

namespace A193867

/-- `2*∑[2*lcm(2, n)-n]+1` -/
def P2581254393740382968.Spec : Prop :=
  ∀ n, P2581254393740382968.a n = A193867 (n + 1)

end A193867

/-! ## A193867.P1808571775827633842

`(2*n+1)*fp[or(1, n)]+1`
-/

namespace A193867.P1808571775827633842
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * SequenceMachineLib.nth (fun j => n < f1 j) 0 + 1

end

end A193867.P1808571775827633842

namespace A193867

/-- `(2*n+1)*fp[or(1, n)]+1` -/
def P1808571775827633842.Spec : Prop :=
  ∀ n, (P1808571775827633842.a n : ℤ) = A193867 (n + 1)

end A193867

/-! ## A193867.P9082434350491563263

`(2*n+1)*fp[xor(1, n)]+1`
-/

namespace A193867.P9082434350491563263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * SequenceMachineLib.nth (fun j => n < f1 j) 0 + 1

end

end A193867.P9082434350491563263

namespace A193867

/-- `(2*n+1)*fp[xor(1, n)]+1` -/
def P9082434350491563263.Spec : Prop :=
  ∀ n, (P9082434350491563263.a n : ℤ) = A193867 (n + 1)

end A193867

/-! ## A193867.P2186098063700673481

`C(and(1, n)+2*n+1, 2)+1`
-/

namespace A193867.P2186098063700673481
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.land 1 n + (2 * n + 1)) 2 + 1

end

end A193867.P2186098063700673481

namespace A193867

/-- `C(and(1, n)+2*n+1, 2)+1` -/
def P2186098063700673481.Spec : Prop :=
  ∀ n, (P2186098063700673481.a n : ℤ) = A193867 (n + 1)

end A193867

/-! ## A193867.P4337718276452148677

`(and(1, n)+n)*(2*n+1)+1`
-/

namespace A193867.P4337718276452148677
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.land 1 n + n) * (2 * n + 1) + 1

end

end A193867.P4337718276452148677

namespace A193867

/-- `(and(1, n)+n)*(2*n+1)+1` -/
def P4337718276452148677.Spec : Prop :=
  ∀ n, (P4337718276452148677.a n : ℤ) = A193867 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4337718276452148677.correct : P4337718276452148677.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193867] [A193867.P4337718276452148677.a, A193867.P15975463476327367108.a] [A014494, A014494.P4970245120649333827.a]

end A193867

/-! ## A193867.P8801540103771326425

`(2*n+1)*or(1, n+1)-2*n`
-/

namespace A193867.P8801540103771326425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1) * Nat.lor 1 (n + 1) : ℤ) - (2 * n : ℤ)

end

end A193867.P8801540103771326425

namespace A193867

/-- `(2*n+1)*or(1, n+1)-2*n` -/
def P8801540103771326425.Spec : Prop :=
  ∀ n, P8801540103771326425.a n = A193867 (n + 1)

/-- Found by the tactic `bitwise_constants_references`. -/
theorem P8801540103771326425.correct : P8801540103771326425.Spec := by
  sequence_tactic Tactics.bitwise_constants_references [A193867] [A193867.P8801540103771326425.a, A193867.P15975463476327367108.a] [A014494, A014494.P4970245120649333827.a]

end A193867

/-! ## A193867.P5376778287347299078

`Δ[gcd(2*n, n²)]+(n+1)*2*n`
-/

namespace A193867.P5376778287347299078
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (2 * n) (n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + ((n + 1) * (2 * n) : ℤ)

end

end A193867.P5376778287347299078

namespace A193867

/-- `Δ[gcd(2*n, n²)]+(n+1)*2*n` -/
def P5376778287347299078.Spec : Prop :=
  ∀ n, P5376778287347299078.a n = A193867 (n + 1)

end A193867

/-! ## A193867.P9453966725167843353

`(2*n+1)*∑[2-a(n-1)]+1` with `a(0)=0`
-/

namespace A193867.P9453966725167843353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  2 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A193867.P9453966725167843353

namespace A193867

/-- `(2*n+1)*∑[2-a(n-1)]+1` -/
def P9453966725167843353.Spec : Prop :=
  ∀ n, P9453966725167843353.a n = A193867 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9453966725167843353.correct : P9453966725167843353.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193867] [A193867.P9453966725167843353.f1, A193867.P9453966725167843353.a, A193867.P15975463476327367108.a] [A014494, A014494.P4970245120649333827.a]

end A193867

/-! ## A193867.P6573398246268429186

`A081348(n)+n²`
-/

namespace A193867.P6573398246268429186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081348 n + (n ^ 2 : ℤ)

end

end A193867.P6573398246268429186

namespace A193867

/-- `A081348(n)+n²` -/
def P6573398246268429186.Spec : Prop :=
  ∀ n, P6573398246268429186.a n = A193867 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6573398246268429186.correct : P6573398246268429186.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193867] [A193867.P6573398246268429186.a, A193867.P15975463476327367108.a] [A014494, A014494.P4970245120649333827.a, A081348, A081348.P4259213140050672444.a]

end A193867

/-!
# A193868: Even central polygonal numbers.

The programs for A193868, the canonical program `A193868.P8369499930880152726` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193868 has offset 1).

The definition of A193868 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A193868.P8369499930880152726

`ogf((2+2x+8x^2+2x^3+2x^4)/(1-x-2x^2+2x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A193868

/-- `ogf((2+2x+8x^2+2x^3+2x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P8369499930880152726.Spec : Prop :=
  ∀ n, P8369499930880152726.a n = A193868 (n + 1)

theorem P8369499930880152726.correct : P8369499930880152726.Spec := by
  intro n
  simp only [A193868, Nat.add_sub_cancel]

end A193868

/-! ## A193868.P4032451798448036527

`1+(2*(n+1)-1)*(2*(n+1)-1-(-1)^(n+1))/2`
-/

namespace A193868.P4032451798448036527
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 + (((2 * (n + 1) : ℤ) - 1) * ((2 * (n + 1) : ℤ) - 1 - (-1) ^ (n + 1)) : ℚ) / 2

end

end A193868.P4032451798448036527

namespace A193868

/-- `1+(2*(n+1)-1)*(2*(n+1)-1-(-1)^(n+1))/2` -/
def P4032451798448036527.Spec : Prop :=
  ∀ n, P4032451798448036527.a n = (A193868 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4032451798448036527.correct : P4032451798448036527.Spec := by
  sequence_tactic Tactics.generating_function [A193868] [A193868.P4032451798448036527.a, A193868.P8369499930880152726.a] [] {numerator := [2, 2, 8, 2, 2], denominator := [1, -1, -2, 2, 1, -1], expansion := "canonical", features := []}

end A193868

/-! ## A193868.P2287184282879359945

`2*A174114(n+1)`
-/

namespace A193868.P2287184282879359945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A174114 (n + 1)

end

end A193868.P2287184282879359945

namespace A193868

/-- `2*A174114(n+1)` -/
def P2287184282879359945.Spec : Prop :=
  ∀ n, P2287184282879359945.a n = A193868 (n + 1)

end A193868

/-! ## A193868.P17278003597318164682

`record[C(or(2, n), 2)+1]`
-/

namespace A193868.P17278003597318164682
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.lor 2 n) 2 + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A193868.P17278003597318164682

namespace A193868

/-- `record[C(or(2, n), 2)+1]` -/
def P17278003597318164682.Spec : Prop :=
  ∀ n, (P17278003597318164682.a n : ℤ) = A193868 (n + 1)

end A193868

/-! ## A193868.P12445231780436259423

`1+C(record[xor(2, n)], 2)`
-/

namespace A193868.P12445231780436259423
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + Nat.choose (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) 2

end

end A193868.P12445231780436259423

namespace A193868

/-- `1+C(record[xor(2, n)], 2)` -/
def P12445231780436259423.Spec : Prop :=
  ∀ n, (P12445231780436259423.a n : ℤ) = A193868 (n + 1)

end A193868

/-! ## A193868.P1232772838596378664

`(2*n+1)*or(1, n)+1`
-/

namespace A193868.P1232772838596378664
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * Nat.lor 1 n + 1

end

end A193868.P1232772838596378664

namespace A193868

/-- `(2*n+1)*or(1, n)+1` -/
def P1232772838596378664.Spec : Prop :=
  ∀ n, (P1232772838596378664.a n : ℤ) = A193868 (n + 1)

end A193868

/-! ## A193868.P11174087872788135665

`C(gcd(2, n)+2*n, 2)+1`
-/

namespace A193868.P11174087872788135665
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.gcd 2 n + 2 * n) 2 + 1

end

end A193868.P11174087872788135665

namespace A193868

/-- `C(gcd(2, n)+2*n, 2)+1` -/
def P11174087872788135665.Spec : Prop :=
  ∀ n, (P11174087872788135665.a n : ℤ) = A193868 (n + 1)

end A193868

/-! ## A193868.P15545328084745948369

`2*record[(or(2, n)²-n)/4]`
-/

namespace A193868.P15545328084745948369
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.lor 2 n ^ 2 : ℤ) - (n : ℤ) : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A193868.P15545328084745948369

namespace A193868

/-- `2*record[(or(2, n)²-n)/4]` -/
def P15545328084745948369.Spec : Prop :=
  ∀ n, P15545328084745948369.a n = (A193868 (n + 1) : ℚ)

end A193868

/-! ## A193868.P4373089440591649842

`Δ[lcm(2, n)]+2*∑[2*n]`
-/

namespace A193868.P4373089440591649842
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + ((2 * (∑ j ∈ Finset.range (n + 1), f2 j) : ℕ) : ℤ)

end

end A193868.P4373089440591649842

namespace A193868

/-- `Δ[lcm(2, n)]+2*∑[2*n]` -/
def P4373089440591649842.Spec : Prop :=
  ∀ n, P4373089440591649842.a n = A193868 (n + 1)

end A193868

/-! ## A193868.P3157060692971205098

`2*(∑[n*gcd(3, n%2)]+1)`
-/

namespace A193868.P3157060692971205098
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.gcd 3 (n % 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A193868.P3157060692971205098

namespace A193868

/-- `2*(∑[n*gcd(3, n%2)]+1)` -/
def P3157060692971205098.Spec : Prop :=
  ∀ n, (P3157060692971205098.a n : ℤ) = A193868 (n + 1)

end A193868

/-! ## A193868.P9011594610631506100

`C(and(1, n+1)+2*n+1, 2)+1`
-/

namespace A193868.P9011594610631506100
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.land 1 (n + 1) + (2 * n + 1)) 2 + 1

end

end A193868.P9011594610631506100

namespace A193868

/-- `C(and(1, n+1)+2*n+1, 2)+1` -/
def P9011594610631506100.Spec : Prop :=
  ∀ n, (P9011594610631506100.a n : ℤ) = A193868 (n + 1)

end A193868

/-! ## A193868.P1792866561587169762

`(2*n+1)*(and(1, n+1)+n)+1`
-/

namespace A193868.P1792866561587169762
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * (Nat.land 1 (n + 1) + n) + 1

end

end A193868.P1792866561587169762

namespace A193868

/-- `(2*n+1)*(and(1, n+1)+n)+1` -/
def P1792866561587169762.Spec : Prop :=
  ∀ n, (P1792866561587169762.a n : ℤ) = A193868 (n + 1)

end A193868

/-! ## A193868.P16637554620432382474

`Δ[gcd(2*n, ∑[2*n])]+(n+1)*2*n`
-/

namespace A193868.P16637554620432382474
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (2 * n) (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + ((n + 1) * (2 * n) : ℤ)

end

end A193868.P16637554620432382474

namespace A193868

/-- `Δ[gcd(2*n, ∑[2*n])]+(n+1)*2*n` -/
def P16637554620432382474.Spec : Prop :=
  ∀ n, P16637554620432382474.a n = A193868 (n + 1)

end A193868

/-! ## A193868.P7865192248907964989

`(2*n+1)*∑[2-a(n-1)]-2*n` with `a(0)=2`
-/

namespace A193868.P7865192248907964989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  2 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j) - (2 * n : ℤ)

end

end A193868.P7865192248907964989

namespace A193868

/-- `(2*n+1)*∑[2-a(n-1)]-2*n` -/
def P7865192248907964989.Spec : Prop :=
  ∀ n, P7865192248907964989.a n = A193868 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7865192248907964989.correct : P7865192248907964989.Spec := by
  sequence_tactic Tactics.keepers_merged [A193868] [A193868.P7865192248907964989.f1, A193868.P7865192248907964989.a, A193868.P8369499930880152726.a] []

end A193868

/-! ## A193868.P3176675508841929337

`(2*n+1)*(n+2-gcd(n+1, n-1))+1`
-/

namespace A193868.P3176675508841929337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * ((n + 2 : ℤ) - (Int.gcd (n + 1 : ℤ) ((n : ℤ) - 1) : ℤ)) + 1

end

end A193868.P3176675508841929337

namespace A193868

/-- `(2*n+1)*(n+2-gcd(n+1, n-1))+1` -/
def P3176675508841929337.Spec : Prop :=
  ∀ n, P3176675508841929337.a n = A193868 (n + 1)

end A193868

/-! ## A193868.P3994958371703062412

`2*(A074377(n)+1)`
-/

namespace A193868.P3994958371703062412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A074377 n + 1)

end

end A193868.P3994958371703062412

namespace A193868

/-- `2*(A074377(n)+1)` -/
def P3994958371703062412.Spec : Prop :=
  ∀ n, P3994958371703062412.a n = A193868 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P3994958371703062412.correct : P3994958371703062412.Spec := by
  sequence_tactic Tactics.common_recurrence [A193868] [A193868.P3994958371703062412.a, A193868.P8369499930880152726.a] [A074377, A074377.P7456188805974773570.a] {expansion := "canonical", numerator := [2, 2, 8, 2, 2], denominator := [1, -1, -2, 2, 1, -1], common := [1, -1, -2, 2, 1, -1], part := [1, -1, -2, 2, 1, -1], cofactor := [1], base := 5, partial_sum := 0, terms := [[[0, 1, 6, 1], [1, -1, -2, 2, 1, -1], [1], 0, 0, []]]}

end A193868

/-! ## A193868.P5181279523893062518

`2*(A245524(n+1)-n)`
-/

namespace A193868.P5181279523893062518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A245524 (n + 1) - (n : ℤ))

end

end A193868.P5181279523893062518

namespace A193868

/-- `2*(A245524(n+1)-n)` -/
def P5181279523893062518.Spec : Prop :=
  ∀ n, P5181279523893062518.a n = A193868 (n + 1)

end A193868

/-! ## A193868.P8466847795151461198

`filter[∑[n], #%2]+1`
-/

namespace A193868.P8466847795151461198
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => f1 j % 2 = 1) n) + 1

end

end A193868.P8466847795151461198

namespace A193868

/-- `filter[∑[n], #%2]+1` -/
def P8466847795151461198.Spec : Prop :=
  ∀ n, (P8466847795151461198.a n : ℤ) = A193868 (n + 1)

end A193868

/-! ## A193868.P2379162003622235727

`filter[∑[n], gcd(2, #)]+1`
-/

namespace A193868.P2379162003622235727
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Nat.gcd 2 (f1 j) = 1) n) + 1

end

end A193868.P2379162003622235727

namespace A193868

/-- `filter[∑[n], gcd(2, #)]+1` -/
def P2379162003622235727.Spec : Prop :=
  ∀ n, (P2379162003622235727.a n : ℤ) = A193868 (n + 1)

end A193868

/-! ## A193868.P15969816101364409185

`A000124(A042963(n+1))`
-/

namespace A193868.P15969816101364409185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 (A042963 (n + 1)).toNat

end

end A193868.P15969816101364409185

namespace A193868

/-- `A000124(A042963(n+1))` -/
def P15969816101364409185.Spec : Prop :=
  ∀ n, P15969816101364409185.a n = A193868 (n + 1)

end A193868

/-!
# A193870: Triangle of regions and partitions of integers (see Comments lines for definition).

The programs for A193870, there is no canonical definition to state claims against.
-/

/-! ## A193870.P6672437804281105526

`A186114(∑[char[∑[n]]]²-n)`
-/

namespace A193870.P6672437804281105526
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186114 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A193870.P6672437804281105526

/-!
# A193871: Square array T(n,k) = k^n - k + 1 read by antidiagonals.

The programs for A193871, the canonical program `A193871.P13795649644718951155` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193871 has offset 1).

The definition of A193871 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A193871.anchor (n : ℕ) : (A193871 (n + 1) : ℚ) = (SequenceMachineLib.triCol n + 1 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1 : ℤ) - (SequenceMachineLib.triCol n : ℚ)` in `Proof.A193.A193871`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A193871.P13795649644718951155

`(col(n)+1)^(row(n)-col(n)+1)-col(n)`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A193871

/-- `(col(n)+1)^(row(n)-col(n)+1)-col(n)` -/
def P13795649644718951155.Spec : Prop :=
  ∀ n, P13795649644718951155.a n = (A193871 (n + 1) : ℚ)

end A193871

/-! ## A193871.P14695192489884433869

`(col(n)+1)^(row(n)-col(n)+1)-(col(n)+1)+1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A193871.P14695192489884433869
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n + 1 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1 : ℤ) - (SequenceMachineLib.triCol n + 1 : ℚ) + 1

end

end A193871.P14695192489884433869

namespace A193871

/-- `(col(n)+1)^(row(n)-col(n)+1)-(col(n)+1)+1` -/
def P14695192489884433869.Spec : Prop :=
  ∀ n, P14695192489884433869.a n = (A193871 (n + 1) : ℚ)

end A193871

/-! ## A193871.P10953945250513661870

`A051129(1+n)-col(n)`
-/

namespace A193871.P10953945250513661870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051129 (1 + n) - (SequenceMachineLib.triCol n : ℤ)

end

end A193871.P10953945250513661870

namespace A193871

/-- `A051129(1+n)-col(n)` -/
def P10953945250513661870.Spec : Prop :=
  ∀ n, P10953945250513661870.a n = A193871 (n + 1)

end A193871

/-! ## A193871.P10754573641315922559

`A051128(∑[char[∑[n]]]²-n)-(n-C(∑[char[∑[n]]], 2))`
-/

namespace A193871.P10754573641315922559
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f6 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f6 j

open Classical in
def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f5 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051128 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n) - ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f4 j) 2 : ℤ))

end

end A193871.P10754573641315922559

namespace A193871

/-- `A051128(∑[char[∑[n]]]²-n)-(n-C(∑[char[∑[n]]], 2))` -/
def P10754573641315922559.Spec : Prop :=
  ∀ n, P10754573641315922559.a n = A193871 (n + 1)

end A193871

/-! ## A193871.P16201796392687398022

`A051129(n+1)-A002262(n)`
-/

namespace A193871.P16201796392687398022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051129 (n + 1) - A002262 n

end

end A193871.P16201796392687398022

namespace A193871

/-- `A051129(n+1)-A002262(n)` -/
def P16201796392687398022.Spec : Prop :=
  ∀ n, P16201796392687398022.a n = A193871 (n + 1)

end A193871

/-! ## A193871.P7872437248515996085

`A051129(n+1)-sqrt(A143844(n))`
-/

namespace A193871.P7872437248515996085
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A051129 (n + 1) : ℝ) - Real.sqrt (A143844 n : ℝ)

end

end A193871.P7872437248515996085

namespace A193871

/-- `A051129(n+1)-sqrt(A143844(n))` -/
def P7872437248515996085.Spec : Prop :=
  ∀ n, P7872437248515996085.a n = (A193871 (n + 1) : ℝ)

end A193871

/-! ## A193871.P6223022020435174860

`A051129(n+1)-log2(A059268(n))`
-/

namespace A193871.P6223022020435174860
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A051129 (n + 1) : ℝ) - Real.logb 2 (A059268 n : ℝ)

end

end A193871.P6223022020435174860

namespace A193871

/-- `A051129(n+1)-log2(A059268(n))` -/
def P6223022020435174860.Spec : Prop :=
  ∀ n, P6223022020435174860.a n = (A193871 (n + 1) : ℝ)

end A193871

/-! ## A193871.P1530770790241283905

`A051129(n+1)-A025668(n+1)`
-/

namespace A193871.P1530770790241283905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051129 (n + 1) - A025668 (n + 1)

end

end A193871.P1530770790241283905

namespace A193871

/-- `A051129(n+1)-A025668(n+1)` -/
def P1530770790241283905.Spec : Prop :=
  ∀ n, P1530770790241283905.a n = A193871 (n + 1)

end A193871

/-! ## A193871.P12727199308448897978

`A051129(n+1)-A025675(n+1)`
-/

namespace A193871.P12727199308448897978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051129 (n + 1) - A025675 (n + 1)

end

end A193871.P12727199308448897978

namespace A193871

/-- `A051129(n+1)-A025675(n+1)` -/
def P12727199308448897978.Spec : Prop :=
  ∀ n, P12727199308448897978.a n = A193871 (n + 1)

end A193871

/-! ## A193871.P5660584929081723445

`A051129(n+1)-A025682(n+1)`
-/

namespace A193871.P5660584929081723445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051129 (n + 1) - A025682 (n + 1)

end

end A193871.P5660584929081723445

namespace A193871

/-- `A051129(n+1)-A025682(n+1)` -/
def P5660584929081723445.Spec : Prop :=
  ∀ n, P5660584929081723445.a n = A193871 (n + 1)

end A193871

/-!
# A193872: Even dodecagonal numbers: a(n) = 4*n*(5*n - 2).

The programs for A193872, the canonical program `A193872.P12395081508790096406` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193872 has offset 0).

The definition of A193872 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*n*(5*n-2)` (program `A193872.P12395081508790096406`, by `A193872.P12395081508790096406.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A193872.P12395081508790096406

`4*n*(5*n-2)`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A193872

/-- `4*n*(5*n-2)` -/
def P12395081508790096406.Spec : Prop :=
  ∀ n, P12395081508790096406.a n = A193872 n

theorem P12395081508790096406.correct : P12395081508790096406.Spec := by
  intro n
  simp only [A193872]

end A193872

/-! ## A193872.P6100951605639195233

`ogf((12x+28x^2)/(1-3x+3x^2-x^3))`
-/

namespace A193872.P6100951605639195233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 12, 28] [1, -3, 3, -1] n

end

end A193872.P6100951605639195233

namespace A193872

/-- `ogf((12x+28x^2)/(1-3x+3x^2-x^3))` -/
def P6100951605639195233.Spec : Prop :=
  ∀ n, P6100951605639195233.a n = A193872 n

/-- Found by the tactic `generating_function`. -/
theorem P6100951605639195233.correct : P6100951605639195233.Spec := by
  sequence_tactic Tactics.generating_function [A193872] [A193872.P6100951605639195233.a, A193872.P12395081508790096406.a] [] {numerator := [0, 12, 28], denominator := [1, -3, 3, -1], expansion := "program", features := []}

end A193872

/-! ## A193872.P3698224611537958591

`∑[40+a(n-1)]` with `a(0)=0, a(1)=12`
-/

namespace A193872.P3698224611537958591
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 12] fun n f1 =>
  40 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A193872.P3698224611537958591

namespace A193872

/-- `∑[40+a(n-1)]` -/
def P3698224611537958591.Spec : Prop :=
  ∀ n, (P3698224611537958591.a n : ℤ) = A193872 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3698224611537958591.correct : P3698224611537958591.Spec := by
  sequence_tactic Tactics.keepers_merged [A193872] [A193872.P3698224611537958591.f1, A193872.P3698224611537958591.a, A193872.P12395081508790096406.a] []

end A193872

/-! ## A193872.P9214042284325996952

`2*n+10*C(2*n, 2)`
-/

namespace A193872.P9214042284325996952
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 10 * Nat.choose (2 * n) 2

end

end A193872.P9214042284325996952

namespace A193872

/-- `2*n+10*C(2*n, 2)` -/
def P9214042284325996952.Spec : Prop :=
  ∀ n, (P9214042284325996952.a n : ℤ) = A193872 n

/-- Found by the tactic `unfold_references`. -/
theorem P9214042284325996952.correct : P9214042284325996952.Spec := by
  sequence_tactic Tactics.unfold_references [A193872] [A193872.P9214042284325996952.a, A193872.P12395081508790096406.a] [] {features := ["choose"]}

end A193872

/-! ## A193872.P1544916071638359574

`A144560(n)+2*n`
-/

namespace A193872.P1544916071638359574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144560 n + (2 * n : ℤ)

end

end A193872.P1544916071638359574

namespace A193872

/-- `A144560(n)+2*n` -/
def P1544916071638359574.Spec : Prop :=
  ∀ n, P1544916071638359574.a n = A193872 n

/-- Found by the tactic `unfold_references`. -/
theorem P1544916071638359574.correct : P1544916071638359574.Spec := by
  sequence_tactic Tactics.unfold_references [A193872] [A193872.P1544916071638359574.a, A193872.P12395081508790096406.a] [A144560, A144560.P17731211630582671558.a] {features := []}

end A193872

/-! ## A193872.P8426587150393909585

`A152750(n)+(2*n)²`
-/

namespace A193872.P8426587150393909585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152750 n + ((2 * n) ^ 2 : ℤ)

end

end A193872.P8426587150393909585

namespace A193872

/-- `A152750(n)+(2*n)²` -/
def P8426587150393909585.Spec : Prop :=
  ∀ n, P8426587150393909585.a n = A193872 n

/-- Found by the tactic `unfold_references`. -/
theorem P8426587150393909585.correct : P8426587150393909585.Spec := by
  sequence_tactic Tactics.unfold_references [A193872] [A193872.P8426587150393909585.a, A193872.P12395081508790096406.a] [A152750, A152750.P9324821272604293728.a] {features := []}

end A193872

/-! ## A193872.P10839809786544278035

`4*A000567(n)+8*n²`
-/

namespace A193872.P10839809786544278035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A000567 n + (8 * n ^ 2 : ℤ)

end

end A193872.P10839809786544278035

namespace A193872

/-- `4*A000567(n)+8*n²` -/
def P10839809786544278035.Spec : Prop :=
  ∀ n, P10839809786544278035.a n = A193872 n

/-- Found by the tactic `unfold_references`. -/
theorem P10839809786544278035.correct : P10839809786544278035.Spec := by
  sequence_tactic Tactics.unfold_references [A193872] [A193872.P10839809786544278035.a, A193872.P12395081508790096406.a] [A000567, A000567.P17850767079432249295.a] {features := []}

end A193872

/-! ## A193872.P9857346600083707245

`A255185(n)+n*(8*n+3)`
-/

namespace A193872.P9857346600083707245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255185 n + (n * (8 * n + 3) : ℤ)

end

end A193872.P9857346600083707245

namespace A193872

/-- `A255185(n)+n*(8*n+3)` -/
def P9857346600083707245.Spec : Prop :=
  ∀ n, P9857346600083707245.a n = A193872 n

/-- Found by the tactic `unfold_references`. -/
theorem P9857346600083707245.correct : P9857346600083707245.Spec := by
  sequence_tactic Tactics.unfold_references [A193872] [A193872.P9857346600083707245.a, A193872.P12395081508790096406.a] [A255185, A255185.P14062524724034212959.a] {features := []}

end A193872

/-! ## A193872.P8528708622727268013

`A028994(n)+A002939(n)`
-/

namespace A193872.P8528708622727268013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028994 n + A002939 n

end

end A193872.P8528708622727268013

namespace A193872

/-- `A028994(n)+A002939(n)` -/
def P8528708622727268013.Spec : Prop :=
  ∀ n, P8528708622727268013.a n = A193872 n

/-- Found by the tactic `unfold_references`. -/
theorem P8528708622727268013.correct : P8528708622727268013.Spec := by
  sequence_tactic Tactics.unfold_references [A193872] [A193872.P8528708622727268013.a, A193872.P12395081508790096406.a] [A002939, A002939.P11095602872349887610.a, A028994, A028994.P2614720213617424781.a] {features := []}

end A193872

/-! ## A193872.P13885087003196235381

`A051871(n)+A022280(n)`
-/

namespace A193872.P13885087003196235381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051871 n + A022280 n

end

end A193872.P13885087003196235381

namespace A193872

/-- `A051871(n)+A022280(n)` -/
def P13885087003196235381.Spec : Prop :=
  ∀ n, P13885087003196235381.a n = A193872 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13885087003196235381.correct : P13885087003196235381.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193872] [A193872.P13885087003196235381.a, A193872.P12395081508790096406.a] [A022280, A022280.P3236419375464080213.a, A051871, A051871.P17734771156437103142.a]

end A193872

/-! ## A193872.P10318707427868594527

`A051873(n)+A022279(n)`
-/

namespace A193872.P10318707427868594527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051873 n + A022279 n

end

end A193872.P10318707427868594527

namespace A193872

/-- `A051873(n)+A022279(n)` -/
def P10318707427868594527.Spec : Prop :=
  ∀ n, P10318707427868594527.a n = A193872 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10318707427868594527.correct : P10318707427868594527.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193872] [A193872.P10318707427868594527.a, A193872.P12395081508790096406.a] [A022279, A022279.P6909010909644651453.a, A051873, A051873.P12199030438265474004.a]

end A193872

/-! ## A193872.P4645800655370358082

`A051872(n)+A033584(n)`
-/

namespace A193872.P4645800655370358082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051872 n + A033584 n

end

end A193872.P4645800655370358082

namespace A193872

/-- `A051872(n)+A033584(n)` -/
def P4645800655370358082.Spec : Prop :=
  ∀ n, P4645800655370358082.a n = A193872 n

/-- Found by the tactic `unfold_references`. -/
theorem P4645800655370358082.correct : P4645800655370358082.Spec := by
  sequence_tactic Tactics.unfold_references [A193872] [A193872.P4645800655370358082.a, A193872.P12395081508790096406.a] [A033584, A033584.P5749212620470657919.a, A051872, A051872.P14981514250328426150.a] {features := []}

end A193872

/-! ## A193872.P17446895537480645833

`A064200(n)+A033586(n)`
-/

namespace A193872.P17446895537480645833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064200 n + A033586 n

end

end A193872.P17446895537480645833

namespace A193872

/-- `A064200(n)+A033586(n)` -/
def P17446895537480645833.Spec : Prop :=
  ∀ n, P17446895537480645833.a n = A193872 n

/-- Found by the tactic `unfold_references`. -/
theorem P17446895537480645833.correct : P17446895537480645833.Spec := by
  sequence_tactic Tactics.unfold_references [A193872] [A193872.P17446895537480645833.a, A193872.P12395081508790096406.a] [A033586, A033586.P18185911393067431697.a, A064200, A064200.P18272209519029569283.a] {features := []}

end A193872

/-! ## A193872.P1722326859932863536

`A085250(n)+A014642(n)`
-/

namespace A193872.P1722326859932863536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085250 n + A014642 n

end

end A193872.P1722326859932863536

namespace A193872

/-- `A085250(n)+A014642(n)` -/
def P1722326859932863536.Spec : Prop :=
  ∀ n, P1722326859932863536.a n = A193872 n

/-- Found by the tactic `unfold_references`. -/
theorem P1722326859932863536.correct : P1722326859932863536.Spec := by
  sequence_tactic Tactics.unfold_references [A193872] [A193872.P1722326859932863536.a, A193872.P12395081508790096406.a] [A014642, A014642.P1230047363248524840.a, A085250, A085250.P6274301986790995116.a] {features := []}

end A193872

/-! ## A193872.P11857149993145189091

`A153449(n)+A001106(n)`
-/

namespace A193872.P11857149993145189091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153449 n + A001106 n

end

end A193872.P11857149993145189091

namespace A193872

/-- `A153449(n)+A001106(n)` -/
def P11857149993145189091.Spec : Prop :=
  ∀ n, P11857149993145189091.a n = A193872 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11857149993145189091.correct : P11857149993145189091.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193872] [A193872.P11857149993145189091.a, A193872.P12395081508790096406.a] [A001106, A001106.P14394773760670510598.a, A153449, A153449.P17548089329346926644.a]

end A193872

/-! ## A193872.P6057402975908583967

`A152994(n)+A014105(n)`
-/

namespace A193872.P6057402975908583967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152994 n + A014105 n

end

end A193872.P6057402975908583967

namespace A193872

/-- `A152994(n)+A014105(n)` -/
def P6057402975908583967.Spec : Prop :=
  ∀ n, P6057402975908583967.a n = A193872 n

/-- Found by the tactic `unfold_references`. -/
theorem P6057402975908583967.correct : P6057402975908583967.Spec := by
  sequence_tactic Tactics.unfold_references [A193872] [A193872.P6057402975908583967.a, A193872.P12395081508790096406.a] [A014105, A014105.P182524374866796289.a, A152994, A152994.P7052798607735396897.a] {features := []}

end A193872

/-! ## A193872.P11505632355873120806

`A152746(n)+A014635(n)`
-/

namespace A193872.P11505632355873120806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152746 n + A014635 n

end

end A193872.P11505632355873120806

namespace A193872

/-- `A152746(n)+A014635(n)` -/
def P11505632355873120806.Spec : Prop :=
  ∀ n, P11505632355873120806.a n = A193872 n

/-- Found by the tactic `unfold_references`. -/
theorem P11505632355873120806.correct : P11505632355873120806.Spec := by
  sequence_tactic Tactics.unfold_references [A193872] [A193872.P11505632355873120806.a, A193872.P12395081508790096406.a] [A014635, A014635.P12617269699985302371.a, A152746, A152746.P17154373183025308854.a] {features := []}

end A193872

/-! ## A193872.P16269306021216830213

`A152759(n)+A022276(n)`
-/

namespace A193872.P16269306021216830213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152759 n + A022276 n

end

end A193872.P16269306021216830213

namespace A193872

/-- `A152759(n)+A022276(n)` -/
def P16269306021216830213.Spec : Prop :=
  ∀ n, P16269306021216830213.a n = A193872 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16269306021216830213.correct : P16269306021216830213.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193872] [A193872.P16269306021216830213.a, A193872.P12395081508790096406.a] [A022276, A022276.P2397352583262610903.a, A152759, A152759.P155447730508891097.a]

end A193872

/-! ## A193872.P6632539748667051846

`A153785(n)+A022272(n)`
-/

namespace A193872.P6632539748667051846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153785 n + A022272 n

end

end A193872.P6632539748667051846

namespace A193872

/-- `A153785(n)+A022272(n)` -/
def P6632539748667051846.Spec : Prop :=
  ∀ n, P6632539748667051846.a n = A193872 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6632539748667051846.correct : P6632539748667051846.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193872] [A193872.P6632539748667051846.a, A193872.P12395081508790096406.a] [A022272, A022272.P12488576985694989628.a, A153785, A153785.P13366704032253032705.a]

end A193872

/-! ## A193872.P3125680778249057421

`A152777(n)+A028895(n)`
-/

namespace A193872.P3125680778249057421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152777 n + A028895 n

end

end A193872.P3125680778249057421

namespace A193872

/-- `A152777(n)+A028895(n)` -/
def P3125680778249057421.Spec : Prop :=
  ∀ n, P3125680778249057421.a n = A193872 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3125680778249057421.correct : P3125680778249057421.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193872] [A193872.P3125680778249057421.a, A193872.P12395081508790096406.a] [A028895, A028895.P13551597639118349483.a, A152777, A152777.P17984612969344526260.a]

end A193872

/-!
# A193873: Smallest product of three distinct primes of the form n*k+1.

The programs for A193873, there is no canonical definition to state claims against.
-/

/-! ## A193873.P17033782535935145043

`(A194267(n+1)-A194266(n+1))*A194265(n+1)`
-/

namespace A193873.P17033782535935145043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A194267 (n + 1) - A194266 (n + 1)) * A194265 (n + 1)

end

end A193873.P17033782535935145043

/-!
# A193879: Different leap years in the Gregorian and the revised Julian calendars.

The programs for A193879, there is no canonical definition to state claims against.
-/

/-! ## A193879.P8812173362609449551

`eq[3, Δ[A052404(A052419(2*n+3))]]`
-/

namespace A193879.P8812173362609449551
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052404 (A052419 (2 * n + 3)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A193879.P8812173362609449551

/-! ## A193879.P15626888850027230162

`eq[A055642(n), A196563(A344748(n+1))]`
-/

namespace A193879.P15626888850027230162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196563 (A344748 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A193879.P15626888850027230162

/-!
# A193880: 0.75-Ramanujan primes R_{0.75,n}: a(n) is the smallest number such that for all x >= a(n), we have pi(x) - pi(0.75x) >= n, where pi(x) is the number of primes <= x.

The programs for A193880, there is no canonical definition to state claims against.
-/

/-! ## A193880.P14072243299400097825

`or(1, A111227(A090704(n+1)))`
-/

namespace A193880.P14072243299400097825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A111227 (A090704 (n + 1)).toNat)

end

end A193880.P14072243299400097825

/-! ## A193880.P10025500506272264283

`A247228(lt[A247253(2*n+3), A374059(n)])`
-/

namespace A193880.P10025500506272264283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247253 (2 * n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374059 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247228 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A193880.P10025500506272264283

/-!
# A193883: Expansion of x * phi(x) * psi(x^14) / (f(-x) * f(-x^7)) in powers of x where phi(), psi(), f() are Ramanujan theta functions.

The programs for A193883, there is no canonical definition to state claims against.
-/

/-! ## A193883.P4434400488693752173

`A102314(4*n+2)`
-/

namespace A193883.P4434400488693752173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102314 (4 * n + 2)

end

end A193883.P4434400488693752173

/-! ## A193883.P4716058742105816119

`record[A102314(or(2, n))]`
-/

namespace A193883.P4716058742105816119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102314 (Nat.lor 2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A193883.P4716058742105816119

/-! ## A193883.P5837961634942849507

`record[A102314(xor(2, n))]`
-/

namespace A193883.P5837961634942849507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102314 (Nat.xor 2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A193883.P5837961634942849507

/-! ## A193883.P11595257339555447264

`A112212(2+4*n)`
-/

namespace A193883.P11595257339555447264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112212 (2 + 4 * n)

end

end A193883.P11595257339555447264

/-! ## A193883.P10881582141360723242

`record[A102314(lcm(2, n+2))]`
-/

namespace A193883.P10881582141360723242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102314 (Nat.lcm 2 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A193883.P10881582141360723242

/-! ## A193883.P16590115428181547866

`record[A102314(A004443(n))]`
-/

namespace A193883.P16590115428181547866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102314 (A004443 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A193883.P16590115428181547866

/-! ## A193883.P11220253689062823396

`record[A112212(2*A029579(n))]`
-/

namespace A193883.P11220253689062823396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112212 (2 * A029579 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A193883.P11220253689062823396

/-!
# A193884: Expansion of o.g.f. (1-x^2)/(1-x+x^4).

The programs for A193884, the canonical program `A193884.P16726564138146900502` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193884 has offset 0).

The definition of A193884 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x^2)/(1-x+x^4))` (program `A193884.P16726564138146900502`, by `A193884.P16726564138146900502.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A193884.P16726564138146900502

`ogf((1-x^2)/(1-x+x^4))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A193884

/-- `ogf((1-x^2)/(1-x+x^4))` -/
def P16726564138146900502.Spec : Prop :=
  ∀ n, P16726564138146900502.a n = A193884 n

theorem P16726564138146900502.correct : P16726564138146900502.Spec := by
  intro n
  simp only [A193884]

end A193884

/-! ## A193884.P13506400940506141556

`a(n-1)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=0, a(3)=0`
-/

namespace A193884.P13506400940506141556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 0, 0] fun n a =>
  a (n - 1) - a (n - 4)

end

end A193884.P13506400940506141556

namespace A193884

/-- `a(n-1)-a(n-4)` -/
def P13506400940506141556.Spec : Prop :=
  ∀ n, P13506400940506141556.a n = A193884 n

/-- Found by the tactic `generating_function`. -/
theorem P13506400940506141556.correct : P13506400940506141556.Spec := by
  sequence_tactic Tactics.generating_function [A193884] [A193884.P13506400940506141556.a, A193884.P16726564138146900502.a] [] {numerator := [1, 0, -1], denominator := [1, -1, 0, 0, 1], expansion := "canonical", seeds := 4, shifts := [1, 4], features := []}

end A193884

/-! ## A193884.P15781257376887416413

`A099530(n)+Δ[A099530(n+1)]`
-/

namespace A193884.P15781257376887416413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099530 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099530 n + (f1 (n + 1) - f1 n)

end

end A193884.P15781257376887416413

namespace A193884

/-- `A099530(n)+Δ[A099530(n+1)]` -/
def P15781257376887416413.Spec : Prop :=
  ∀ n, P15781257376887416413.a n = A193884 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15781257376887416413.correct : P15781257376887416413.Spec := by
  sequence_tactic Tactics.common_recurrence [A193884] [A193884.P15781257376887416413.f1, A193884.P15781257376887416413.a, A193884.P16726564138146900502.a] [A099530, A099530.P535924749151845623.a] {expansion := "canonical", numerator := [1, 0, -1], denominator := [1, -1, 0, 0, 1], common := [1, -1, 0, 0, 1], part := [1, -1, 0, 0, 1], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, -1, 0, 0, 1], [1], 0, 0, []], [[1], [1, -1, 0, 0, 1], [1], 1, 0, []], [[1], [1, -1, 0, 0, 1], [1], 2, 0, []]]}

end A193884

/-!
# A193885: a(n) = 3*a(n-1) - 3*a(n-2) + a(n-3) - a(n-4), n>=4; a(0) = 1, a(1) = 1, a(2) = 2, a(3) = 3.

The programs for A193885, the canonical program `A193885.P822499396170291842` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193885 has offset 0).

The definition of A193885 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-1)-3*a(n-2)+a(n-3)-a(n-4)` (program `A193885.P822499396170291842`, by `A193885.P822499396170291842.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A193885.P6490924389003862088

`ogf((1-2x+2x^2-x^3)/(1-3x+3x^2-x^3+x^4))`
-/

namespace A193885.P6490924389003862088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 2, -1] [1, -3, 3, -1, 1] n

end

end A193885.P6490924389003862088

namespace A193885

/-- `ogf((1-2x+2x^2-x^3)/(1-3x+3x^2-x^3+x^4))` -/
def P6490924389003862088.Spec : Prop :=
  ∀ n, P6490924389003862088.a n = A193885 n

/-- Found by the tactic `generating_function`. -/
theorem P6490924389003862088.correct : P6490924389003862088.Spec := by
  sequence_tactic Tactics.generating_function [A193885] [A193885.P6490924389003862088.a, A193885.P822499396170291842.a] [] {numerator := [1, -2, 2, -1], denominator := [1, -3, 3, -1, 1], expansion := "program", seeds := 4, shifts := [1, 2, 3, 4], features := []}

end A193885

/-! ## A193885.P822499396170291842

`3*a(n-1)-3*a(n-2)+a(n-3)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A193885

/-- `3*a(n-1)-3*a(n-2)+a(n-3)-a(n-4)` -/
def P822499396170291842.Spec : Prop :=
  ∀ n, P822499396170291842.a n = A193885 n

theorem P822499396170291842.correct : P822499396170291842.Spec := by
  intro n
  simp only [A193885]

end A193885

/-! ## A193885.P16884513977516641272

`(-1)^(n+1)*(A099531(n+4)+2*A099531(n+3)+2*A099531(n+2)+A099531(n+1))`
-/

namespace A193885.P16884513977516641272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (n + 1) * (A099531 (n + 4) + 2 * A099531 (n + 3) + 2 * A099531 (n + 2) + A099531 (n + 1))

end

end A193885.P16884513977516641272

namespace A193885

/-- `(-1)^(n+1)*(A099531(n+4)+2*A099531(n+3)+2*A099531(n+2)+A099531(n+1))` -/
def P16884513977516641272.Spec : Prop :=
  ∀ n, P16884513977516641272.a n = A193885 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16884513977516641272.correct : P16884513977516641272.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193885] [A193885.P16884513977516641272.a, A193885.P822499396170291842.a] [A099531, A099531.P12325230513616724631.a]

end A193885

/-! ## A193885.P10656639805643704479

`A074279(A200753(n))-A000332(n)`
-/

namespace A193885.P10656639805643704479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074279 (A200753 n).toNat - A000332 n

end

end A193885.P10656639805643704479

namespace A193885

/-- `A074279(A200753(n))-A000332(n)` -/
def P10656639805643704479.Spec : Prop :=
  ∀ n, P10656639805643704479.a n = A193885 n

end A193885

/-! ## A193885.P16237770903059222714

`A045891(n)-A095941(A032555(n+1))`
-/

namespace A193885.P16237770903059222714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045891 n - A095941 (A032555 (n + 1)).toNat

end

end A193885.P16237770903059222714

namespace A193885

/-- `A045891(n)-A095941(A032555(n+1))` -/
def P16237770903059222714.Spec : Prop :=
  ∀ n, P16237770903059222714.a n = A193885 n

end A193885

/-!
# A193891: Triangular array: the self-fusion of (p(n,x)), where p(n,x)=x^n+2x^(n-1)+3x^(n-2)+...+nx+(n+1).

The programs for A193891, the canonical program `A193891.P10396807036045650662` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193891 has offset 0).

The definition of A193891 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193891.P10396807036045650662

`(col(n)+1)*row(n)+T(n-1,k-1)` with `a(0)=1, a(1)=1, a(2)=2`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A193891

/-- `(col(n)+1)*row(n)+T(n-1,k-1)` -/
def P10396807036045650662.Spec : Prop :=
  ∀ n, (P10396807036045650662.a n : ℤ) = A193891 n

theorem P10396807036045650662.correct : P10396807036045650662.Spec := by
  intro n
  simp only [A193891]

end A193891

/-! ## A193891.P5785657787393125242

`A193892(∑[2*n]%comp[∑[n]])`
-/

namespace A193891.P5785657787393125242
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193892 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

end

end A193891.P5785657787393125242

namespace A193891

/-- `A193892(∑[2*n]%comp[∑[n]])` -/
def P5785657787393125242.Spec : Prop :=
  ∀ n, P5785657787393125242.a n = A193891 n

end A193891

/-! ## A193891.P6442501962709426393

`A004275(A082652(n+1))+2-A193975(n)`
-/

namespace A193891.P6442501962709426393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (A082652 (n + 1)).toNat + (2 - A193975 n)

end

end A193891.P6442501962709426393

namespace A193891

/-- `A004275(A082652(n+1))+2-A193975(n)` -/
def P6442501962709426393.Spec : Prop :=
  ∀ n, P6442501962709426393.a n = A193891 n

end A193891

/-!
# A193892: Mirror of the triangle A193891.

The programs for A193892, the canonical program `A193892.P15798776508172553464` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193892 has offset 0).

The definition of A193892 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193892.P15798776508172553464

`T(n-1,k)+(row(n)+1-col(n))*row(n)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A193892

/-- `T(n-1,k)+(row(n)+1-col(n))*row(n)` -/
def P15798776508172553464.Spec : Prop :=
  ∀ n, P15798776508172553464.a n = A193892 n

theorem P15798776508172553464.correct : P15798776508172553464.Spec := by
  intro n
  simp only [A193892]

end A193892

/-! ## A193892.P171585840886232072

`A193891(∑[2*n]%comp[∑[n]])`
-/

namespace A193892.P171585840886232072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193891 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

end

end A193892.P171585840886232072

namespace A193892

/-- `A193891(∑[2*n]%comp[∑[n]])` -/
def P171585840886232072.Spec : Prop :=
  ∀ n, P171585840886232072.a n = A193892 n

end A193892

/-!
# A193893: Triangular array: the self-fusion of (p(n,x)), where p(n,x)=sum{(k+1)(n+1)*x^(n-k) : 0<=k<=n}.

The programs for A193893, there is no canonical definition to state claims against.
-/

/-! ## A193893.P1561547901370957000

`A193894(∑[2*n]%comp[∑[n]])`
-/

namespace A193893.P1561547901370957000
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193894 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

end

end A193893.P1561547901370957000

/-!
# A193894: Mirror of the triangle A193893.

The programs for A193894, there is no canonical definition to state claims against.
-/

/-! ## A193894.P11802725525615969128

`A193893(∑[2*n]%comp[∑[n]])`
-/

namespace A193894.P11802725525615969128
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193893 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

end

end A193894.P11802725525615969128

/-!
# A193895: Triangular array: the fusion of (p(n,x)) by (q(n,x)), where p(n,x)=sum{(k+1)*x^(n-k) : 0<=k<=n} and q(n,x)=sum{(k+1)*x^k : 0<=k<=n}.

The programs for A193895, the canonical program `A193895.P148095817775903078` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193895 has offset 0).

The definition of A193895 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193895.P148095817775903078

`T(n-1,k-1)+(row(n)+1-col(n))*row(n)` with `a(0)=1, a(1)=2, a(2)=1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A193895

/-- `T(n-1,k-1)+(row(n)+1-col(n))*row(n)` -/
def P148095817775903078.Spec : Prop :=
  ∀ n, P148095817775903078.a n = A193895 n

theorem P148095817775903078.correct : P148095817775903078.Spec := by
  intro n
  simp only [A193895]

end A193895

/-! ## A193895.P16331959873381325653

`floor(acot(n))+A004736(n+1)*A141418(n+1)`
-/

namespace A193895.P16331959873381325653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (n : ℝ)⌋ + A004736 (n + 1) * A141418 (n + 1)

end

end A193895.P16331959873381325653

namespace A193895

/-- `floor(acot(n))+A004736(n+1)*A141418(n+1)` -/
def P16331959873381325653.Spec : Prop :=
  ∀ n, P16331959873381325653.a n = A193895 n

end A193895

/-! ## A193895.P17552228225978231549

`C(2, n+2)+A003991(n+1)*A294317(n)/2`
-/

namespace A193895.P17552228225978231549
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose 2 (n + 2) : ℚ) + (A003991 (n + 1) * A294317 n : ℚ) / 2

end

end A193895.P17552228225978231549

namespace A193895

/-- `C(2, n+2)+A003991(n+1)*A294317(n)/2` -/
def P17552228225978231549.Spec : Prop :=
  ∀ n, P17552228225978231549.a n = (A193895 n : ℚ)

end A193895

/-! ## A193895.P8219246486205587368

`A003991(n+1)/2*A294317(A028310(n))`
-/

namespace A193895.P8219246486205587368
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003991 (n + 1) : ℚ) / 2 * (A294317 (A028310 n).toNat : ℚ)

end

end A193895.P8219246486205587368

namespace A193895

/-- `A003991(n+1)/2*A294317(A028310(n))` -/
def P8219246486205587368.Spec : Prop :=
  ∀ n, P8219246486205587368.a n = (A193895 n : ℚ)

end A193895

/-! ## A193895.P16032766178383364828

`(A141418(n+1)+A000007(n))*A004736(n+1)`
-/

namespace A193895.P16032766178383364828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A141418 (n + 1) + A000007 n) * A004736 (n + 1)

end

end A193895.P16032766178383364828

namespace A193895

/-- `(A141418(n+1)+A000007(n))*A004736(n+1)` -/
def P16032766178383364828.Spec : Prop :=
  ∀ n, P16032766178383364828.a n = A193895 n

end A193895

/-! ## A193895.P11648045704901875982

`A193896(A061579(n))`
-/

namespace A193895.P11648045704901875982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193896 (A061579 n).toNat

end

end A193895.P11648045704901875982

namespace A193895

/-- `A193896(A061579(n))` -/
def P11648045704901875982.Spec : Prop :=
  ∀ n, P11648045704901875982.a n = A193895 n

end A193895

/-! ## A193895.P12921856850008814200

`A028310(A004736(n+1)*A141418(n+1))`
-/

namespace A193895.P12921856850008814200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A004736 (n + 1) * A141418 (n + 1)).toNat

end

end A193895.P12921856850008814200

namespace A193895

/-- `A028310(A004736(n+1)*A141418(n+1))` -/
def P12921856850008814200.Spec : Prop :=
  ∀ n, P12921856850008814200.a n = A193895 n

end A193895

/-! ## A193895.P14305924098224002991

`A065033(A003991(n+1)*A294317(n))`
-/

namespace A193895.P14305924098224002991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A003991 (n + 1) * A294317 n).toNat

end

end A193895.P14305924098224002991

namespace A193895

/-- `A065033(A003991(n+1)*A294317(n))` -/
def P14305924098224002991.Spec : Prop :=
  ∀ n, P14305924098224002991.a n = A193895 n

end A193895

/-! ## A193895.P18036749574642458699

`A123108(A003991(n+1)*A294317(n))`
-/

namespace A193895.P18036749574642458699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A003991 (n + 1) * A294317 n).toNat

end

end A193895.P18036749574642458699

namespace A193895

/-- `A123108(A003991(n+1)*A294317(n))` -/
def P18036749574642458699.Spec : Prop :=
  ∀ n, P18036749574642458699.a n = A193895 n

end A193895

/-! ## A193895.P12139739193287016215

`A000005(A130321(n))*A028310(A141418(n+1))`
-/

namespace A193895.P12139739193287016215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A130321 n).toNat * A028310 (A141418 (n + 1)).toNat

end

end A193895.P12139739193287016215

namespace A193895

/-- `A000005(A130321(n))*A028310(A141418(n+1))` -/
def P12139739193287016215.Spec : Prop :=
  ∀ n, P12139739193287016215.a n = A193895 n

end A193895

/-!
# A193896: Mirror of the triangle A193895.

The programs for A193896, the canonical program `A193896.P6947218069882555250` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193896 has offset 0).

The definition of A193896 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193896.P6947218069882555250

`(col(n)+1)*row(n)+T(n-1,k)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A193896

/-- `(col(n)+1)*row(n)+T(n-1,k)` -/
def P6947218069882555250.Spec : Prop :=
  ∀ n, (P6947218069882555250.a n : ℤ) = A193896 n

theorem P6947218069882555250.correct : P6947218069882555250.Spec := by
  intro n
  simp only [A193896]

end A193896

/-! ## A193896.P11294203190861741413

`T(n,k-1)+T(n-1,k)+row(n)-T(n-1,k-1)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A193896.P11294203190861741413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  SequenceMachineLib.triLeft a n + SequenceMachineLib.triUp a n + (SequenceMachineLib.triRow n : ℤ) - SequenceMachineLib.triUpLeft a n

end

end A193896.P11294203190861741413

namespace A193896

/-- `T(n,k-1)+T(n-1,k)+row(n)-T(n-1,k-1)` -/
def P11294203190861741413.Spec : Prop :=
  ∀ n, P11294203190861741413.a n = A193896 n

end A193896

/-! ## A193896.P18005038487573610319

`ceil(A003991(n+1)/2*A134478(n))`
-/

namespace A193896.P18005038487573610319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A003991 (n + 1) : ℚ) / 2 * (A134478 n : ℚ)⌉

end

end A193896.P18005038487573610319

namespace A193896

/-- `ceil(A003991(n+1)/2*A134478(n))` -/
def P18005038487573610319.Spec : Prop :=
  ∀ n, P18005038487573610319.a n = A193896 n

end A193896

/-! ## A193896.P16473901489318777413

`A003991(abs(1-n)+2)*A134478(n)/2`
-/

namespace A193896.P16473901489318777413
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003991 (|1 - (n : ℤ)| + 2).toNat * A134478 n : ℚ) / 2

end

end A193896.P16473901489318777413

namespace A193896

/-- `A003991(abs(1-n)+2)*A134478(n)/2` -/
def P16473901489318777413.Spec : Prop :=
  ∀ n, P16473901489318777413.a n = (A193896 n : ℚ)

end A193896

/-! ## A193896.P2742871862234668460

`lcm(2, A003991(1-char[2]+n)*A134478(n))/2`
-/

namespace A193896.P2742871862234668460
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A003991 (1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (n : ℤ)).toNat * A134478 n) : ℚ) / 2

end

end A193896.P2742871862234668460

namespace A193896

/-- `lcm(2, A003991(1-char[2]+n)*A134478(n))/2` -/
def P2742871862234668460.Spec : Prop :=
  ∀ n, P2742871862234668460.a n = (A193896 n : ℚ)

end A193896

/-! ## A193896.P5195277257691254821

`floor(sqrt((A003991(n+1)*A051162(n)/2)²+1))`
-/

namespace A193896.P5195277257691254821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (((A003991 (n + 1) * A051162 n : ℚ) / 2) ^ 2 + 1 : ℝ)⌋

end

end A193896.P5195277257691254821

namespace A193896

/-- `floor(sqrt((A003991(n+1)*A051162(n)/2)²+1))` -/
def P5195277257691254821.Spec : Prop :=
  ∀ n, P5195277257691254821.a n = A193896 n

end A193896

/-! ## A193896.P7239067165041867018

`A193895(A061579(n))`
-/

namespace A193896.P7239067165041867018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193895 (A061579 n).toNat

end

end A193896.P7239067165041867018

namespace A193896

/-- `A193895(A061579(n))` -/
def P7239067165041867018.Spec : Prop :=
  ∀ n, P7239067165041867018.a n = A193896 n

end A193896

/-! ## A193896.P16169121404939193011

`A065033(A003991(n+1)*A051162(n))`
-/

namespace A193896.P16169121404939193011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A003991 (n + 1) * A051162 n).toNat

end

end A193896.P16169121404939193011

namespace A193896

/-- `A065033(A003991(n+1)*A051162(n))` -/
def P16169121404939193011.Spec : Prop :=
  ∀ n, P16169121404939193011.a n = A193896 n

end A193896

/-! ## A193896.P11992044958319293244

`A004525(A003991(n+1)*A134478(n))`
-/

namespace A193896.P11992044958319293244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A003991 (n + 1) * A134478 n).toNat

end

end A193896.P11992044958319293244

namespace A193896

/-- `A004525(A003991(n+1)*A134478(n))` -/
def P11992044958319293244.Spec : Prop :=
  ∀ n, P11992044958319293244.a n = A193896 n

end A193896

/-! ## A193896.P1026835512113060862

`A026741(A003991(n+1)*A134478(n))`
-/

namespace A193896.P1026835512113060862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A003991 (n + 1) * A134478 n).toNat

end

end A193896.P1026835512113060862

namespace A193896

/-- `A026741(A003991(n+1)*A134478(n))` -/
def P1026835512113060862.Spec : Prop :=
  ∀ n, P1026835512113060862.a n = A193896 n

end A193896

/-! ## A193896.P13617860334516442783

`A032742(A003991(n+1)*A134478(n))`
-/

namespace A193896.P13617860334516442783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A003991 (n + 1) * A134478 n).toNat

end

end A193896.P13617860334516442783

namespace A193896

/-- `A032742(A003991(n+1)*A134478(n))` -/
def P13617860334516442783.Spec : Prop :=
  ∀ n, P13617860334516442783.a n = A193896 n

end A193896

/-!
# A193897: Triangular array: the self-fusion of (p(n,x)), where p(n,x)=sum{(k+1)*x^k : 0<=k<=n}.

The programs for A193897, the canonical program `A193897.P6768447940052316770` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193897 has offset 0).

The definition of A193897 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193897.P6768447940052316770

`(1-(col(n)-row(n)))*A000217(A193738(n))`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A193897

/-- `(1-(col(n)-row(n)))*A000217(A193738(n))` -/
def P6768447940052316770.Spec : Prop :=
  ∀ n, P6768447940052316770.a n = A193897 n

theorem P6768447940052316770.correct : P6768447940052316770.Spec := by
  intro n
  simp only [A193897]

end A193897

/-! ## A193897.P16109360485842793469

`A000217(A193738(n))*A004736(n+1)`
-/

namespace A193897.P16109360485842793469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A193738 n).toNat * A004736 (n + 1)

end

end A193897.P16109360485842793469

namespace A193897

/-- `A000217(A193738(n))*A004736(n+1)` -/
def P16109360485842793469.Spec : Prop :=
  ∀ n, P16109360485842793469.a n = A193897 n

end A193897

/-! ## A193897.P4156137151607382919

`(A025581(n)+1)*A000217(A193738(n))`
-/

namespace A193897.P4156137151607382919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A025581 n + 1) * A000217 (A193738 n).toNat

end

end A193897.P4156137151607382919

namespace A193897

/-- `(A025581(n)+1)*A000217(A193738(n))` -/
def P4156137151607382919.Spec : Prop :=
  ∀ n, P4156137151607382919.a n = A193897 n

/-- Found by the tactic `unfold_references`. -/
theorem P4156137151607382919.correct : P4156137151607382919.Spec := by
  sequence_tactic Tactics.unfold_references [A193897] [A193897.P4156137151607382919.a, A193897.P6768447940052316770.a] [A000217, A000217.P10269402890581615239.a, A025581, A025581.P16112744757063613497.a, A193738, A193738.P13649006134602916258.a] {features := ["choose"]}

end A193897

/-! ## A193897.P4376453442624936989

`sqrt(A055461(n+1))*A000217(A193738(n))`
-/

namespace A193897.P4376453442624936989
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A055461 (n + 1) : ℝ) * (A000217 (A193738 n).toNat : ℝ)

end

end A193897.P4376453442624936989

namespace A193897

/-- `sqrt(A055461(n+1))*A000217(A193738(n))` -/
def P4376453442624936989.Spec : Prop :=
  ∀ n, P4376453442624936989.a n = (A193897 n : ℝ)

end A193897

/-! ## A193897.P14679635860743548561

`(A099375(n)+1)/2*A000217(A193738(n))`
-/

namespace A193897.P14679635860743548561
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099375 n + 1 : ℚ) / 2 * (A000217 (A193738 n).toNat : ℚ)

end

end A193897.P14679635860743548561

namespace A193897

/-- `(A099375(n)+1)/2*A000217(A193738(n))` -/
def P14679635860743548561.Spec : Prop :=
  ∀ n, P14679635860743548561.a n = (A193897 n : ℚ)

end A193897

/-! ## A193897.P4552836306190265476

`(val(A036561(n), 2)+1)*A000217(A193738(n))`
-/

namespace A193897.P4552836306190265476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (A036561 n).toNat 2 + 1 : ℤ) * A000217 (A193738 n).toNat

end

end A193897.P4552836306190265476

namespace A193897

/-- `(val(A036561(n), 2)+1)*A000217(A193738(n))` -/
def P4552836306190265476.Spec : Prop :=
  ∀ n, P4552836306190265476.a n = A193897 n

end A193897

/-! ## A193897.P6864125318497543343

`val(A043569(n+1), 2)*A000217(A193738(n))`
-/

namespace A193897.P6864125318497543343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (A043569 (n + 1)).toNat 2 : ℤ) * A000217 (A193738 n).toNat

end

end A193897.P6864125318497543343

namespace A193897

/-- `val(A043569(n+1), 2)*A000217(A193738(n))` -/
def P6864125318497543343.Spec : Prop :=
  ∀ n, P6864125318497543343.a n = A193897 n

end A193897

/-! ## A193897.P15949244344400274988

`A193898(A061579(n))`
-/

namespace A193897.P15949244344400274988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193898 (A061579 n).toNat

end

end A193897.P15949244344400274988

namespace A193897

/-- `A193898(A061579(n))` -/
def P15949244344400274988.Spec : Prop :=
  ∀ n, P15949244344400274988.a n = A193897 n

end A193897

/-! ## A193897.P9663305334500006084

`A104633(A061579(n)+Δ[A051162(n)])`
-/

namespace A193897.P9663305334500006084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051162 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104633 (A061579 n + (f1 (n + 1) - f1 n)).toNat

end

end A193897.P9663305334500006084

namespace A193897

/-- `A104633(A061579(n)+Δ[A051162(n)])` -/
def P9663305334500006084.Spec : Prop :=
  ∀ n, P9663305334500006084.a n = A193897 n

end A193897

/-! ## A193897.P6761648311402162011

`A000005(A130321(n))*A000217(A193738(n))`
-/

namespace A193897.P6761648311402162011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A130321 n).toNat * A000217 (A193738 n).toNat

end

end A193897.P6761648311402162011

namespace A193897

/-- `A000005(A130321(n))*A000217(A193738(n))` -/
def P6761648311402162011.Spec : Prop :=
  ∀ n, P6761648311402162011.a n = A193897 n

end A193897

/-!
# A193898: Mirror of the triangle A193897.

The programs for A193898, the canonical program `A193898.P13086397538471870160` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193898 has offset 0).

The definition of A193898 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193898.P13086397538471870160

`C(A193739(n)+1, 2)*(col(n)+1)`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A193898

/-- `C(A193739(n)+1, 2)*(col(n)+1)` -/
def P13086397538471870160.Spec : Prop :=
  ∀ n, (P13086397538471870160.a n : ℤ) = A193898 n

theorem P13086397538471870160.correct : P13086397538471870160.Spec := by
  intro n
  simp only [A193898]

end A193898

/-! ## A193898.P11029164827105701936

`A104633(2-A130296(n+1)+n)`
-/

namespace A193898.P11029164827105701936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104633 (2 - A130296 (n + 1) + (n : ℤ)).toNat

end

end A193898.P11029164827105701936

namespace A193898

/-- `A104633(2-A130296(n+1)+n)` -/
def P11029164827105701936.Spec : Prop :=
  ∀ n, P11029164827105701936.a n = A193898 n

end A193898

/-! ## A193898.P5159850351600674041

`C(A193739(n)+1, 2)*A002260(n+1)`
-/

namespace A193898.P5159850351600674041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (A193739 n + 1).toNat 2 : ℤ) * A002260 (n + 1)

end

end A193898.P5159850351600674041

namespace A193898

/-- `C(A193739(n)+1, 2)*A002260(n+1)` -/
def P5159850351600674041.Spec : Prop :=
  ∀ n, P5159850351600674041.a n = A193898 n

/-- Found by the tactic `unfold_references`. -/
theorem P5159850351600674041.correct : P5159850351600674041.Spec := by
  sequence_tactic Tactics.unfold_references [A193898] [A193898.P5159850351600674041.a, A193898.P13086397538471870160.a] [A002260, A002260.P9170571874073898642.a, A193739, A193739.P9019614009349243777.a] {features := ["choose"]}

end A193898

/-! ## A193898.P11279272889668488449

`A000217(A193739(n))*A002260(n+1)`
-/

namespace A193898.P11279272889668488449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A193739 n).toNat * A002260 (n + 1)

end

end A193898.P11279272889668488449

namespace A193898

/-- `A000217(A193739(n))*A002260(n+1)` -/
def P11279272889668488449.Spec : Prop :=
  ∀ n, P11279272889668488449.a n = A193898 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11279272889668488449.correct : P11279272889668488449.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A193898] [A193898.P11279272889668488449.a, A193898.P13086397538471870160.a] [A000217, A000217.P10269402890581615239.a, A002260, A002260.P9170571874073898642.a, A193739, A193739.P9019614009349243777.a]

end A193898

/-! ## A193898.P1603398041095839969

`(A002262(n)+1)*A000217(A193739(n))`
-/

namespace A193898.P1603398041095839969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002262 n + 1) * A000217 (A193739 n).toNat

end

end A193898.P1603398041095839969

namespace A193898

/-- `(A002262(n)+1)*A000217(A193739(n))` -/
def P1603398041095839969.Spec : Prop :=
  ∀ n, P1603398041095839969.a n = A193898 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P1603398041095839969.correct : P1603398041095839969.Spec := by
  sequence_tactic Tactics.window7_closers_references [A193898] [A193898.P1603398041095839969.a, A193898.P13086397538471870160.a] [A000217, A000217.P10269402890581615239.a, A002262, A002262.P17823619022233514403.a, A193739, A193739.P9019614009349243777.a]

end A193898

/-! ## A193898.P3129354338103607358

`abs(A140756(n+1))*A000217(A193739(n))`
-/

namespace A193898.P3129354338103607358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A140756 (n + 1)| * A000217 (A193739 n).toNat

end

end A193898.P3129354338103607358

namespace A193898

/-- `abs(A140756(n+1))*A000217(A193739(n))` -/
def P3129354338103607358.Spec : Prop :=
  ∀ n, P3129354338103607358.a n = A193898 n

end A193898

/-! ## A193898.P14826329378820425216

`A104633(n+1)/A066182(n+1)*A028310(n)`
-/

namespace A193898.P14826329378820425216
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A104633 (n + 1) : ℚ) / (A066182 (n + 1) : ℚ) * (A028310 n : ℚ)

end

end A193898.P14826329378820425216

namespace A193898

/-- `A104633(n+1)/A066182(n+1)*A028310(n)` -/
def P14826329378820425216.Spec : Prop :=
  ∀ n, P14826329378820425216.a n = (A193898 n : ℚ)

end A193898

/-! ## A193898.P13860109765105508188

`A193897(A061579(n))`
-/

namespace A193898.P13860109765105508188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193897 (A061579 n).toNat

end

end A193898.P13860109765105508188

namespace A193898

/-- `A193897(A061579(n))` -/
def P13860109765105508188.Spec : Prop :=
  ∀ n, P13860109765105508188.a n = A193898 n

end A193898

/-! ## A193898.P13440790748785728360

`A000217(A193739(n))*A097285(2*n+1)`
-/

namespace A193898.P13440790748785728360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A193739 n).toNat * A097285 (2 * n + 1)

end

end A193898.P13440790748785728360

namespace A193898

/-- `A000217(A193739(n))*A097285(2*n+1)` -/
def P13440790748785728360.Spec : Prop :=
  ∀ n, P13440790748785728360.a n = A193898 n

end A193898

/-! ## A193898.P17091090180435830672

`A028310(A104633(n+1)-A066182(n+1)+n)`
-/

namespace A193898.P17091090180435830672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A104633 (n + 1) - A066182 (n + 1) + (n : ℤ)).toNat

end

end A193898.P17091090180435830672

namespace A193898

/-- `A028310(A104633(n+1)-A066182(n+1)+n)` -/
def P17091090180435830672.Spec : Prop :=
  ∀ n, P17091090180435830672.a n = A193898 n

end A193898

/-!
# A193899: Triangular array: the self-fusion of (p(n,x)), where p(n,x)=x*p(n-1,x)+2^n, p(0,x)=1.

The programs for A193899, the canonical program `A193899.P4090892843741983888` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A193899 has offset 0).

The definition of A193899 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9870 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A193899.P4090892843741983888

`A193900(∑[2*n]%comp[∑[n]])`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A193899

/-- `A193900(∑[2*n]%comp[∑[n]])` -/
def P4090892843741983888.Spec : Prop :=
  ∀ n, P4090892843741983888.a n = A193899 n

theorem P4090892843741983888.correct : P4090892843741983888.Spec := by
  intro n
  simp only [A193899]

end A193899

/-! ## A193899.P15053392826088788193

`A115216(A245300(n)-A051162(n))`
-/

namespace A193899.P15053392826088788193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115216 (A245300 n - A051162 n).toNat

end

end A193899.P15053392826088788193

namespace A193899

/-- `A115216(A245300(n)-A051162(n))` -/
def P15053392826088788193.Spec : Prop :=
  ∀ n, P15053392826088788193.a n = A193899 n

end A193899

