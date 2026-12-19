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
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C010
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B006.C001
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A128700: Highly abundant numbers with an odd divisor sum.

The programs for A128700, there is no canonical definition to state claims against.
-/

/-! ## A128700.P15715751480192509833

`∩[∪[2*(n+1)², (n+1)²], A002093(n+1)]`
-/

namespace A128700.P15715751480192509833
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1) ^ 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f3 j = x) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002093 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A128700.P15715751480192509833

/-! ## A128700.P10952069684271304484

`filter[A002093(n+1), A053866(#)]`
-/

namespace A128700.P10952069684271304484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002093 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A053866 (f1 j).toNat = 1) n)

end

end A128700.P10952069684271304484

/-! ## A128700.P6226502824136998439

`filter[A002093(n+1), A093709(#)]`
-/

namespace A128700.P6226502824136998439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002093 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A093709 (f1 j).toNat = 1) n)

end

end A128700.P6226502824136998439

/-! ## A128700.P14877637180255847606

`filter[A002093(n+1), A326069(#)]`
-/

namespace A128700.P14877637180255847606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002093 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A326069 (f1 j).toNat = 1) n)

end

end A128700.P14877637180255847606

/-! ## A128700.P4775221486453508523

`filter[A002093(n+1), A379502(#)]`
-/

namespace A128700.P4775221486453508523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002093 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379502 (f1 j).toNat = 1) n)

end

end A128700.P4775221486453508523

/-!
# A128704: Number of groups of order A128703(n).

The programs for A128704, there is no canonical definition to state claims against.
-/

/-! ## A128704.P11423670108164598259

`A000001(A128703(n+1))`
-/

namespace A128704.P11423670108164598259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000001 (A128703 (n + 1)).toNat

end

end A128704.P11423670108164598259

/-! ## A128704.P5701578487663368231

`A201733(lcm(5, A128703(n+1)))`
-/

namespace A128704.P5701578487663368231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201733 (Int.lcm 5 (A128703 (n + 1)))

end

end A128704.P5701578487663368231

/-!
# A128706: Number of groups of order A128705(n).

The programs for A128706, there is no canonical definition to state claims against.
-/

/-! ## A128706.P14575378367046135655

`A000001(A128705(n+1))`
-/

namespace A128706.P14575378367046135655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000001 (A128705 (n + 1)).toNat

end

end A128706.P14575378367046135655

/-!
# A128707: Least number having the maximal distance between consecutive integers coprime to n.

The programs for A128707, there is no canonical definition to state claims against.
-/

/-! ## A128707.P10566244443378255249

`A006530(n+1)-A327403(A078599(n+1))`
-/

namespace A128707.P10566244443378255249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1) - A327403 (A078599 (n + 1)).toNat

end

end A128707.P10566244443378255249

/-! ## A128707.P11010386942195715678

`A006530(n+1)-A327403(A133900(n+1))`
-/

namespace A128707.P11010386942195715678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1) - A327403 (A133900 (n + 1)).toNat

end

end A128707.P11010386942195715678

/-! ## A128707.P17965572883744975169

`A006530(n+1)-A327403(A007955(n+1))`
-/

namespace A128707.P17965572883744975169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1) - A327403 (A007955 (n + 1)).toNat

end

end A128707.P17965572883744975169

/-! ## A128707.P8772400340396186258

`A165500(∏{p}[n+1, #])-∑{p}[n+1, gcd(n, #)]`
-/

namespace A128707.P8772400340396186258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165500 (∏ p ∈ Nat.primeFactors (f1 n), p) - ((∑ p ∈ Nat.primeFactors (f2 n), Nat.gcd n p : ℕ) : ℤ)

end

end A128707.P8772400340396186258

/-! ## A128707.P3430093084541860917

`A006530(2*(n+1))-A119569(A007947(n+1))`
-/

namespace A128707.P3430093084541860917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (2 * (n + 1)) - A119569 (A007947 (n + 1)).toNat

end

end A128707.P3430093084541860917

/-!
# A128708: Let j(n) be the Jacobsthal function, A048669. Then a(n) is the number of times that the gap j(n) appears between consecutive numbers <= n+1 and coprime to n.

The programs for A128708, the canonical program `A128708.P6544148237693271811` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128708 has offset 1).

The definition of A128708 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 242 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A128708.P12373371526580238343

`A003557(n+1)*A036453(A340365(n+1))`
-/

namespace A128708.P12373371526580238343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (n + 1) * A036453 (A340365 (n + 1)).toNat

end

end A128708.P12373371526580238343

namespace A128708

/-- `A003557(n+1)*A036453(A340365(n+1))` -/
def P12373371526580238343.Spec : Prop :=
  ∀ n, P12373371526580238343.a n = A128708 (n + 1)

end A128708

/-! ## A128708.P7339373985238192850

`A003557(n+1)*A040001(A070536(n+1)²)`
-/

namespace A128708.P7339373985238192850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (n + 1) * A040001 (A070536 (n + 1) ^ 2).toNat

end

end A128708.P7339373985238192850

namespace A128708

/-- `A003557(n+1)*A040001(A070536(n+1)²)` -/
def P7339373985238192850.Spec : Prop :=
  ∀ n, P7339373985238192850.a n = A128708 (n + 1)

end A128708

/-! ## A128708.P6438327305252904543

`A003557(n+1)*A040001(n*A070536(n+1))`
-/

namespace A128708.P6438327305252904543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (n + 1) * A040001 ((n : ℤ) * A070536 (n + 1)).toNat

end

end A128708.P6438327305252904543

namespace A128708

/-- `A003557(n+1)*A040001(n*A070536(n+1))` -/
def P6438327305252904543.Spec : Prop :=
  ∀ n, P6438327305252904543.a n = A128708 (n + 1)

end A128708

/-! ## A128708.P6544148237693271811

`A000188(gcd(A000082(n+1), A065958(n+1)))`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A128708

/-- `A000188(gcd(A000082(n+1), A065958(n+1)))` -/
def P6544148237693271811.Spec : Prop :=
  ∀ n, P6544148237693271811.a n = A128708 (n + 1)

theorem P6544148237693271811.correct : P6544148237693271811.Spec := by
  intro n
  simp only [A128708, Nat.add_sub_cancel]

end A128708

/-! ## A128708.P198865483027723102

`A003557(n+1)*A076820(A300451(A076820(n+1)))`
-/

namespace A128708.P198865483027723102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (n + 1) * A076820 (A300451 (A076820 (n + 1)).toNat).toNat

end

end A128708.P198865483027723102

namespace A128708

/-- `A003557(n+1)*A076820(A300451(A076820(n+1)))` -/
def P198865483027723102.Spec : Prop :=
  ∀ n, P198865483027723102.a n = A128708 (n + 1)

end A128708

/-! ## A128708.P679588759949524905

`A003557(n+1)*A074473(A062513(2*(n+1)))`
-/

namespace A128708.P679588759949524905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (n + 1) * A074473 (A062513 (2 * (n + 1))).toNat

end

end A128708.P679588759949524905

namespace A128708

/-- `A003557(n+1)*A074473(A062513(2*(n+1)))` -/
def P679588759949524905.Spec : Prop :=
  ∀ n, P679588759949524905.a n = A128708 (n + 1)

end A128708

/-! ## A128708.P5991840013502315608

`A003557(n+1)*A323437(A000265(n+1))`
-/

namespace A128708.P5991840013502315608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (n + 1) * A323437 (A000265 (n + 1)).toNat

end

end A128708.P5991840013502315608

namespace A128708

/-- `A003557(n+1)*A323437(A000265(n+1))` -/
def P5991840013502315608.Spec : Prop :=
  ∀ n, P5991840013502315608.a n = A128708 (n + 1)

end A128708

/-!
# A128709: O.g.f.: A(x) = 1/(1-1*x/(1-3*x/(1-5*x/(1-7*x/(1-...-(2n-1)*x/(1-...)))))) (continued fraction).

The programs for A128709, there is no canonical definition to state claims against.
-/

/-! ## A128709.P2778536682805096898

`∑{#}[n, A094344(C(n+1, 2)+#)*3^(n-#)]`
-/

namespace A128709.P2778536682805096898
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (A094344 (Nat.choose (n + 1) 2 + k) : ℚ) * (3 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A128709.P2778536682805096898

/-! ## A128709.P9882141802074523146

`∑{#}[n, (-1)^#*2^(n-#)*A053979(C(n+1, 2)+#)]`
-/

namespace A128709.P9882141802074523146
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((-1) ^ k : ℚ) * (2 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (A053979 (Nat.choose (n + 1) 2 + k) : ℚ)

end

end A128709.P9882141802074523146

/-! ## A128709.P5960392174313791405

`A291261(∑[n+2]-1)`
-/

namespace A128709.P5960392174313791405
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291261 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A128709.P5960392174313791405

/-!
# A128710: Triangle read by rows: T(n,k) = (k+2)*binomial(n,k) (0 <= k <= n).

The programs for A128710, the canonical program `A128710.P2966919769106220333` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128710 has offset 0).

The definition of A128710 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(col(n)+2)*C(row(n), col(n))` (program `A128710.P2966919769106220333`, by `A128710.P2966919769106220333.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A128710.P2966919769106220333

`(col(n)+2)*C(row(n), col(n))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A128710

/-- `(col(n)+2)*C(row(n), col(n))` -/
def P2966919769106220333.Spec : Prop :=
  ∀ n, (P2966919769106220333.a n : ℤ) = A128710 n

theorem P2966919769106220333.correct : P2966919769106220333.Spec := by
  intro n
  simp only [A128710]

end A128710

/-! ## A128710.P12043053829495665225

`(2+col(n))*A007318(n)`
-/

namespace A128710.P12043053829495665225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 + SequenceMachineLib.triCol n : ℤ) * A007318 n

end

end A128710.P12043053829495665225

namespace A128710

/-- `(2+col(n))*A007318(n)` -/
def P12043053829495665225.Spec : Prop :=
  ∀ n, P12043053829495665225.a n = A128710 n

/-- Found by the tactic `unfold_references`. -/
theorem P12043053829495665225.correct : P12043053829495665225.Spec := by
  intro n
  simp only [A128710, Nat.add_sub_cancel, A128710.P12043053829495665225.a, A128710.P2966919769106220333.a, A007318, A007318.P11755526479805562006.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128710

/-! ## A128710.P18237597034143932041

`A097805(n)+T(n-1,k)+T(n-1,k-1)` with `a(0)=2`
-/

namespace A128710.P18237597034143932041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A097805 n + (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A128710.P18237597034143932041

namespace A128710

/-- `A097805(n)+T(n-1,k)+T(n-1,k-1)` -/
def P18237597034143932041.Spec : Prop :=
  ∀ n, P18237597034143932041.a n = A128710 n

end A128710

/-! ## A128710.P16009665048439338330

`abs((col(n)+2)*A108086(n))`
-/

namespace A128710.P16009665048439338330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(SequenceMachineLib.triCol n + 2 : ℤ) * A108086 n|

end

end A128710.P16009665048439338330

namespace A128710

/-- `abs((col(n)+2)*A108086(n))` -/
def P16009665048439338330.Spec : Prop :=
  ∀ n, P16009665048439338330.a n = A128710 n

end A128710

/-! ## A128710.P17817990342057090130

`(col(n)+2)*abs(A117440(n))`
-/

namespace A128710.P17817990342057090130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n + 2 : ℤ) * |A117440 n|

end

end A128710.P17817990342057090130

namespace A128710

/-- `(col(n)+2)*abs(A117440(n))` -/
def P17817990342057090130.Spec : Prop :=
  ∀ n, P17817990342057090130.a n = A128710 n

end A128710

/-! ## A128710.P8637247251066424093

`(col(n)+2)*Δ[A102363(n)]`
-/

namespace A128710.P8637247251066424093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n + 2 : ℤ) * (f1 (n + 1) - f1 n)

end

end A128710.P8637247251066424093

namespace A128710

/-- `(col(n)+2)*Δ[A102363(n)]` -/
def P8637247251066424093.Spec : Prop :=
  ∀ n, P8637247251066424093.a n = A128710 n

end A128710

/-! ## A128710.P11089607376530709987

`A103406(n)+C(row(n), col(n))`
-/

namespace A128710.P11089607376530709987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103406 n + (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ)

end

end A128710.P11089607376530709987

namespace A128710

/-- `A103406(n)+C(row(n), col(n))` -/
def P11089607376530709987.Spec : Prop :=
  ∀ n, P11089607376530709987.a n = A128710 n

end A128710

/-! ## A128710.P3337549446234895823

`A103406(n)+A007318(n)`
-/

namespace A128710.P3337549446234895823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103406 n + A007318 n

end

end A128710.P3337549446234895823

namespace A128710

/-- `A103406(n)+A007318(n)` -/
def P3337549446234895823.Spec : Prop :=
  ∀ n, P3337549446234895823.a n = A128710 n

end A128710

/-! ## A128710.P18317442702283232897

`A127952(n)+A029653(n)`
-/

namespace A128710.P18317442702283232897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127952 n + A029653 n

end

end A128710.P18317442702283232897

namespace A128710

/-- `A127952(n)+A029653(n)` -/
def P18317442702283232897.Spec : Prop :=
  ∀ n, P18317442702283232897.a n = A128710 n

end A128710

/-! ## A128710.P14967159144209993806

`A134399(n)+A124927(n)`
-/

namespace A128710.P14967159144209993806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134399 n + A124927 n

end

end A128710.P14967159144209993806

namespace A128710

/-- `A134399(n)+A124927(n)` -/
def P14967159144209993806.Spec : Prop :=
  ∀ n, P14967159144209993806.a n = A128710 n

/-- Found by the tactic `unfold_references`. -/
theorem P14967159144209993806.correct : P14967159144209993806.Spec := by
  intro n
  simp only [A128710, Nat.add_sub_cancel, A128710.P14967159144209993806.a, A128710.P2966919769106220333.a, A124927, A124927.P17604735258477923132.a, A134399, A134399.P11389715286082548429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128710

/-! ## A128710.P9639449467593876069

`A103406(n)+abs(A130595(n))`
-/

namespace A128710.P9639449467593876069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103406 n + |A130595 n|

end

end A128710.P9639449467593876069

namespace A128710

/-- `A103406(n)+abs(A130595(n))` -/
def P9639449467593876069.Spec : Prop :=
  ∀ n, P9639449467593876069.a n = A128710 n

end A128710

/-! ## A128710.P4470184576621749123

`A103406(n)+sqrt(A008459(n))`
-/

namespace A128710.P4470184576621749123
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A103406 n : ℝ) + Real.sqrt (A008459 n : ℝ)

end

end A128710.P4470184576621749123

namespace A128710

/-- `A103406(n)+sqrt(A008459(n))` -/
def P4470184576621749123.Spec : Prop :=
  ∀ n, P4470184576621749123.a n = (A128710 n : ℝ)

end A128710

/-! ## A128710.P18202219584767527215

`A103406(n)+Δ[A102363(n)]`
-/

namespace A128710.P18202219584767527215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103406 n + (f1 (n + 1) - f1 n)

end

end A128710.P18202219584767527215

namespace A128710

/-- `A103406(n)+Δ[A102363(n)]` -/
def P18202219584767527215.Spec : Prop :=
  ∀ n, P18202219584767527215.a n = A128710 n

end A128710

/-! ## A128710.P14975480729290101178

`A055137(n)+A003506(n+1)`
-/

namespace A128710.P14975480729290101178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055137 n + A003506 (n + 1)

end

end A128710.P14975480729290101178

namespace A128710

/-- `A055137(n)+A003506(n+1)` -/
def P14975480729290101178.Spec : Prop :=
  ∀ n, P14975480729290101178.a n = A128710 n

/-- Found by the tactic `unfold_references`. -/
theorem P14975480729290101178.correct : P14975480729290101178.Spec := by
  intro n
  simp only [A128710, Nat.add_sub_cancel, A128710.P14975480729290101178.a, A128710.P2966919769106220333.a, A003506, A003506.P13263006833711295772.a, A055137, A055137.P4947269043486433817.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128710

/-! ## A128710.P15019810598382436953

`A135278(n)+A128133(n+1)`
-/

namespace A128710.P15019810598382436953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135278 n + A128133 (n + 1)

end

end A128710.P15019810598382436953

namespace A128710

/-- `A135278(n)+A128133(n+1)` -/
def P15019810598382436953.Spec : Prop :=
  ∀ n, P15019810598382436953.a n = A128710 n

/-- Found by the tactic `unfold_references`. -/
theorem P15019810598382436953.correct : P15019810598382436953.Spec := by
  intro n
  simp only [A128710, Nat.add_sub_cancel, A128710.P15019810598382436953.a, A128710.P2966919769106220333.a, A128133, A128133.P8730551136205866684.a, A135278, A135278.P15294612270063548765.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128710

/-! ## A128710.P4203646647659010461

`(A002262(n)+2)*A007318(n)`
-/

namespace A128710.P4203646647659010461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002262 n + 2) * A007318 n

end

end A128710.P4203646647659010461

namespace A128710

/-- `(A002262(n)+2)*A007318(n)` -/
def P4203646647659010461.Spec : Prop :=
  ∀ n, P4203646647659010461.a n = A128710 n

/-- Found by the tactic `unfold_references`. -/
theorem P4203646647659010461.correct : P4203646647659010461.Spec := by
  intro n
  simp only [A128710, Nat.add_sub_cancel, A128710.P4203646647659010461.a, A128710.P2966919769106220333.a, A002262, A002262.P17823619022233514403.a, A007318, A007318.P11755526479805562006.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128710

/-! ## A128710.P9895947152087017169

`A103406(n)+A028326(n)/2`
-/

namespace A128710.P9895947152087017169
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A103406 n : ℚ) + (A028326 n : ℚ) / 2

end

end A128710.P9895947152087017169

namespace A128710

/-- `A103406(n)+A028326(n)/2` -/
def P9895947152087017169.Spec : Prop :=
  ∀ n, P9895947152087017169.a n = (A128710 n : ℚ)

end A128710

/-! ## A128710.P9301323251095555303

`abs((A002262(n)+2)*A108086(n))`
-/

namespace A128710.P9301323251095555303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(A002262 n + 2) * A108086 n|

end

end A128710.P9301323251095555303

namespace A128710

/-- `abs((A002262(n)+2)*A108086(n))` -/
def P9301323251095555303.Spec : Prop :=
  ∀ n, P9301323251095555303.a n = A128710 n

end A128710

/-! ## A128710.P3400245439921813382

`abs((A002262(n)+2)*A130595(n))`
-/

namespace A128710.P3400245439921813382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(A002262 n + 2) * A130595 n|

end

end A128710.P3400245439921813382

namespace A128710

/-- `abs((A002262(n)+2)*A130595(n))` -/
def P3400245439921813382.Spec : Prop :=
  ∀ n, P3400245439921813382.a n = A128710 n

end A128710

/-! ## A128710.P5040750758244615441

`A128065(n+1)+A093375(n+1)`
-/

namespace A128710.P5040750758244615441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128065 (n + 1) + A093375 (n + 1)

end

end A128710.P5040750758244615441

namespace A128710

/-- `A128065(n+1)+A093375(n+1)` -/
def P5040750758244615441.Spec : Prop :=
  ∀ n, P5040750758244615441.a n = A128710 n

end A128710

/-!
# A128711: Expansion of phi(x) * psi(x^4) * phi(-x^4)^4 in powers of x where phi(), psi() are Ramanujan theta functions.

The programs for A128711, there is no canonical definition to state claims against.
-/

/-! ## A128711.P14025344272524193464

`A030207(Δ[n²])/(-1)^n`
-/

namespace A128711.P14025344272524193464
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A030207 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / ((-1) ^ n : ℚ)

end

end A128711.P14025344272524193464

/-! ## A128711.P8190914543839198575

`(-1)^n*A030207(2*n+1)`
-/

namespace A128711.P8190914543839198575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A030207 (2 * n + 1)

end

end A128711.P8190914543839198575

/-! ## A128711.P1130286990240218398

`A030207(1+2*n)*A033999(n)`
-/

namespace A128711.P1130286990240218398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030207 (1 + 2 * n) * A033999 n

end

end A128711.P1130286990240218398

/-! ## A128711.P6187152072165522527

`A030207(2*n+1)*A056594(2*n)`
-/

namespace A128711.P6187152072165522527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030207 (2 * n + 1) * A056594 (2 * n)

end

end A128711.P6187152072165522527

/-! ## A128711.P5058549661612219269

`A030207(2*n+1)*A294653(A006519(n+1))`
-/

namespace A128711.P5058549661612219269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030207 (2 * n + 1) * A294653 (A006519 (n + 1)).toNat

end

end A128711.P5058549661612219269

/-!
# A128712: Expansion of q^(-1/8)* eta(q)^5* eta(q^2)^3/ eta(q^4)^2 in powers of q.

The programs for A128712, there is no canonical definition to state claims against.
-/

/-! ## A128712.P14544410031967877886

`A128711(4*n)`
-/

namespace A128712.P14544410031967877886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128711 (4 * n)

end

end A128712.P14544410031967877886

/-! ## A128712.P4893709234781099804

`A128711(A008574(n))-A000007(n)`
-/

namespace A128712.P4893709234781099804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128711 (A008574 n).toNat - A000007 n

end

end A128712.P4893709234781099804

/-! ## A128712.P6607585193747999569

`A128711(A008574(n))^A276088(A004273(n))`
-/

namespace A128712.P6607585193747999569
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128711 (A008574 n).toNat : ℚ) ^ (A276088 (A004273 n).toNat : ℤ)

end

end A128712.P6607585193747999569

/-! ## A128712.P7432837795440766622

`A128711(A008574(n)+A000007(n))+A000007(n)`
-/

namespace A128712.P7432837795440766622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128711 (A008574 n + A000007 n).toNat + A000007 n

end

end A128712.P7432837795440766622

/-! ## A128712.P13255440183970596692

`A030207(8*n+1)`
-/

namespace A128712.P13255440183970596692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030207 (8 * n + 1)

end

end A128712.P13255440183970596692

/-!
# A128713: Expansion of q^(-3/8)* eta(q)^7* eta(q^4)^2/ eta(q^2)^3 in powers of q.

The programs for A128713, there is no canonical definition to state claims against.
-/

/-! ## A128713.P17959062935435126089

`A128711(4*n+1)/2`
-/

namespace A128713.P17959062935435126089
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128711 (4 * n + 1) : ℚ) / 2

end

end A128713.P17959062935435126089

/-! ## A128713.P4122245840140965824

`-(A030207(A017101(n))/2)`
-/

namespace A128713.P4122245840140965824
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -((A030207 (A017101 n).toNat : ℚ) / 2)

end

end A128713.P4122245840140965824

/-!
# A128714: Number of skew Dyck paths of semilength n ending with a left step.

The programs for A128714, the canonical program `A128714.P13217542877390641147` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128714 has offset 0).

The definition of A128714 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 149 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A128714.P13217542877390641147

`Δ[A033321(abs(1-n))]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A128714

/-- `Δ[A033321(abs(1-n))]` -/
def P13217542877390641147.Spec : Prop :=
  ∀ n, P13217542877390641147.a n = A128714 n

theorem P13217542877390641147.correct : P13217542877390641147.Spec := by
  intro n
  simp only [A128714]

end A128714

/-! ## A128714.P14934204089684934764

`A002212(n)-A033321(n)`
-/

namespace A128714.P14934204089684934764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002212 n - A033321 n

end

end A128714.P14934204089684934764

namespace A128714

/-- `A002212(n)-A033321(n)` -/
def P14934204089684934764.Spec : Prop :=
  ∀ n, P14934204089684934764.a n = A128714 n

end A128714

/-! ## A128714.P13099834438250713693

`A025238(n+1)%A033321(n)`
-/

namespace A128714.P13099834438250713693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A025238 (n + 1)) (A033321 n)

end

end A128714.P13099834438250713693

namespace A128714

/-- `A025238(n+1)%A033321(n)` -/
def P13099834438250713693.Spec : Prop :=
  ∀ n, P13099834438250713693.a n = A128714 n

end A128714

/-! ## A128714.P11155450779896406729

`A002215(A004273(n)+1)-A033321(n)`
-/

namespace A128714.P11155450779896406729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002215 (A004273 n + 1).toNat - A033321 n

end

end A128714.P11155450779896406729

namespace A128714

/-- `A002215(A004273(n)+1)-A033321(n)` -/
def P11155450779896406729.Spec : Prop :=
  ∀ n, P11155450779896406729.a n = A128714 n

end A128714

/-! ## A128714.P13048388432817352254

`A033321(n)-A033321(A028310(n)-1)`
-/

namespace A128714.P13048388432817352254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033321 n - A033321 (A028310 n - 1).toNat

end

end A128714.P13048388432817352254

namespace A128714

/-- `A033321(n)-A033321(A028310(n)-1)` -/
def P13048388432817352254.Spec : Prop :=
  ∀ n, P13048388432817352254.a n = A128714 n

end A128714

/-! ## A128714.P11406508674633391846

`A129167(A000007(n)+n)-A181768(n)`
-/

namespace A128714.P11406508674633391846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129167 (A000007 n + (n : ℤ)).toNat - A181768 n

end

end A128714.P11406508674633391846

namespace A128714

/-- `A129167(A000007(n)+n)-A181768(n)` -/
def P11406508674633391846.Spec : Prop :=
  ∀ n, P11406508674633391846.a n = A128714 n

end A128714

/-! ## A128714.P12931283739000562600

`A033321(n)-A033321(A004273(n)-n)`
-/

namespace A128714.P12931283739000562600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033321 n - A033321 (A004273 n - (n : ℤ)).toNat

end

end A128714.P12931283739000562600

namespace A128714

/-- `A033321(n)-A033321(A004273(n)-n)` -/
def P12931283739000562600.Spec : Prop :=
  ∀ n, P12931283739000562600.a n = A128714 n

end A128714

/-! ## A128714.P16621077737355479611

`A033321(n)-A033321(n-A057427(n))`
-/

namespace A128714.P16621077737355479611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033321 n - A033321 ((n : ℤ) - A057427 n).toNat

end

end A128714.P16621077737355479611

namespace A128714

/-- `A033321(n)-A033321(n-A057427(n))` -/
def P16621077737355479611.Spec : Prop :=
  ∀ n, P16621077737355479611.a n = A128714 n

end A128714

/-! ## A128714.P16728726482903124928

`Δ[A181768(n)]%A033321(n)`
-/

namespace A128714.P16728726482903124928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181768 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A033321 n)

end

end A128714.P16728726482903124928

namespace A128714

/-- `Δ[A181768(n)]%A033321(n)` -/
def P16728726482903124928.Spec : Prop :=
  ∀ n, P16728726482903124928.a n = A128714 n

end A128714

/-! ## A128714.P3276927990257663442

`A002212(n)+A129167(n)-∑[A002212(n)]`
-/

namespace A128714.P3276927990257663442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002212 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002212 n + (A129167 n - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A128714.P3276927990257663442

namespace A128714

/-- `A002212(n)+A129167(n)-∑[A002212(n)]` -/
def P3276927990257663442.Spec : Prop :=
  ∀ n, P3276927990257663442.a n = A128714 n

end A128714

/-! ## A128714.P3876528381204925600

`(A002212(n)%A007317(n+1))%A033321(n)`
-/

namespace A128714.P3876528381204925600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (A002212 n) (A007317 (n + 1))) (A033321 n)

end

end A128714.P3876528381204925600

namespace A128714

/-- `(A002212(n)%A007317(n+1))%A033321(n)` -/
def P3876528381204925600.Spec : Prop :=
  ∀ n, P3876528381204925600.a n = A128714 n

end A128714

/-! ## A128714.P3814143372952658537

`A128732(n)-A128734(n)`
-/

namespace A128714.P3814143372952658537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128732 n - A128734 n

end

end A128714.P3814143372952658537

namespace A128714

/-- `A128732(n)-A128734(n)` -/
def P3814143372952658537.Spec : Prop :=
  ∀ n, P3814143372952658537.a n = A128714 n

/-- Found by the tactic `unfold_references`. -/
theorem P3814143372952658537.correct : P3814143372952658537.Spec := by
  intro n
  simp only [A128714, Nat.add_sub_cancel, A128714.P3814143372952658537.a, A128714.P13217542877390641147.f1, A128714.P13217542877390641147.a, A033321, A033321.P18077803018006367237.f1, A033321.P18077803018006367237.a, A128732, A128732.P11834199392977418506.a, A128734, A128734.P4148169688179482597.a, A085362, A085362.P5421159430058564435.a, A091965, A091965.P4866092518920412310.a, A126568, A126568.P6461263699830526418.a, A262664, A262664.P13727299382595381877.a, A303952, A303952.P9236870532199443884.f1, A303952.P9236870532199443884.a, A014300, A014300.P6272885527061733046.a, A138415, A138415.P3566733532317934836.f1, A138415.P3566733532317934836.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128714

/-! ## A128714.P17419103176185702392

`A128730(n)-A128737(n)`
-/

namespace A128714.P17419103176185702392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128730 n - A128737 n

end

end A128714.P17419103176185702392

namespace A128714

/-- `A128730(n)-A128737(n)` -/
def P17419103176185702392.Spec : Prop :=
  ∀ n, P17419103176185702392.a n = A128714 n

/-- Found by the tactic `unfold_references`. -/
theorem P17419103176185702392.correct : P17419103176185702392.Spec := by
  intro n
  simp only [A128714, Nat.add_sub_cancel, A128714.P17419103176185702392.a, A128714.P13217542877390641147.f1, A128714.P13217542877390641147.a, A033321, A033321.P18077803018006367237.f1, A033321.P18077803018006367237.a, A128730, A128730.P15181812768634604467.a, A128737, A128737.P6720251311095807254.a, A091965, A091965.P4866092518920412310.a, A128726, A128726.P11224650859370575509.f1, A128726.P11224650859370575509.a, A128732, A128732.P11834199392977418506.a, A085362, A085362.P5421159430058564435.a, A126568, A126568.P6461263699830526418.a, A128740, A128740.P6318519541313980381.a, A128734, A128734.P4148169688179482597.a, A262664, A262664.P13727299382595381877.a, A303952, A303952.P9236870532199443884.f1, A303952.P9236870532199443884.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128714

/-! ## A128714.P10154083336399033556

`2*A128732(n)-A128740(n)`
-/

namespace A128714.P10154083336399033556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A128732 n - A128740 n

end

end A128714.P10154083336399033556

namespace A128714

/-- `2*A128732(n)-A128740(n)` -/
def P10154083336399033556.Spec : Prop :=
  ∀ n, P10154083336399033556.a n = A128714 n

/-- Found by the tactic `unfold_references`. -/
theorem P10154083336399033556.correct : P10154083336399033556.Spec := by
  intro n
  simp only [A128714, Nat.add_sub_cancel, A128714.P10154083336399033556.a, A128714.P13217542877390641147.f1, A128714.P13217542877390641147.a, A033321, A033321.P18077803018006367237.f1, A033321.P18077803018006367237.a, A128732, A128732.P11834199392977418506.a, A128740, A128740.P6318519541313980381.a, A085362, A085362.P5421159430058564435.a, A091965, A091965.P4866092518920412310.a, A126568, A126568.P6461263699830526418.a, A128734, A128734.P4148169688179482597.a, A262664, A262664.P13727299382595381877.a, A303952, A303952.P9236870532199443884.f1, A303952.P9236870532199443884.a, A014300, A014300.P6272885527061733046.a, A138415, A138415.P3566733532317934836.f1, A138415.P3566733532317934836.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128714

/-! ## A128714.P4438454020999801325

`A128740(n)-2*A128734(n)`
-/

namespace A128714.P4438454020999801325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128740 n - 2 * A128734 n

end

end A128714.P4438454020999801325

namespace A128714

/-- `A128740(n)-2*A128734(n)` -/
def P4438454020999801325.Spec : Prop :=
  ∀ n, P4438454020999801325.a n = A128714 n

/-- Found by the tactic `unfold_references`. -/
theorem P4438454020999801325.correct : P4438454020999801325.Spec := by
  intro n
  simp only [A128714, Nat.add_sub_cancel, A128714.P4438454020999801325.a, A128714.P13217542877390641147.f1, A128714.P13217542877390641147.a, A033321, A033321.P18077803018006367237.f1, A033321.P18077803018006367237.a, A128734, A128734.P4148169688179482597.a, A128740, A128740.P6318519541313980381.a, A091965, A091965.P4866092518920412310.a, A128732, A128732.P11834199392977418506.a, A085362, A085362.P5421159430058564435.a, A126568, A126568.P6461263699830526418.a, A262664, A262664.P13727299382595381877.a, A303952, A303952.P9236870532199443884.f1, A303952.P9236870532199443884.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128714

/-! ## A128714.P15548015442121520021

`2*A128732(n)-Δ[A128726(n)]`
-/

namespace A128714.P15548015442121520021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128726 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A128732 n - (f1 (n + 1) - f1 n)

end

end A128714.P15548015442121520021

namespace A128714

/-- `2*A128732(n)-Δ[A128726(n)]` -/
def P15548015442121520021.Spec : Prop :=
  ∀ n, P15548015442121520021.a n = A128714 n

end A128714

/-! ## A128714.P10016351849437322410

`Δ[A128726(n)]-2*A128734(n)`
-/

namespace A128714.P10016351849437322410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128726 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 2 * A128734 n

end

end A128714.P10016351849437322410

namespace A128714

/-- `Δ[A128726(n)]-2*A128734(n)` -/
def P10016351849437322410.Spec : Prop :=
  ∀ n, P10016351849437322410.a n = A128714 n

end A128714

/-! ## A128714.P18291961960050078215

`Δ[A171486(C(n, 2))]`
-/

namespace A128714.P18291961960050078215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171486 (Nat.choose n 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A128714.P18291961960050078215

namespace A128714

/-- `Δ[A171486(C(n, 2))]` -/
def P18291961960050078215.Spec : Prop :=
  ∀ n, P18291961960050078215.a n = A128714 n

end A128714

/-! ## A128714.P6139441901131720693

`A002212(n)-A110877(∑[n])`
-/

namespace A128714.P6139441901131720693
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002212 n - A110877 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A128714.P6139441901131720693

namespace A128714

/-- `A002212(n)-A110877(∑[n])` -/
def P6139441901131720693.Spec : Prop :=
  ∀ n, P6139441901131720693.a n = A128714 n

end A128714

/-! ## A128714.P6670334356610868090

`A110877(∑[n])-A110877(A161680(n))`
-/

namespace A128714.P6670334356610868090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110877 (∑ j ∈ Finset.range (n + 1), f1 j) - A110877 (A161680 n).toNat

end

end A128714.P6670334356610868090

namespace A128714

/-- `A110877(∑[n])-A110877(A161680(n))` -/
def P6670334356610868090.Spec : Prop :=
  ∀ n, P6670334356610868090.a n = A128714 n

end A128714

/-!
# A128715: A131830 + A103451 - A000012 as infinite lower triangular matrices.

The programs for A128715, the canonical program `A128715.P7289910566905276765` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128715 has offset 0).

The definition of A128715 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A128715.P7289910566905276765

`A103516(n)+A014473(n)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A128715

/-- `A103516(n)+A014473(n)` -/
def P7289910566905276765.Spec : Prop :=
  ∀ n, P7289910566905276765.a n = A128715 n

theorem P7289910566905276765.correct : P7289910566905276765.Spec := by
  intro n
  simp only [A128715]

end A128715

/-! ## A128715.P7868844230135414618

`A131830(n)-log2(A154325(n))`
-/

namespace A128715.P7868844230135414618
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A131830 n : ℝ) - Real.logb 2 (A154325 n : ℝ)

end

end A128715.P7868844230135414618

namespace A128715

/-- `A131830(n)-log2(A154325(n))` -/
def P7868844230135414618.Spec : Prop :=
  ∀ n, P7868844230135414618.a n = (A128715 n : ℝ)

end A128715

/-! ## A128715.P17196634649110351724

`A144217(1+n)+A132044(n)`
-/

namespace A128715.P17196634649110351724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144217 (1 + n) + A132044 n

end

end A128715.P17196634649110351724

namespace A128715

/-- `A144217(1+n)+A132044(n)` -/
def P17196634649110351724.Spec : Prop :=
  ∀ n, P17196634649110351724.a n = A128715 n

end A128715

/-! ## A128715.P9020321126925258599

`A007318(n)+A103516(n)-1`
-/

namespace A128715.P9020321126925258599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + (A103516 n - 1)

end

end A128715.P9020321126925258599

namespace A128715

/-- `A007318(n)+A103516(n)-1` -/
def P9020321126925258599.Spec : Prop :=
  ∀ n, P9020321126925258599.a n = A128715 n

end A128715

/-! ## A128715.P4602842751733376885

`A103451(n)+A131830(n)-1`
-/

namespace A128715.P4602842751733376885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103451 n + (A131830 n - 1)

end

end A128715.P4602842751733376885

namespace A128715

/-- `A103451(n)+A131830(n)-1` -/
def P4602842751733376885.Spec : Prop :=
  ∀ n, P4602842751733376885.a n = A128715 n

end A128715

/-! ## A128715.P16231350500616334770

`A131821(n+1)*A132044(n)`
-/

namespace A128715.P16231350500616334770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131821 (n + 1) * A132044 n

end

end A128715.P16231350500616334770

namespace A128715

/-- `A131821(n+1)*A132044(n)` -/
def P16231350500616334770.Spec : Prop :=
  ∀ n, P16231350500616334770.a n = A128715 n

end A128715

/-! ## A128715.P5541676389363841788

`2*A131830(n)-A132073(n)`
-/

namespace A128715.P5541676389363841788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A131830 n - A132073 n

end

end A128715.P5541676389363841788

namespace A128715

/-- `2*A131830(n)-A132073(n)` -/
def P5541676389363841788.Spec : Prop :=
  ∀ n, P5541676389363841788.a n = A128715 n

end A128715

/-! ## A128715.P1758578079023793235

`A132749(n)+Δ[A056943(n)]`
-/

namespace A128715.P1758578079023793235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056943 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132749 n + (f1 (n + 1) - f1 n)

end

end A128715.P1758578079023793235

namespace A128715

/-- `A132749(n)+Δ[A056943(n)]` -/
def P1758578079023793235.Spec : Prop :=
  ∀ n, P1758578079023793235.a n = A128715 n

end A128715

/-! ## A128715.P893487934215499276

`A135227(n)+Δ[A193739(n)]`
-/

namespace A128715.P893487934215499276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193739 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135227 n + (f1 (n + 1) - f1 n)

end

end A128715.P893487934215499276

namespace A128715

/-- `A135227(n)+Δ[A193739(n)]` -/
def P893487934215499276.Spec : Prop :=
  ∀ n, P893487934215499276.a n = A128715 n

end A128715

/-! ## A128715.P14081513753934806851

`A131830(n)-A001221(A103444(n))`
-/

namespace A128715.P14081513753934806851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131830 n - A001221 (A103444 n).toNat

end

end A128715.P14081513753934806851

namespace A128715

/-- `A131830(n)-A001221(A103444(n))` -/
def P14081513753934806851.Spec : Prop :=
  ∀ n, P14081513753934806851.a n = A128715 n

end A128715

/-!
# A128716: Triangle where the n-th row, of n terms in order, contains consecutive multiples of n. The smallest term of row n is the smallest integer greater than or equal to the largest term of row (n-1), for n >= 2.

The programs for A128716, there is no canonical definition to state claims against.
-/

/-! ## A128716.P7031573263070635613

`∑[A010054(n)]*A132919(A187829(n+1))`
-/

namespace A128716.P7031573263070635613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A132919 (A187829 (n + 1)).toNat

end

end A128716.P7031573263070635613

/-! ## A128716.P868970325538338578

`A002024(n+1)*A132919(A187829(n+1))`
-/

namespace A128716.P868970325538338578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (n + 1) * A132919 (A187829 (n + 1)).toNat

end

end A128716.P868970325538338578

/-! ## A128716.P3085533513430055927

`∑[A010054(A132945(n))]*A132919(n+1)`
-/

namespace A128716.P3085533513430055927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (A132945 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A132919 (n + 1)

end

end A128716.P3085533513430055927

/-!
# A128717: Primes that yield another prime if one adds either the sum of its digits or the product of its digits.

The programs for A128717, the canonical program `A128717.P661086661280849448` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128717 has offset 1).

The definition of A128717 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1317 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A128717.P661086661280849448

`∩[A048519(n+1), A157677(n+1)]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A128717

/-- `∩[A048519(n+1), A157677(n+1)]` -/
def P661086661280849448.Spec : Prop :=
  ∀ n, (P661086661280849448.a n : ℤ) = A128717 (n + 1)

theorem P661086661280849448.correct : P661086661280849448.Spec := by
  intro n
  simp only [A128717, Nat.add_sub_cancel]

end A128717

/-! ## A128717.P4936313549200241914

`∩[A048519(n+1), A157676(n+1)]`
-/

namespace A128717.P4936313549200241914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048519 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157676 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A128717.P4936313549200241914

namespace A128717

/-- `∩[A048519(n+1), A157676(n+1)]` -/
def P4936313549200241914.Spec : Prop :=
  ∀ n, (P4936313549200241914.a n : ℤ) = A128717 (n + 1)

end A128717

/-! ## A128717.P16642753172009787398

`∩[A047791(n+1), A157677(n+1)]`
-/

namespace A128717.P16642753172009787398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047791 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157677 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A128717.P16642753172009787398

namespace A128717

/-- `∩[A047791(n+1), A157677(n+1)]` -/
def P16642753172009787398.Spec : Prop :=
  ∀ n, (P16642753172009787398.a n : ℤ) = A128717 (n + 1)

end A128717

/-! ## A128717.P12518260853617133184

`p?[∩[A047791(n+1), A157676(n+1)]]`
-/

namespace A128717.P12518260853617133184
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047791 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157676 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∧ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A128717.P12518260853617133184

namespace A128717

/-- `p?[∩[A047791(n+1), A157676(n+1)]]` -/
def P12518260853617133184.Spec : Prop :=
  ∀ n, (P12518260853617133184.a n : ℤ) = A128717 (n + 1)

end A128717

/-!
# A128718: Triangle read by rows: T(n,k) is the number of skew Dyck paths of semilength n and having k UU's (doublerises) (n >= 1; 0 <= k <= n-1).

The programs for A128718, there is no canonical definition to state claims against.
-/

/-! ## A128718.P9943093604375037420

`A126182(C(row(n)+1, 2)+row(n)-col(n))`
-/

namespace A128718.P9943093604375037420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126182 ((Nat.choose (SequenceMachineLib.triRow n + 1) 2 : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))).toNat

end

end A128718.P9943093604375037420

/-! ## A128718.P17647250327297312478

`A126182(∑[char[∑[n]]]²-(n+1))`
-/

namespace A128718.P17647250327297312478
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126182 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - (n + 1))

end

end A128718.P17647250327297312478

/-!
# A128720: Number of paths in the first quadrant from (0,0) to (n,0) using steps U=(1,1), D=(1,-1), h=(1,0) and H=(2,0).

The programs for A128720, the canonical program `A128720.P1326323745115499619` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128720 has offset 0).

The definition of A128720 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 141 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A128720.P3565980092174226422

`A059345(n)-A106050(n+1)`
-/

namespace A128720.P3565980092174226422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059345 n - A106050 (n + 1)

end

end A128720.P3565980092174226422

namespace A128720

/-- `A059345(n)-A106050(n+1)` -/
def P3565980092174226422.Spec : Prop :=
  ∀ n, P3565980092174226422.a n = A128720 n

end A128720

/-! ## A128720.P1326323745115499619

`A132276(∑[n])`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A128720

/-- `A132276(∑[n])` -/
def P1326323745115499619.Spec : Prop :=
  ∀ n, P1326323745115499619.a n = A128720 n

theorem P1326323745115499619.correct : P1326323745115499619.Spec := by
  intro n
  simp only [A128720]

end A128720

/-! ## A128720.P11049583885172849698

`A059397(∑[n]+n)`
-/

namespace A128720.P11049583885172849698
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059397 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A128720.P11049583885172849698

namespace A128720

/-- `A059397(∑[n]+n)` -/
def P11049583885172849698.Spec : Prop :=
  ∀ n, P11049583885172849698.a n = A128720 n

end A128720

/-! ## A128720.P15348115890384327857

`A102004(A025699(n))`
-/

namespace A128720.P15348115890384327857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102004 (A025699 n).toNat

end

end A128720.P15348115890384327857

namespace A128720

/-- `A102004(A025699(n))` -/
def P15348115890384327857.Spec : Prop :=
  ∀ n, P15348115890384327857.a n = A128720 n

end A128720

/-! ## A128720.P13148512922043927932

`A128719(A022856(n+2))`
-/

namespace A128720.P13148512922043927932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128719 (A022856 (n + 2)).toNat

end

end A128720.P13148512922043927932

namespace A128720

/-- `A128719(A022856(n+2))` -/
def P13148512922043927932.Spec : Prop :=
  ∀ n, P13148512922043927932.a n = A128720 n

end A128720

/-!
# A128721: Number of UUU's in all skew Dyck paths of semilength n.

The programs for A128721, there is no canonical definition to state claims against.
-/

/-! ## A128721.P1949933585153165636

`A128743(n)-A128752(n)`
-/

namespace A128721.P1949933585153165636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128743 n - A128752 n

end

end A128721.P1949933585153165636

/-! ## A128721.P2351484142264528994

`A128740(n)+∑[A128740(n)]-A128752(n)`
-/

namespace A128721.P2351484142264528994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128740 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128740 n + (∑ j ∈ Finset.range (n + 1), f1 j - A128752 n)

end

end A128721.P2351484142264528994

/-! ## A128721.P10275751920269475373

`A128740(n)+A128726(n+1)-A128752(n)`
-/

namespace A128721.P10275751920269475373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128740 n + A128726 (n + 1) - A128752 n

end

end A128721.P10275751920269475373

/-! ## A128721.P13799710911875136867

`A128743(n)+A128752(n)*A153881(n+1)`
-/

namespace A128721.P13799710911875136867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128743 n + A128752 n * A153881 (n + 1)

end

end A128721.P13799710911875136867

/-! ## A128721.P13587905851494668178

`A128726(n+1)+Δ[A128726(n)]-A128752(n)`
-/

namespace A128721.P13587905851494668178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128726 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128726 (n + 1) + (f1 (n + 1) - f1 n) - A128752 n

end

end A128721.P13587905851494668178

/-!
# A128722: Triangle read by rows: T(n,k) is the number of skew Dyck paths of semilength n and having k hills (i.e., peaks at level 1) (0 <= k <= n).

The programs for A128722, there is no canonical definition to state claims against.
-/

/-! ## A128722.P19163475129694181

`A244361(A134380(n+1))-A117707(A025581(n))`
-/

namespace A128722.P19163475129694181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244361 (A134380 (n + 1)).toNat - A117707 (A025581 n).toNat

end

end A128722.P19163475129694181

/-!
# A128723: Number of skew Dyck paths of semilength n having no peaks at level 1.

The programs for A128723, the canonical program `A128723.P2028417152259010325` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128723 has offset 0).

The definition of A128723 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 149 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A128723.P4879921785054378501

`(2-C(n, n²))*A117641(n)`
-/

namespace A128723.P4879921785054378501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - (Nat.choose n (n ^ 2) : ℤ)) * A117641 n

end

end A128723.P4879921785054378501

namespace A128723

/-- `(2-C(n, n²))*A117641(n)` -/
def P4879921785054378501.Spec : Prop :=
  ∀ n, P4879921785054378501.a n = A128723 n

end A128723

/-! ## A128723.P2028417152259010325

`A040000(n)*A117641(n)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A128723

/-- `A040000(n)*A117641(n)` -/
def P2028417152259010325.Spec : Prop :=
  ∀ n, P2028417152259010325.a n = A128723 n

theorem P2028417152259010325.correct : P2028417152259010325.Spec := by
  intro n
  simp only [A128723]

end A128723

/-! ## A128723.P10528217075076015195

`A036453(1+n)*A117641(n)`
-/

namespace A128723.P10528217075076015195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036453 (1 + n) * A117641 n

end

end A128723.P10528217075076015195

namespace A128723

/-- `A036453(1+n)*A117641(n)` -/
def P10528217075076015195.Spec : Prop :=
  ∀ n, P10528217075076015195.a n = A128723 n

end A128723

/-! ## A128723.P4488962596206510995

`A104435(1+n)*A117641(n)`
-/

namespace A128723.P4488962596206510995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104435 (1 + n) * A117641 n

end

end A128723.P4488962596206510995

namespace A128723

/-- `A104435(1+n)*A117641(n)` -/
def P4488962596206510995.Spec : Prop :=
  ∀ n, P4488962596206510995.a n = A128723 n

end A128723

/-! ## A128723.P1413986311237255075

`2*A117641(n)-A000007(n)`
-/

namespace A128723.P1413986311237255075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A117641 n - A000007 n

end

end A128723.P1413986311237255075

namespace A128723

/-- `2*A117641(n)-A000007(n)` -/
def P1413986311237255075.Spec : Prop :=
  ∀ n, P1413986311237255075.a n = A128723 n

end A128723

/-! ## A128723.P13750372594558064252

`A117641(n)*A127750(2*n)`
-/

namespace A128723.P13750372594558064252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117641 n * A127750 (2 * n)

end

end A128723.P13750372594558064252

namespace A128723

/-- `A117641(n)*A127750(2*n)` -/
def P13750372594558064252.Spec : Prop :=
  ∀ n, P13750372594558064252.a n = A128723 n

end A128723

/-! ## A128723.P14120509651139449643

`A036452(2*n+1)*A117641(n)`
-/

namespace A128723.P14120509651139449643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036452 (2 * n + 1) * A117641 n

end

end A128723.P14120509651139449643

namespace A128723

/-- `A036452(2*n+1)*A117641(n)` -/
def P14120509651139449643.Spec : Prop :=
  ∀ n, P14120509651139449643.a n = A128723 n

end A128723

/-! ## A128723.P2232898880479565914

`A020639(A001316(n))*A117641(n)`
-/

namespace A128723.P2232898880479565914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A001316 n).toNat * A117641 n

end

end A128723.P2232898880479565914

namespace A128723

/-- `A020639(A001316(n))*A117641(n)` -/
def P2232898880479565914.Spec : Prop :=
  ∀ n, P2232898880479565914.a n = A128723 n

end A128723

/-! ## A128723.P15796873623409173497

`A020639(A008574(n))*A117641(n)`
-/

namespace A128723.P15796873623409173497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A008574 n).toNat * A117641 n

end

end A128723.P15796873623409173497

namespace A128723

/-- `A020639(A008574(n))*A117641(n)` -/
def P15796873623409173497.Spec : Prop :=
  ∀ n, P15796873623409173497.a n = A128723 n

end A128723

/-! ## A128723.P2525560675522015062

`A020639(A092346(n))*A117641(n)`
-/

namespace A128723.P2525560675522015062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A092346 n).toNat * A117641 n

end

end A128723.P2525560675522015062

namespace A128723

/-- `A020639(A092346(n))*A117641(n)` -/
def P2525560675522015062.Spec : Prop :=
  ∀ n, P2525560675522015062.a n = A128723 n

end A128723

/-! ## A128723.P3566769988970261209

`A020639(A137688(n))*A117641(n)`
-/

namespace A128723.P3566769988970261209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A137688 n).toNat * A117641 n

end

end A128723.P3566769988970261209

namespace A128723

/-- `A020639(A137688(n))*A117641(n)` -/
def P3566769988970261209.Spec : Prop :=
  ∀ n, P3566769988970261209.a n = A128723 n

end A128723

/-! ## A128723.P7166896504738451410

`A020639(A000010(n+1))*A117641(n)`
-/

namespace A128723.P7166896504738451410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A000010 (n + 1)).toNat * A117641 n

end

end A128723.P7166896504738451410

namespace A128723

/-- `A020639(A000010(n+1))*A117641(n)` -/
def P7166896504738451410.Spec : Prop :=
  ∀ n, P7166896504738451410.a n = A128723 n

end A128723

/-! ## A128723.P15331345962235042909

`A117641(n)*A292563(A292563(n)-1)`
-/

namespace A128723.P15331345962235042909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117641 n * A292563 (A292563 n - 1).toNat

end

end A128723.P15331345962235042909

namespace A128723

/-- `A117641(n)*A292563(A292563(n)-1)` -/
def P15331345962235042909.Spec : Prop :=
  ∀ n, P15331345962235042909.a n = A128723 n

end A128723

/-! ## A128723.P2930676404558477780

`A068875(n)/A000108(n)*A117641(n)`
-/

namespace A128723.P2930676404558477780
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A068875 n : ℚ) / (A000108 n : ℚ) * (A117641 n : ℚ)

end

end A128723.P2930676404558477780

namespace A128723

/-- `A068875(n)/A000108(n)*A117641(n)` -/
def P2930676404558477780.Spec : Prop :=
  ∀ n, P2930676404558477780.a n = (A128723 n : ℚ)

end A128723

/-! ## A128723.P11414577296228417606

`A117641(n)+A117641(n)%A002212(n)`
-/

namespace A128723.P11414577296228417606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117641 n + Int.tmod (A117641 n) (A002212 n)

end

end A128723.P11414577296228417606

namespace A128723

/-- `A117641(n)+A117641(n)%A002212(n)` -/
def P11414577296228417606.Spec : Prop :=
  ∀ n, P11414577296228417606.a n = A128723 n

end A128723

/-!
# A128725: Number of skew Dyck paths of semilength n having no LL's.

The programs for A128725, there is no canonical definition to state claims against.
-/

/-! ## A128725.P8429403411232547951

`A128724(A022856(n+2))`
-/

namespace A128725.P8429403411232547951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128724 (A022856 (n + 2)).toNat

end

end A128725.P8429403411232547951

/-!
# A128726: Number of LL's in all skew Dyck paths of semilength n.

The programs for A128726, the canonical program `A128726.P11224650859370575509` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128726 has offset 0).

The definition of A128726 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 147 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A128726.P11224650859370575509

`∑[A128740(abs(1-n))]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A128726

/-- `∑[A128740(abs(1-n))]` -/
def P11224650859370575509.Spec : Prop :=
  ∀ n, P11224650859370575509.a n = A128726 n

theorem P11224650859370575509.correct : P11224650859370575509.Spec := by
  intro n
  simp only [A128726]

end A128726

/-! ## A128726.P11741291844977871636

`A128740(n-1)+a(n-1)` with `a(0)=0`
-/

namespace A128726.P11741291844977871636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A128740 (n - 1) + a (n - 1)

end

end A128726.P11741291844977871636

namespace A128726

/-- `A128740(n-1)+a(n-1)` -/
def P11741291844977871636.Spec : Prop :=
  ∀ n, P11741291844977871636.a n = A128726 n

end A128726

/-! ## A128726.P17600417111697091522

`A128732(n)-A128730(n)`
-/

namespace A128726.P17600417111697091522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128732 n - A128730 n

end

end A128726.P17600417111697091522

namespace A128726

/-- `A128732(n)-A128730(n)` -/
def P17600417111697091522.Spec : Prop :=
  ∀ n, P17600417111697091522.a n = A128726 n

/-- Found by the tactic `unfold_references`. -/
theorem P17600417111697091522.correct : P17600417111697091522.Spec := by
  intro n
  simp only [A128726, Nat.add_sub_cancel, A128726.P17600417111697091522.a, A128726.P11224650859370575509.f1, A128726.P11224650859370575509.a, A128730, A128730.P15181812768634604467.a, A128732, A128732.P11834199392977418506.a, A128740, A128740.P6318519541313980381.a, A085362, A085362.P5421159430058564435.a, A126568, A126568.P6461263699830526418.a, A128734, A128734.P4148169688179482597.a, A128714, A128714.P13217542877390641147.f1, A128714.P13217542877390641147.a, A262664, A262664.P13727299382595381877.a, A303952, A303952.P9236870532199443884.f1, A303952.P9236870532199443884.a, A014300, A014300.P6272885527061733046.a, A033321, A033321.P18077803018006367237.f1, A033321.P18077803018006367237.a, A138415, A138415.P3566733532317934836.f1, A138415.P3566733532317934836.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128726

/-! ## A128726.P16739482121738268467

`A128734(n)-A128737(n)`
-/

namespace A128726.P16739482121738268467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128734 n - A128737 n

end

end A128726.P16739482121738268467

namespace A128726

/-- `A128734(n)-A128737(n)` -/
def P16739482121738268467.Spec : Prop :=
  ∀ n, P16739482121738268467.a n = A128726 n

/-- Found by the tactic `unfold_references`. -/
theorem P16739482121738268467.correct : P16739482121738268467.Spec := by
  intro n
  simp only [A128726, Nat.add_sub_cancel, A128726.P16739482121738268467.a, A128726.P11224650859370575509.f1, A128726.P11224650859370575509.a, A128734, A128734.P4148169688179482597.a, A128737, A128737.P6720251311095807254.a, A128740, A128740.P6318519541313980381.a, A128714, A128714.P13217542877390641147.f1, A128714.P13217542877390641147.a, A128730, A128730.P15181812768634604467.a, A128732, A128732.P11834199392977418506.a, A033321, A033321.P18077803018006367237.f1, A033321.P18077803018006367237.a, A085362, A085362.P5421159430058564435.a, A126568, A126568.P6461263699830526418.a, A091965, A091965.P4866092518920412310.a, A262664, A262664.P13727299382595381877.a, A303952, A303952.P9236870532199443884.f1, A303952.P9236870532199443884.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128726

/-! ## A128726.P2619211030919951166

`A128732(n)%A128730(A233583(n+1))`
-/

namespace A128726.P2619211030919951166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A128732 n) (A128730 (A233583 (n + 1)).toNat)

end

end A128726.P2619211030919951166

namespace A128726

/-- `A128732(n)%A128730(A233583(n+1))` -/
def P2619211030919951166.Spec : Prop :=
  ∀ n, P2619211030919951166.a n = A128726 n

end A128726

/-! ## A128726.P2946739386349509245

`A128714(n)+A128734(n)-A128730(n)`
-/

namespace A128726.P2946739386349509245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128714 n + (A128734 n - A128730 n)

end

end A128726.P2946739386349509245

namespace A128726

/-- `A128714(n)+A128734(n)-A128730(n)` -/
def P2946739386349509245.Spec : Prop :=
  ∀ n, P2946739386349509245.a n = A128726 n

/-- Found by the tactic `unfold_references`. -/
theorem P2946739386349509245.correct : P2946739386349509245.Spec := by
  intro n
  simp only [A128726, Nat.add_sub_cancel, A128726.P2946739386349509245.a, A128726.P11224650859370575509.f1, A128726.P11224650859370575509.a, A128714, A128714.P13217542877390641147.f1, A128714.P13217542877390641147.a, A128730, A128730.P15181812768634604467.a, A128734, A128734.P4148169688179482597.a, A128740, A128740.P6318519541313980381.a, A033321, A033321.P18077803018006367237.f1, A033321.P18077803018006367237.a, A128732, A128732.P11834199392977418506.a, A085362, A085362.P5421159430058564435.a, A091965, A091965.P4866092518920412310.a, A126568, A126568.P6461263699830526418.a, A262664, A262664.P13727299382595381877.a, A303952, A303952.P9236870532199443884.f1, A303952.P9236870532199443884.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128726

/-! ## A128726.P8256400386401743239

`∑[A128740(n)]-A128740(n)`
-/

namespace A128726.P8256400386401743239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128740 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A128740 n

end

end A128726.P8256400386401743239

namespace A128726

/-- `∑[A128740(n)]-A128740(n)` -/
def P8256400386401743239.Spec : Prop :=
  ∀ n, P8256400386401743239.a n = A128726 n

end A128726

/-! ## A128726.P7132539272592156638

`A085362(n)-(A128730(n)+A126568(n))`
-/

namespace A128726.P7132539272592156638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085362 n - (A128730 n + A126568 n)

end

end A128726.P7132539272592156638

namespace A128726

/-- `A085362(n)-(A128730(n)+A126568(n))` -/
def P7132539272592156638.Spec : Prop :=
  ∀ n, P7132539272592156638.a n = A128726 n

/-- Found by the tactic `unfold_references`. -/
theorem P7132539272592156638.correct : P7132539272592156638.Spec := by
  intro n
  simp only [A128726, Nat.add_sub_cancel, A128726.P7132539272592156638.a, A128726.P11224650859370575509.f1, A128726.P11224650859370575509.a, A085362, A085362.P5421159430058564435.a, A126568, A126568.P6461263699830526418.a, A128730, A128730.P15181812768634604467.a, A128740, A128740.P6318519541313980381.a, A128732, A128732.P11834199392977418506.a, A128734, A128734.P4148169688179482597.a, A262664, A262664.P13727299382595381877.a, A303952, A303952.P9236870532199443884.f1, A303952.P9236870532199443884.a, A014300, A014300.P6272885527061733046.a, A128714, A128714.P13217542877390641147.f1, A128714.P13217542877390641147.a, A138415, A138415.P3566733532317934836.f1, A138415.P3566733532317934836.a, A033321, A033321.P18077803018006367237.f1, A033321.P18077803018006367237.a, A333564, A333564.P18087434835058333693.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128726

/-! ## A128726.P14980036236792529081

`A128740(n)-(A128734(n)+A128730(n))`
-/

namespace A128726.P14980036236792529081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128740 n - (A128734 n + A128730 n)

end

end A128726.P14980036236792529081

namespace A128726

/-- `A128740(n)-(A128734(n)+A128730(n))` -/
def P14980036236792529081.Spec : Prop :=
  ∀ n, P14980036236792529081.a n = A128726 n

/-- Found by the tactic `unfold_references`. -/
theorem P14980036236792529081.correct : P14980036236792529081.Spec := by
  intro n
  simp only [A128726, Nat.add_sub_cancel, A128726.P14980036236792529081.a, A128726.P11224650859370575509.f1, A128726.P11224650859370575509.a, A128730, A128730.P15181812768634604467.a, A128734, A128734.P4148169688179482597.a, A128740, A128740.P6318519541313980381.a, A128714, A128714.P13217542877390641147.f1, A128714.P13217542877390641147.a, A128732, A128732.P11834199392977418506.a, A033321, A033321.P18077803018006367237.f1, A033321.P18077803018006367237.a, A085362, A085362.P5421159430058564435.a, A126568, A126568.P6461263699830526418.a, A091965, A091965.P4866092518920412310.a, A262664, A262664.P13727299382595381877.a, A303952, A303952.P9236870532199443884.f1, A303952.P9236870532199443884.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128726

/-!
# A128727: Triangle read by rows: T(n,k) is the number of skew Dyck paths of semilength n having k DDU and LDU's.

The programs for A128727, there is no canonical definition to state claims against.
-/

/-! ## A128727.P12709172080757084839

`∏{e}[ceil(2^(n-1)), A126177(#)]`
-/

namespace A128727.P12709172080757084839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A126177 (Nat.factorization (f1 n).natAbs p)

end

end A128727.P12709172080757084839

/-!
# A128729: Number of skew Dyck paths of semilength n with no UDL's.

The programs for A128729, there is no canonical definition to state claims against.
-/

/-! ## A128729.P420831243720201579

`A128728(∑[ceil(n/3)]+floor(n/3))`
-/

namespace A128729.P420831243720201579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 3⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128728 (∑ j ∈ Finset.range (n + 1), f1 j + ⌊(n : ℚ) / 3⌋).toNat

end

end A128729.P420831243720201579

/-! ## A128729.P16444837078060059596

`A274484(n^A373696(n))`
-/

namespace A128729.P16444837078060059596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274484 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A373696 n : ℤ))).toNat

end

end A128729.P16444837078060059596

/-! ## A128729.P17426626331613152258

`A367467(A148941(n))`
-/

namespace A128729.P17426626331613152258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367467 (A148941 n).toNat

end

end A128729.P17426626331613152258

/-!
# A128730: Number of UDL's in all skew Dyck paths of semilength n.

The programs for A128730, the canonical program `A128730.P15181812768634604467` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128730 has offset 0).

The definition of A128730 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 147 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A128730.P375659679256365080

`A128737(n)+A128714(n)`
-/

namespace A128730.P375659679256365080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128737 n + A128714 n

end

end A128730.P375659679256365080

namespace A128730

/-- `A128737(n)+A128714(n)` -/
def P375659679256365080.Spec : Prop :=
  ∀ n, P375659679256365080.a n = A128730 n

/-- Found by the tactic `unfold_references`. -/
theorem P375659679256365080.correct : P375659679256365080.Spec := by
  intro n
  simp only [A128730, Nat.add_sub_cancel, A128730.P375659679256365080.a, A128730.P15181812768634604467.a, A128714, A128714.P13217542877390641147.f1, A128714.P13217542877390641147.a, A128726, A128726.P11224650859370575509.f1, A128726.P11224650859370575509.a, A128732, A128732.P11834199392977418506.a, A128737, A128737.P6720251311095807254.a, A033321, A033321.P18077803018006367237.f1, A033321.P18077803018006367237.a, A085362, A085362.P5421159430058564435.a, A126568, A126568.P6461263699830526418.a, A128740, A128740.P6318519541313980381.a, A091965, A091965.P4866092518920412310.a, A128734, A128734.P4148169688179482597.a, A262664, A262664.P13727299382595381877.a, A303952, A303952.P9236870532199443884.f1, A303952.P9236870532199443884.a, A014300, A014300.P6272885527061733046.a, A138415, A138415.P3566733532317934836.f1, A138415.P3566733532317934836.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128730

/-! ## A128730.P15181812768634604467

`A128732(n)-A128726(n)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A128730

/-- `A128732(n)-A128726(n)` -/
def P15181812768634604467.Spec : Prop :=
  ∀ n, P15181812768634604467.a n = A128730 n

theorem P15181812768634604467.correct : P15181812768634604467.Spec := by
  intro n
  simp only [A128730]

end A128730

/-! ## A128730.P11786674434427398847

`A128726(n)+A138415(n)-A057427(n)`
-/

namespace A128730.P11786674434427398847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128726 n + (A138415 n - A057427 n)

end

end A128730.P11786674434427398847

namespace A128730

/-- `A128726(n)+A138415(n)-A057427(n)` -/
def P11786674434427398847.Spec : Prop :=
  ∀ n, P11786674434427398847.a n = A128730 n

end A128730

/-! ## A128730.P12096933290965993595

`A128714(n)+A128734(n)-A128726(n)`
-/

namespace A128730.P12096933290965993595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128714 n + (A128734 n - A128726 n)

end

end A128730.P12096933290965993595

namespace A128730

/-- `A128714(n)+A128734(n)-A128726(n)` -/
def P12096933290965993595.Spec : Prop :=
  ∀ n, P12096933290965993595.a n = A128730 n

/-- Found by the tactic `unfold_references`. -/
theorem P12096933290965993595.correct : P12096933290965993595.Spec := by
  intro n
  simp only [A128730, Nat.add_sub_cancel, A128730.P12096933290965993595.a, A128730.P15181812768634604467.a, A128714, A128714.P13217542877390641147.f1, A128714.P13217542877390641147.a, A128726, A128726.P11224650859370575509.f1, A128726.P11224650859370575509.a, A128732, A128732.P11834199392977418506.a, A128734, A128734.P4148169688179482597.a, A033321, A033321.P18077803018006367237.f1, A033321.P18077803018006367237.a, A085362, A085362.P5421159430058564435.a, A126568, A126568.P6461263699830526418.a, A128740, A128740.P6318519541313980381.a, A091965, A091965.P4866092518920412310.a, A262664, A262664.P13727299382595381877.a, A303952, A303952.P9236870532199443884.f1, A303952.P9236870532199443884.a, A014300, A014300.P6272885527061733046.a, A138415, A138415.P3566733532317934836.f1, A138415.P3566733532317934836.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128730

/-! ## A128730.P54675616680276397

`A085362(n)-(A128726(n)+A126568(n))`
-/

namespace A128730.P54675616680276397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085362 n - (A128726 n + A126568 n)

end

end A128730.P54675616680276397

namespace A128730

/-- `A085362(n)-(A128726(n)+A126568(n))` -/
def P54675616680276397.Spec : Prop :=
  ∀ n, P54675616680276397.a n = A128730 n

/-- Found by the tactic `unfold_references`. -/
theorem P54675616680276397.correct : P54675616680276397.Spec := by
  intro n
  simp only [A128730, Nat.add_sub_cancel, A128730.P54675616680276397.a, A128730.P15181812768634604467.a, A085362, A085362.P5421159430058564435.a, A126568, A126568.P6461263699830526418.a, A128726, A128726.P11224650859370575509.f1, A128726.P11224650859370575509.a, A128732, A128732.P11834199392977418506.a, A128740, A128740.P6318519541313980381.a, A262664, A262664.P13727299382595381877.a, A303952, A303952.P9236870532199443884.f1, A303952.P9236870532199443884.a, A014300, A014300.P6272885527061733046.a, A128734, A128734.P4148169688179482597.a, A138415, A138415.P3566733532317934836.f1, A138415.P3566733532317934836.a, A033321, A033321.P18077803018006367237.f1, A033321.P18077803018006367237.a, A128714, A128714.P13217542877390641147.f1, A128714.P13217542877390641147.a, A333564, A333564.P18087434835058333693.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128730

/-! ## A128730.P2544149933209276026

`A128740(n)-(A128734(n)+A128726(n))`
-/

namespace A128730.P2544149933209276026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128740 n - (A128734 n + A128726 n)

end

end A128730.P2544149933209276026

namespace A128730

/-- `A128740(n)-(A128734(n)+A128726(n))` -/
def P2544149933209276026.Spec : Prop :=
  ∀ n, P2544149933209276026.a n = A128730 n

/-- Found by the tactic `unfold_references`. -/
theorem P2544149933209276026.correct : P2544149933209276026.Spec := by
  intro n
  simp only [A128730, Nat.add_sub_cancel, A128730.P2544149933209276026.a, A128730.P15181812768634604467.a, A128726, A128726.P11224650859370575509.f1, A128726.P11224650859370575509.a, A128732, A128732.P11834199392977418506.a, A128734, A128734.P4148169688179482597.a, A128740, A128740.P6318519541313980381.a, A085362, A085362.P5421159430058564435.a, A126568, A126568.P6461263699830526418.a, A128714, A128714.P13217542877390641147.f1, A128714.P13217542877390641147.a, A033321, A033321.P18077803018006367237.f1, A033321.P18077803018006367237.a, A262664, A262664.P13727299382595381877.a, A303952, A303952.P9236870532199443884.f1, A303952.P9236870532199443884.a, A014300, A014300.P6272885527061733046.a, A091965, A091965.P4866092518920412310.a, A138415, A138415.P3566733532317934836.f1, A138415.P3566733532317934836.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128730

/-!
# A128731: Triangle read by rows: T(n,k) is the number of skew Dyck paths of semilength n having k DL's (n>=0; 0<=k<=floor(n/2)).

The programs for A128731, there is no canonical definition to state claims against.
-/

/-! ## A128731.P3993970629360217637

`A119245(n)+A102683(A000108(n))`
-/

namespace A128731.P3993970629360217637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119245 n + A102683 (A000108 n).toNat

end

end A128731.P3993970629360217637

/-! ## A128731.P1293174423964295110

`A217096(A007051(n))+A119245(n)`
-/

namespace A128731.P1293174423964295110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217096 (A007051 n).toNat + A119245 n

end

end A128731.P1293174423964295110

/-! ## A128731.P11059076685118598540

`A235127(A005317(n))+A119245(n)`
-/

namespace A128731.P11059076685118598540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235127 (A005317 n).toNat + A119245 n

end

end A128731.P11059076685118598540

/-! ## A128731.P14930076095654540207

`A119245(n)+A119241(A174506(n))`
-/

namespace A128731.P14930076095654540207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119245 n + A119241 (A174506 n).toNat

end

end A128731.P14930076095654540207

/-! ## A128731.P15333737909976251371

`or(A059648(A119245(3*n+1)), A119245(n))`
-/

namespace A128731.P15333737909976251371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A059648 (A119245 (3 * n + 1)).toNat) (A119245 n)

end

end A128731.P15333737909976251371

/-!
# A128732: Number DL's in all skew Dyck paths of semilength n.

The programs for A128732, the canonical program `A128732.P11834199392977418506` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128732 has offset 0).

The definition of A128732 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 146 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A128732.P8667948385625953844

`A128734(n)+A128714(n)`
-/

namespace A128732.P8667948385625953844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128734 n + A128714 n

end

end A128732.P8667948385625953844

namespace A128732

/-- `A128734(n)+A128714(n)` -/
def P8667948385625953844.Spec : Prop :=
  ∀ n, P8667948385625953844.a n = A128732 n

/-- Found by the tactic `unfold_references`. -/
theorem P8667948385625953844.correct : P8667948385625953844.Spec := by
  intro n
  simp only [A128732, Nat.add_sub_cancel, A128732.P8667948385625953844.a, A128732.P11834199392977418506.a, A085362, A085362.P5421159430058564435.a, A126568, A126568.P6461263699830526418.a, A128714, A128714.P13217542877390641147.f1, A128714.P13217542877390641147.a, A128734, A128734.P4148169688179482597.a, A033321, A033321.P18077803018006367237.f1, A033321.P18077803018006367237.a, A262664, A262664.P13727299382595381877.a, A303952, A303952.P9236870532199443884.f1, A303952.P9236870532199443884.a, A014300, A014300.P6272885527061733046.a, A091965, A091965.P4866092518920412310.a, A138415, A138415.P3566733532317934836.f1, A138415.P3566733532317934836.a, A333564, A333564.P18087434835058333693.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128732

/-! ## A128732.P7271027022806764028

`A128730(n)+A128726(n)`
-/

namespace A128732.P7271027022806764028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128730 n + A128726 n

end

end A128732.P7271027022806764028

namespace A128732

/-- `A128730(n)+A128726(n)` -/
def P7271027022806764028.Spec : Prop :=
  ∀ n, P7271027022806764028.a n = A128732 n

/-- Found by the tactic `unfold_references`. -/
theorem P7271027022806764028.correct : P7271027022806764028.Spec := by
  intro n
  simp only [A128732, Nat.add_sub_cancel, A128732.P7271027022806764028.a, A128732.P11834199392977418506.a, A085362, A085362.P5421159430058564435.a, A126568, A126568.P6461263699830526418.a, A128726, A128726.P11224650859370575509.f1, A128726.P11224650859370575509.a, A128730, A128730.P15181812768634604467.a, A128740, A128740.P6318519541313980381.a, A262664, A262664.P13727299382595381877.a, A303952, A303952.P9236870532199443884.f1, A303952.P9236870532199443884.a, A014300, A014300.P6272885527061733046.a, A128734, A128734.P4148169688179482597.a, A138415, A138415.P3566733532317934836.f1, A138415.P3566733532317934836.a, A033321, A033321.P18077803018006367237.f1, A033321.P18077803018006367237.a, A128714, A128714.P13217542877390641147.f1, A128714.P13217542877390641147.a, A333564, A333564.P18087434835058333693.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128732

/-! ## A128732.P11313180874878487928

`A128734(n)+Δ[A033321(abs(1-n))]`
-/

namespace A128732.P11313180874878487928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033321 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128734 n + (f1 (n + 1) - f1 n)

end

end A128732.P11313180874878487928

namespace A128732

/-- `A128734(n)+Δ[A033321(abs(1-n))]` -/
def P11313180874878487928.Spec : Prop :=
  ∀ n, P11313180874878487928.a n = A128732 n

/-- Found by the tactic `unfold_references`. -/
theorem P11313180874878487928.correct : P11313180874878487928.Spec := by
  intro n
  simp only [A128732, Nat.add_sub_cancel, A128732.P11313180874878487928.f1, A128732.P11313180874878487928.a, A128732.P11834199392977418506.a, A033321, A033321.P18077803018006367237.f1, A033321.P18077803018006367237.a, A085362, A085362.P5421159430058564435.a, A126568, A126568.P6461263699830526418.a, A128734, A128734.P4148169688179482597.a, A091965, A091965.P4866092518920412310.a, A128714, A128714.P13217542877390641147.f1, A128714.P13217542877390641147.a, A262664, A262664.P13727299382595381877.a, A303952, A303952.P9236870532199443884.f1, A303952.P9236870532199443884.a, A014300, A014300.P6272885527061733046.a, A138415, A138415.P3566733532317934836.f1, A138415.P3566733532317934836.a, A333564, A333564.P18087434835058333693.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128732

/-! ## A128732.P3407057885027669243

`A002212(n)+A128734(n)-A033321(n)`
-/

namespace A128732.P3407057885027669243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002212 n + (A128734 n - A033321 n)

end

end A128732.P3407057885027669243

namespace A128732

/-- `A002212(n)+A128734(n)-A033321(n)` -/
def P3407057885027669243.Spec : Prop :=
  ∀ n, P3407057885027669243.a n = A128732 n

end A128732

/-! ## A128732.P2210871885770050594

`A128734(n)+A129167(A000007(n)+n)-A181768(n)`
-/

namespace A128732.P2210871885770050594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128734 n + (A129167 (A000007 n + (n : ℤ)).toNat - A181768 n)

end

end A128732.P2210871885770050594

namespace A128732

/-- `A128734(n)+A129167(A000007(n)+n)-A181768(n)` -/
def P2210871885770050594.Spec : Prop :=
  ∀ n, P2210871885770050594.a n = A128732 n

end A128732

/-! ## A128732.P7407994321402593650

`A128734(n)+(A002212(n)%A007317(n+1))%A033321(n)`
-/

namespace A128732.P7407994321402593650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128734 n + Int.tmod (Int.tmod (A002212 n) (A007317 (n + 1))) (A033321 n)

end

end A128732.P7407994321402593650

namespace A128732

/-- `A128734(n)+(A002212(n)%A007317(n+1))%A033321(n)` -/
def P7407994321402593650.Spec : Prop :=
  ∀ n, P7407994321402593650.a n = A128732 n

end A128732

/-! ## A128732.P11834199392977418506

`A085362(n)-A126568(n)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A128732

/-- `A085362(n)-A126568(n)` -/
def P11834199392977418506.Spec : Prop :=
  ∀ n, P11834199392977418506.a n = A128732 n

theorem P11834199392977418506.correct : P11834199392977418506.Spec := by
  intro n
  simp only [A128732]

end A128732

/-! ## A128732.P5389852642639261090

`A128740(n)-A128734(n)`
-/

namespace A128732.P5389852642639261090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128740 n - A128734 n

end

end A128732.P5389852642639261090

namespace A128732

/-- `A128740(n)-A128734(n)` -/
def P5389852642639261090.Spec : Prop :=
  ∀ n, P5389852642639261090.a n = A128732 n

/-- Found by the tactic `unfold_references`. -/
theorem P5389852642639261090.correct : P5389852642639261090.Spec := by
  intro n
  simp only [A128732, Nat.add_sub_cancel, A128732.P5389852642639261090.a, A128732.P11834199392977418506.a, A085362, A085362.P5421159430058564435.a, A126568, A126568.P6461263699830526418.a, A128734, A128734.P4148169688179482597.a, A128740, A128740.P6318519541313980381.a, A128714, A128714.P13217542877390641147.f1, A128714.P13217542877390641147.a, A262664, A262664.P13727299382595381877.a, A303952, A303952.P9236870532199443884.f1, A303952.P9236870532199443884.a, A014300, A014300.P6272885527061733046.a, A033321, A033321.P18077803018006367237.f1, A033321.P18077803018006367237.a, A138415, A138415.P3566733532317934836.f1, A138415.P3566733532317934836.a, A091965, A091965.P4866092518920412310.a, A333564, A333564.P18087434835058333693.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128732

/-! ## A128732.P13926582843243401978

`Δ[A128726(n)]-A128734(n)`
-/

namespace A128732.P13926582843243401978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128726 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A128734 n

end

end A128732.P13926582843243401978

namespace A128732

/-- `Δ[A128726(n)]-A128734(n)` -/
def P13926582843243401978.Spec : Prop :=
  ∀ n, P13926582843243401978.a n = A128732 n

end A128732

/-!
# A128734: Number of LD's in all skew Dyck paths of semilength n.

The programs for A128734, the canonical program `A128734.P4148169688179482597` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128734 has offset 0).

The definition of A128734 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 147 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A128734.P15881074890699479152

`A128737(n)+A128726(n)`
-/

namespace A128734.P15881074890699479152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128737 n + A128726 n

end

end A128734.P15881074890699479152

namespace A128734

/-- `A128737(n)+A128726(n)` -/
def P15881074890699479152.Spec : Prop :=
  ∀ n, P15881074890699479152.a n = A128734 n

/-- Found by the tactic `unfold_references`. -/
theorem P15881074890699479152.correct : P15881074890699479152.Spec := by
  intro n
  simp only [A128734, Nat.add_sub_cancel, A128734.P15881074890699479152.a, A128734.P4148169688179482597.a, A128714, A128714.P13217542877390641147.f1, A128714.P13217542877390641147.a, A128726, A128726.P11224650859370575509.f1, A128726.P11224650859370575509.a, A128732, A128732.P11834199392977418506.a, A128737, A128737.P6720251311095807254.a, A033321, A033321.P18077803018006367237.f1, A033321.P18077803018006367237.a, A085362, A085362.P5421159430058564435.a, A126568, A126568.P6461263699830526418.a, A128730, A128730.P15181812768634604467.a, A128740, A128740.P6318519541313980381.a, A091965, A091965.P4866092518920412310.a, A262664, A262664.P13727299382595381877.a, A303952, A303952.P9236870532199443884.f1, A303952.P9236870532199443884.a, A014300, A014300.P6272885527061733046.a, A138415, A138415.P3566733532317934836.f1, A138415.P3566733532317934836.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128734

/-! ## A128734.P4148169688179482597

`A128732(n)-A128714(n)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A128734

/-- `A128732(n)-A128714(n)` -/
def P4148169688179482597.Spec : Prop :=
  ∀ n, P4148169688179482597.a n = A128734 n

theorem P4148169688179482597.correct : P4148169688179482597.Spec := by
  intro n
  simp only [A128734]

end A128734

/-! ## A128734.P12981097000198727017

`A128732(n)-Δ[A033321(abs(1-n))]`
-/

namespace A128734.P12981097000198727017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033321 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128732 n - (f1 (n + 1) - f1 n)

end

end A128734.P12981097000198727017

namespace A128734

/-- `A128732(n)-Δ[A033321(abs(1-n))]` -/
def P12981097000198727017.Spec : Prop :=
  ∀ n, P12981097000198727017.a n = A128734 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P12981097000198727017.correct : P12981097000198727017.Spec := by
  sequence_tactic Tactics.offset_window_closers [A128734] [A128734.P12981097000198727017.f1, A128734.P12981097000198727017.a, A128734.P4148169688179482597.a] []

end A128734

/-! ## A128734.P15988698649066668867

`A033321(n)+A128732(n)-A002212(n)`
-/

namespace A128734.P15988698649066668867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033321 n + (A128732 n - A002212 n)

end

end A128734.P15988698649066668867

namespace A128734

/-- `A033321(n)+A128732(n)-A002212(n)` -/
def P15988698649066668867.Spec : Prop :=
  ∀ n, P15988698649066668867.a n = A128734 n

end A128734

/-! ## A128734.P13003141620713480023

`A128726(n)+A128730(n)-A128714(n)`
-/

namespace A128734.P13003141620713480023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128726 n + (A128730 n - A128714 n)

end

end A128734.P13003141620713480023

namespace A128734

/-- `A128726(n)+A128730(n)-A128714(n)` -/
def P13003141620713480023.Spec : Prop :=
  ∀ n, P13003141620713480023.a n = A128734 n

/-- Found by the tactic `unfold_references`. -/
theorem P13003141620713480023.correct : P13003141620713480023.Spec := by
  intro n
  simp only [A128734, Nat.add_sub_cancel, A128734.P13003141620713480023.a, A128734.P4148169688179482597.a, A128714, A128714.P13217542877390641147.f1, A128714.P13217542877390641147.a, A128726, A128726.P11224650859370575509.f1, A128726.P11224650859370575509.a, A128730, A128730.P15181812768634604467.a, A128732, A128732.P11834199392977418506.a, A033321, A033321.P18077803018006367237.f1, A033321.P18077803018006367237.a, A085362, A085362.P5421159430058564435.a, A126568, A126568.P6461263699830526418.a, A128740, A128740.P6318519541313980381.a, A091965, A091965.P4866092518920412310.a, A262664, A262664.P13727299382595381877.a, A303952, A303952.P9236870532199443884.f1, A303952.P9236870532199443884.a, A014300, A014300.P6272885527061733046.a, A138415, A138415.P3566733532317934836.f1, A138415.P3566733532317934836.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128734

/-! ## A128734.P12146712056502968909

`A128732(A028310(n))-(A002212(n)-A033321(n))`
-/

namespace A128734.P12146712056502968909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128732 (A028310 n).toNat - (A002212 n - A033321 n)

end

end A128734.P12146712056502968909

namespace A128734

/-- `A128732(A028310(n))-(A002212(n)-A033321(n))` -/
def P12146712056502968909.Spec : Prop :=
  ∀ n, P12146712056502968909.a n = A128734 n

end A128734

/-! ## A128734.P10415361713238159102

`A128732(n)-(A129167(A000007(n)+n)-A181768(n))`
-/

namespace A128734.P10415361713238159102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128732 n - (A129167 (A000007 n + (n : ℤ)).toNat - A181768 n)

end

end A128734.P10415361713238159102

namespace A128734

/-- `A128732(n)-(A129167(A000007(n)+n)-A181768(n))` -/
def P10415361713238159102.Spec : Prop :=
  ∀ n, P10415361713238159102.a n = A128734 n

end A128734

/-! ## A128734.P1213393192221846787

`A128740(n)-A128732(n)`
-/

namespace A128734.P1213393192221846787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128740 n - A128732 n

end

end A128734.P1213393192221846787

namespace A128734

/-- `A128740(n)-A128732(n)` -/
def P1213393192221846787.Spec : Prop :=
  ∀ n, P1213393192221846787.a n = A128734 n

/-- Found by the tactic `unfold_references`. -/
theorem P1213393192221846787.correct : P1213393192221846787.Spec := by
  intro n
  simp only [A128734, Nat.add_sub_cancel, A128734.P1213393192221846787.a, A128734.P4148169688179482597.a, A128714, A128714.P13217542877390641147.f1, A128714.P13217542877390641147.a, A128732, A128732.P11834199392977418506.a, A128740, A128740.P6318519541313980381.a, A033321, A033321.P18077803018006367237.f1, A033321.P18077803018006367237.a, A085362, A085362.P5421159430058564435.a, A126568, A126568.P6461263699830526418.a, A091965, A091965.P4866092518920412310.a, A262664, A262664.P13727299382595381877.a, A303952, A303952.P9236870532199443884.f1, A303952.P9236870532199443884.a, A014300, A014300.P6272885527061733046.a, A138415, A138415.P3566733532317934836.f1, A138415.P3566733532317934836.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128734

/-! ## A128734.P7132674077243060017

`Δ[A128726(n)]-A128732(n)`
-/

namespace A128734.P7132674077243060017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128726 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A128732 n

end

end A128734.P7132674077243060017

namespace A128734

/-- `Δ[A128726(n)]-A128732(n)` -/
def P7132674077243060017.Spec : Prop :=
  ∀ n, P7132674077243060017.a n = A128734 n

end A128734

/-! ## A128734.P5934140082578513165

`Δ[A128732(n)-A128730(n)]-A128732(n)`
-/

namespace A128734.P5934140082578513165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128732 n - A128730 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A128732 n

end

end A128734.P5934140082578513165

namespace A128734

/-- `Δ[A128732(n)-A128730(n)]-A128732(n)` -/
def P5934140082578513165.Spec : Prop :=
  ∀ n, P5934140082578513165.a n = A128734 n

end A128734

/-!
# A128735: Triangle read by rows: T(n,k) is the number of skew Dyck paths of semilength n and having k LDU's (n >= 0; 0 <= k <= floor((n-1)/3) for n >= 1).

The programs for A128735, there is no canonical definition to state claims against.
-/

/-! ## A128735.P15893437672362707456

`A109880(a(n-1)+4)` with `a(0)=1, a(1)=3, a(2)=10, a(3)=35, a(4)=1`
-/

namespace A128735.P15893437672362707456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 10, 35, 1] fun n a =>
  A109880 (a (n - 1) + 4).toNat

end

end A128735.P15893437672362707456

/-!
# A128736: Number of skew Dyck paths of semilength n and having no LDU's.

The programs for A128736, there is no canonical definition to state claims against.
-/

/-! ## A128736.P7016313181326092834

`A128735(∑[floor((n+1)/3)])`
-/

namespace A128736.P7016313181326092834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128735 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A128736.P7016313181326092834

/-! ## A128736.P197460006303699028

`A060384(A149929(n+1))`
-/

namespace A128736.P197460006303699028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060384 (A149929 (n + 1)).toNat

end

end A128736.P197460006303699028

/-! ## A128736.P3398205930308351826

`A076885(A045627(n+1))`
-/

namespace A128736.P3398205930308351826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076885 (A045627 (n + 1)).toNat

end

end A128736.P3398205930308351826

/-!
# A128737: Number of LDU's in all skew Dyck paths of semilength n.

The programs for A128737, the canonical program `A128737.P6720251311095807254` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128737 has offset 0).

The definition of A128737 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 147 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A128737.P6720251311095807254

`A128730(n)-A128714(n)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A128737

/-- `A128730(n)-A128714(n)` -/
def P6720251311095807254.Spec : Prop :=
  ∀ n, P6720251311095807254.a n = A128737 n

theorem P6720251311095807254.correct : P6720251311095807254.Spec := by
  intro n
  simp only [A128737]

end A128737

/-! ## A128737.P1581289446753094184

`A128734(n)-A128726(n)`
-/

namespace A128737.P1581289446753094184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128734 n - A128726 n

end

end A128737.P1581289446753094184

namespace A128737

/-- `A128734(n)-A128726(n)` -/
def P1581289446753094184.Spec : Prop :=
  ∀ n, P1581289446753094184.a n = A128737 n

/-- Found by the tactic `unfold_references`. -/
theorem P1581289446753094184.correct : P1581289446753094184.Spec := by
  intro n
  simp only [A128737, Nat.add_sub_cancel, A128737.P1581289446753094184.a, A128737.P6720251311095807254.a, A128714, A128714.P13217542877390641147.f1, A128714.P13217542877390641147.a, A128726, A128726.P11224650859370575509.f1, A128726.P11224650859370575509.a, A128730, A128730.P15181812768634604467.a, A128734, A128734.P4148169688179482597.a, A033321, A033321.P18077803018006367237.f1, A033321.P18077803018006367237.a, A128732, A128732.P11834199392977418506.a, A128740, A128740.P6318519541313980381.a, A085362, A085362.P5421159430058564435.a, A091965, A091965.P4866092518920412310.a, A126568, A126568.P6461263699830526418.a, A262664, A262664.P13727299382595381877.a, A303952, A303952.P9236870532199443884.f1, A303952.P9236870532199443884.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128737

/-! ## A128737.P5723997110443152715

`A128734(n)-∑[A128740(abs(1-n))]`
-/

namespace A128737.P5723997110443152715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128740 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128734 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A128737.P5723997110443152715

namespace A128737

/-- `A128734(n)-∑[A128740(abs(1-n))]` -/
def P5723997110443152715.Spec : Prop :=
  ∀ n, P5723997110443152715.a n = A128737 n

/-- Found by the tactic `unfold_references`. -/
theorem P5723997110443152715.correct : P5723997110443152715.Spec := by
  intro n
  simp only [A128737, Nat.add_sub_cancel, A128737.P5723997110443152715.f1, A128737.P5723997110443152715.a, A128737.P6720251311095807254.a, A128714, A128714.P13217542877390641147.f1, A128714.P13217542877390641147.a, A128730, A128730.P15181812768634604467.a, A128734, A128734.P4148169688179482597.a, A128740, A128740.P6318519541313980381.a, A033321, A033321.P18077803018006367237.f1, A033321.P18077803018006367237.a, A128726, A128726.P11224650859370575509.f1, A128726.P11224650859370575509.a, A128732, A128732.P11834199392977418506.a, A085362, A085362.P5421159430058564435.a, A091965, A091965.P4866092518920412310.a, A126568, A126568.P6461263699830526418.a, A262664, A262664.P13727299382595381877.a, A303952, A303952.P9236870532199443884.f1, A303952.P9236870532199443884.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128737

/-! ## A128737.P1038221720154794543

`A128730(n)-Δ[A033321(abs(1-n))]`
-/

namespace A128737.P1038221720154794543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033321 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128730 n - (f1 (n + 1) - f1 n)

end

end A128737.P1038221720154794543

namespace A128737

/-- `A128730(n)-Δ[A033321(abs(1-n))]` -/
def P1038221720154794543.Spec : Prop :=
  ∀ n, P1038221720154794543.a n = A128737 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P1038221720154794543.correct : P1038221720154794543.Spec := by
  sequence_tactic Tactics.offset_window_closers [A128737] [A128737.P1038221720154794543.f1, A128737.P1038221720154794543.a, A128737.P6720251311095807254.a] []

end A128737

/-! ## A128737.P4679357065781267600

`A128730(n+2)%A085362(n)`
-/

namespace A128737.P4679357065781267600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A128730 (n + 2)) (A085362 n)

end

end A128737.P4679357065781267600

namespace A128737

/-- `A128730(n+2)%A085362(n)` -/
def P4679357065781267600.Spec : Prop :=
  ∀ n, P4679357065781267600.a n = A128737 n

end A128737

/-!
# A128738: Triangle read by rows: T(n,k) is the number of skew Dyck paths of semilength n having k DD's (0 <= k <= n-1 for n >= 1).

The programs for A128738, there is no canonical definition to state claims against.
-/

/-! ## A128738.P14689782286832958706

`A127288(A080248(n))+A112367(n)`
-/

namespace A128738.P14689782286832958706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127288 (A080248 n).toNat + A112367 n

end

end A128738.P14689782286832958706

/-!
# A128739: Number of skew Dyck paths of semilength n having no DD's.

The programs for A128739, there is no canonical definition to state claims against.
-/

/-! ## A128739.P8392740490134268335

`A128738(C(n, 2)+1)`
-/

namespace A128739.P8392740490134268335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128738 (Nat.choose n 2 + 1)

end

end A128739.P8392740490134268335

/-! ## A128739.P15286161793577500549

`A159768(A032559(n+1))+A075206(n+1)`
-/

namespace A128739.P15286161793577500549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159768 (A032559 (n + 1)).toNat + A075206 (n + 1)

end

end A128739.P15286161793577500549

/-! ## A128739.P7835430912374025908

`A075206(n+1)+A159771(n+1)+A011734(A159712(n))`
-/

namespace A128739.P7835430912374025908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075206 (n + 1) + (A159771 (n + 1) + A011734 (A159712 n).toNat)

end

end A128739.P7835430912374025908

/-! ## A128739.P5601913192938050729

`A075206(n+1)+A159771(n+1)+A011734(A185544(n))`
-/

namespace A128739.P5601913192938050729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075206 (n + 1) + (A159771 (n + 1) + A011734 (A185544 n).toNat)

end

end A128739.P5601913192938050729

/-!
# A128740: Number of DD's in all skew Dyck paths of semilength n.

The programs for A128740, the canonical program `A128740.P6318519541313980381` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128740 has offset 0).

The definition of A128740 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 146 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A128740.P13398332364642357860

`Δ[A128726(n)]`
-/

namespace A128740.P13398332364642357860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128726 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A128740.P13398332364642357860

namespace A128740

/-- `Δ[A128726(n)]` -/
def P13398332364642357860.Spec : Prop :=
  ∀ n, P13398332364642357860.a n = A128740 n

end A128740

/-! ## A128740.P6318519541313980381

`A128734(n)+A128732(n)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A128740

/-- `A128734(n)+A128732(n)` -/
def P6318519541313980381.Spec : Prop :=
  ∀ n, P6318519541313980381.a n = A128740 n

theorem P6318519541313980381.correct : P6318519541313980381.Spec := by
  intro n
  simp only [A128740]

end A128740

/-! ## A128740.P206699851941171539

`Δ[A128732(n)-A128730(n)]`
-/

namespace A128740.P206699851941171539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128732 n - A128730 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A128740.P206699851941171539

namespace A128740

/-- `Δ[A128732(n)-A128730(n)]` -/
def P206699851941171539.Spec : Prop :=
  ∀ n, P206699851941171539.a n = A128740 n

end A128740

/-! ## A128740.P747895580882169230

`A128726(n+1)-A128726(n)`
-/

namespace A128740.P747895580882169230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128726 (n + 1) - A128726 n

end

end A128740.P747895580882169230

namespace A128740

/-- `A128726(n+1)-A128726(n)` -/
def P747895580882169230.Spec : Prop :=
  ∀ n, P747895580882169230.a n = A128740 n

end A128740

/-! ## A128740.P270067812773979140

`A128714(n)+2*A128734(n)`
-/

namespace A128740.P270067812773979140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128714 n + 2 * A128734 n

end

end A128740.P270067812773979140

namespace A128740

/-- `A128714(n)+2*A128734(n)` -/
def P270067812773979140.Spec : Prop :=
  ∀ n, P270067812773979140.a n = A128740 n

/-- Found by the tactic `unfold_references`. -/
theorem P270067812773979140.correct : P270067812773979140.Spec := by
  intro n
  simp only [A128740, Nat.add_sub_cancel, A128740.P270067812773979140.a, A128740.P6318519541313980381.a, A128714, A128714.P13217542877390641147.f1, A128714.P13217542877390641147.a, A128732, A128732.P11834199392977418506.a, A128734, A128734.P4148169688179482597.a, A033321, A033321.P18077803018006367237.f1, A033321.P18077803018006367237.a, A085362, A085362.P5421159430058564435.a, A126568, A126568.P6461263699830526418.a, A091965, A091965.P4866092518920412310.a, A262664, A262664.P13727299382595381877.a, A303952, A303952.P9236870532199443884.f1, A303952.P9236870532199443884.a, A014300, A014300.P6272885527061733046.a, A138415, A138415.P3566733532317934836.f1, A138415.P3566733532317934836.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128740

/-! ## A128740.P14818270297209899949

`2*A128732(n)-A128714(n)`
-/

namespace A128740.P14818270297209899949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A128732 n - A128714 n

end

end A128740.P14818270297209899949

namespace A128740

/-- `2*A128732(n)-A128714(n)` -/
def P14818270297209899949.Spec : Prop :=
  ∀ n, P14818270297209899949.a n = A128740 n

/-- Found by the tactic `unfold_references`. -/
theorem P14818270297209899949.correct : P14818270297209899949.Spec := by
  intro n
  simp only [A128740, Nat.add_sub_cancel, A128740.P14818270297209899949.a, A128740.P6318519541313980381.a, A128714, A128714.P13217542877390641147.f1, A128714.P13217542877390641147.a, A128732, A128732.P11834199392977418506.a, A128734, A128734.P4148169688179482597.a, A033321, A033321.P18077803018006367237.f1, A033321.P18077803018006367237.a, A085362, A085362.P5421159430058564435.a, A126568, A126568.P6461263699830526418.a, A091965, A091965.P4866092518920412310.a, A262664, A262664.P13727299382595381877.a, A303952, A303952.P9236870532199443884.f1, A303952.P9236870532199443884.a, A014300, A014300.P6272885527061733046.a, A138415, A138415.P3566733532317934836.f1, A138415.P3566733532317934836.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128740

/-! ## A128740.P14038302129943150923

`Δ[Δ[A128730(n)]]-A085362(n)`
-/

namespace A128740.P14038302129943150923
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128730 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A085362 n

end

end A128740.P14038302129943150923

namespace A128740

/-- `Δ[Δ[A128730(n)]]-A085362(n)` -/
def P14038302129943150923.Spec : Prop :=
  ∀ n, P14038302129943150923.a n = A128740 n

end A128740

/-!
# A128741: Triangle read by rows: T(n,k) is the number of skew Dyck paths of semilength n and having k returns to the x-axis (1 <= k <= n).

The programs for A128741, there is no canonical definition to state claims against.
-/

/-! ## A128741.P10226038405644238471

`A125005(A104684(n))+A092392(n)`
-/

namespace A128741.P10226038405644238471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125005 (A104684 n).toNat + A092392 n

end

end A128741.P10226038405644238471

/-! ## A128741.P4524291435795107837

`A173677(A082608(n+4))+A092392(n)`
-/

namespace A128741.P4524291435795107837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173677 (A082608 (n + 4)).toNat + A092392 n

end

end A128741.P4524291435795107837

/-!
# A128742: Number of compositions of n which avoid the pattern 112.

The programs for A128742, there is no canonical definition to state claims against.
-/

/-! ## A128742.P3211027043323032891

`A025465(A049606(n))+A002843(n)`
-/

namespace A128742.P3211027043323032891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025465 (A049606 n).toNat + A002843 n

end

end A128742.P3211027043323032891

/-! ## A128742.P1932926860893548781

`A326531(A250408(n+1))+A002843(n)`
-/

namespace A128742.P1932926860893548781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326531 (A250408 (n + 1)).toNat + A002843 n

end

end A128742.P1932926860893548781

/-! ## A128742.P9812659913409437192

`A277025(A185238(3*(n+1)))+A002843(n)`
-/

namespace A128742.P9812659913409437192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277025 (A185238 (3 * (n + 1))).toNat + A002843 n

end

end A128742.P9812659913409437192

/-! ## A128742.P6991203844702408729

`A293137(A293735(n))`
-/

namespace A128742.P6991203844702408729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293137 (A293735 n).toNat

end

end A128742.P6991203844702408729

/-! ## A128742.P5302021135436844457

`A321578(A320803(n))`
-/

namespace A128742.P5302021135436844457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321578 (A320803 n).toNat

end

end A128742.P5302021135436844457

/-!
# A128743: Number of UU's (i.e., doublerises) in all skew Dyck paths of semilength n.

The programs for A128743, the canonical program `A128743.P4794288623127083266` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128743 has offset 0).

The definition of A128743 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 145 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A128743.P5358680016157690825

`∑{#}[n-1, #*A128718(C(n, 2)+#+1)]`
-/

namespace A128743.P5358680016157690825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (k : ℤ) * A128718 (Nat.choose n 2 + k + 1)

end

end A128743.P5358680016157690825

namespace A128743

/-- `∑{#}[n-1, #*A128718(C(n, 2)+#+1)]` -/
def P5358680016157690825.Spec : Prop :=
  ∀ n, P5358680016157690825.a n = A128743 n

end A128743

/-! ## A128743.P5691105906328158671

`A128752(n)+A128721(n)`
-/

namespace A128743.P5691105906328158671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128752 n + A128721 n

end

end A128743.P5691105906328158671

namespace A128743

/-- `A128752(n)+A128721(n)` -/
def P5691105906328158671.Spec : Prop :=
  ∀ n, P5691105906328158671.a n = A128743 n

end A128743

/-! ## A128743.P7154821627076644612

`A128740(n)+∑[A128740(n)]`
-/

namespace A128743.P7154821627076644612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128740 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128740 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A128743.P7154821627076644612

namespace A128743

/-- `A128740(n)+∑[A128740(n)]` -/
def P7154821627076644612.Spec : Prop :=
  ∀ n, P7154821627076644612.a n = A128743 n

end A128743

/-! ## A128743.P16870171530411002956

`A128740(n)+A128726(n+1)`
-/

namespace A128743.P16870171530411002956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128740 n + A128726 (n + 1)

end

end A128743.P16870171530411002956

namespace A128743

/-- `A128740(n)+A128726(n+1)` -/
def P16870171530411002956.Spec : Prop :=
  ∀ n, P16870171530411002956.a n = A128743 n

end A128743

/-! ## A128743.P13073462276817509113

`A128726(n+1)+Δ[A128726(n)]`
-/

namespace A128743.P13073462276817509113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128726 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128726 (n + 1) + (f1 (n + 1) - f1 n)

end

end A128743.P13073462276817509113

namespace A128743

/-- `A128726(n+1)+Δ[A128726(n)]` -/
def P13073462276817509113.Spec : Prop :=
  ∀ n, P13073462276817509113.a n = A128743 n

end A128743

/-! ## A128743.P4794288623127083266

`A026376(A028310(n))-A026378(A028310(n))`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A128743

/-- `A026376(A028310(n))-A026378(A028310(n))` -/
def P4794288623127083266.Spec : Prop :=
  ∀ n, P4794288623127083266.a n = A128743 n

theorem P4794288623127083266.correct : P4794288623127083266.Spec := by
  intro n
  simp only [A128743]

end A128743

/-! ## A128743.P2010215626020924157

`A026374(A000982(2*n+1))-A026374(2*n²)`
-/

namespace A128743.P2010215626020924157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026374 (A000982 (2 * n + 1)).toNat - A026374 (2 * n ^ 2)

end

end A128743.P2010215626020924157

namespace A128743

/-- `A026374(A000982(2*n+1))-A026374(2*n²)` -/
def P2010215626020924157.Spec : Prop :=
  ∀ n, P2010215626020924157.a n = A128743 n

end A128743

/-!
# A128745: Triangle read by rows: T(n,k) is the number of skew Dyck paths of semilength n and having height of the last peak equal to k (1 <= k <= n).

The programs for A128745, there is no canonical definition to state claims against.
-/

/-! ## A128745.P14877174067037718446

`2^(n-C(∑[char[∑[n]]], 2))*A171486(n)`
-/

namespace A128745.P14877174067037718446
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ) : ℤ) * (A171486 n : ℚ)

end

end A128745.P14877174067037718446

/-! ## A128745.P4722563623254563646

`A059268(n)*A171486(n)`
-/

namespace A128745.P4722563623254563646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A171486 n

end

end A128745.P4722563623254563646

/-! ## A128745.P15841660399396386066

`2^A002262(n)*A171486(n)`
-/

namespace A128745.P15841660399396386066
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A002262 n : ℤ) * (A171486 n : ℚ)

end

end A128745.P15841660399396386066

/-! ## A128745.P7351773079573062661

`A000079(A002262(n))*A171486(n)`
-/

namespace A128745.P7351773079573062661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A002262 n).toNat * A171486 n

end

end A128745.P7351773079573062661

/-! ## A128745.P5331979010386357215

`A003958(A036561(n))*A171486(n)`
-/

namespace A128745.P5331979010386357215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003958 (A036561 n).toNat * A171486 n

end

end A128745.P5331979010386357215

/-! ## A128745.P218610225128097630

`A000079(A163351(n))*A171486(n)`
-/

namespace A128745.P218610225128097630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A163351 n).toNat * A171486 n

end

end A128745.P218610225128097630

/-! ## A128745.P2466600447969765167

`A130321(A061579(n))*A171486(n)`
-/

namespace A128745.P2466600447969765167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130321 (A061579 n).toNat * A171486 n

end

end A128745.P2466600447969765167

/-! ## A128745.P4541914811579907248

`A011782(A002260(n+1))*A171486(n)`
-/

namespace A128745.P4541914811579907248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A002260 (n + 1)).toNat * A171486 n

end

end A128745.P4541914811579907248

/-!
# A128746: Height of the last peak summed over all skew Dyck paths of semilength n.

The programs for A128746, the canonical program `A128746.P18212233214427333096` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128746 has offset 1).

The definition of A128746 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 147 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A128746.P18212233214427333096

`∑{#}[n, C(n, #)*A070031(#)]`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A128746

/-- `∑{#}[n, C(n, #)*A070031(#)]` -/
def P18212233214427333096.Spec : Prop :=
  ∀ n, P18212233214427333096.a n = A128746 (n + 1)

theorem P18212233214427333096.correct : P18212233214427333096.Spec := by
  intro n
  simp only [A128746, Nat.add_sub_cancel]

end A128746

/-! ## A128746.P14619104238741603257

`A045445(1+n)+∑[A045890(n)]`
-/

namespace A128746.P14619104238741603257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045890 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045445 (1 + n) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A128746.P14619104238741603257

namespace A128746

/-- `A045445(1+n)+∑[A045890(n)]` -/
def P14619104238741603257.Spec : Prop :=
  ∀ n, P14619104238741603257.a n = A128746 (n + 1)

end A128746

/-! ## A128746.P9602602405621657198

`∑[2*A045890(n)-A045868(n)]`
-/

namespace A128746.P9602602405621657198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A045890 n - A045868 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A128746.P9602602405621657198

namespace A128746

/-- `∑[2*A045890(n)-A045868(n)]` -/
def P9602602405621657198.Spec : Prop :=
  ∀ n, P9602602405621657198.a n = A128746 (n + 1)

end A128746

/-! ## A128746.P15645586631760677689

`A045445(n+1)+Δ[A039919(n+1)]`
-/

namespace A128746.P15645586631760677689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039919 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045445 (n + 1) + (f1 (n + 1) - f1 n)

end

end A128746.P15645586631760677689

namespace A128746

/-- `A045445(n+1)+Δ[A039919(n+1)]` -/
def P15645586631760677689.Spec : Prop :=
  ∀ n, P15645586631760677689.a n = A128746 (n + 1)

end A128746

/-! ## A128746.P3768576448374153100

`A002212(n+1)+2*A045445(n+1)`
-/

namespace A128746.P3768576448374153100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002212 (n + 1) + 2 * A045445 (n + 1)

end

end A128746.P3768576448374153100

namespace A128746

/-- `A002212(n+1)+2*A045445(n+1)` -/
def P3768576448374153100.Spec : Prop :=
  ∀ n, P3768576448374153100.a n = A128746 (n + 1)

end A128746

/-! ## A128746.P11278824009466466631

`Δ[A007317(n+1)]+2*A045445(n+1)`
-/

namespace A128746.P11278824009466466631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007317 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 2 * A045445 (n + 1)

end

end A128746.P11278824009466466631

namespace A128746

/-- `Δ[A007317(n+1)]+2*A045445(n+1)` -/
def P11278824009466466631.Spec : Prop :=
  ∀ n, P11278824009466466631.a n = A128746 (n + 1)

end A128746

/-! ## A128746.P11598651330044640590

`A045445(n+1)+A039919(n+2)-A039919(n+1)`
-/

namespace A128746.P11598651330044640590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045445 (n + 1) + (A039919 (n + 2) - A039919 (n + 1))

end

end A128746.P11598651330044640590

namespace A128746

/-- `A045445(n+1)+A039919(n+2)-A039919(n+1)` -/
def P11598651330044640590.Spec : Prop :=
  ∀ n, P11598651330044640590.a n = A128746 (n + 1)

end A128746

/-! ## A128746.P15338945417364558926

`A045445(n+1)+Δ[A002212(n+1)-A181768(n+1)]`
-/

namespace A128746.P15338945417364558926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002212 (n + 1) - A181768 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045445 (n + 1) + (f1 (n + 1) - f1 n)

end

end A128746.P15338945417364558926

namespace A128746

/-- `A045445(n+1)+Δ[A002212(n+1)-A181768(n+1)]` -/
def P15338945417364558926.Spec : Prop :=
  ∀ n, P15338945417364558926.a n = A128746 (n + 1)

end A128746

/-! ## A128746.P1218613700337178773

`Δ[2*A039919(n+1)-A007317(n+1)]`
-/

namespace A128746.P1218613700337178773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A039919 (n + 1) - A007317 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A128746.P1218613700337178773

namespace A128746

/-- `Δ[2*A039919(n+1)-A007317(n+1)]` -/
def P1218613700337178773.Spec : Prop :=
  ∀ n, P1218613700337178773.a n = A128746 (n + 1)

end A128746

/-! ## A128746.P18180943877830117805

`A045445(n+2)-(A045635(n+1)+A045445(n+1))`
-/

namespace A128746.P18180943877830117805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045445 (n + 2) - (A045635 (n + 1) + A045445 (n + 1))

end

end A128746.P18180943877830117805

namespace A128746

/-- `A045445(n+2)-(A045635(n+1)+A045445(n+1))` -/
def P18180943877830117805.Spec : Prop :=
  ∀ n, P18180943877830117805.a n = A128746 (n + 1)

end A128746

/-!
# A128748: Number of peaks at height >1 in all skew Dyck paths of semilength n.

The programs for A128748, the canonical program `A128748.P7166467053256492629` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128748 has offset 1).

The definition of A128748 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 145 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A128748.P16482324749286334040

`Δ[A242586(n)-A129167(n)]`
-/

namespace A128748.P16482324749286334040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242586 n - A129167 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A128748.P16482324749286334040

namespace A128748

/-- `Δ[A242586(n)-A129167(n)]` -/
def P16482324749286334040.Spec : Prop :=
  ∀ n, P16482324749286334040.a n = A128748 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16482324749286334040.correct : P16482324749286334040.Spec := by
  intro n
  simp only [A128748, Nat.add_sub_cancel, A128748.P16482324749286334040.f1, A128748.P16482324749286334040.a, A128748.P7166467053256492629.f2, A128748.P7166467053256492629.f1, A128748.P7166467053256492629.a, A033321, A033321.P18077803018006367237.f1, A033321.P18077803018006367237.a, A129167, A129167.P2551358773714472388.f1, A129167.P2551358773714472388.a, A242586, A242586.P10140578431717822349.a, A026378, A026378.P30458128280281958.a, A091965, A091965.P4866092518920412310.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128748

/-! ## A128748.P7166467053256492629

`Δ[A242586(n)-∑[A033321(n)]]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A128748

/-- `Δ[A242586(n)-∑[A033321(n)]]` -/
def P7166467053256492629.Spec : Prop :=
  ∀ n, P7166467053256492629.a n = A128748 (n + 1)

theorem P7166467053256492629.correct : P7166467053256492629.Spec := by
  intro n
  simp only [A128748, Nat.add_sub_cancel]

end A128748

/-! ## A128748.P8885641432151327221

`A026378(1+n)-Δ[A129167(n)]`
-/

namespace A128748.P8885641432151327221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129167 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026378 (1 + n) - (f1 (n + 1) - f1 n)

end

end A128748.P8885641432151327221

namespace A128748

/-- `A026378(1+n)-Δ[A129167(n)]` -/
def P8885641432151327221.Spec : Prop :=
  ∀ n, P8885641432151327221.a n = A128748 (n + 1)

end A128748

/-! ## A128748.P12416422946595167628

`Δ[A128732(n+1)]-A126568(n)`
-/

namespace A128748.P12416422946595167628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128732 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A126568 n

end

end A128748.P12416422946595167628

namespace A128748

/-- `Δ[A128732(n+1)]-A126568(n)` -/
def P12416422946595167628.Spec : Prop :=
  ∀ n, P12416422946595167628.a n = A128748 (n + 1)

end A128748

/-! ## A128748.P8634496402394416519

`Δ[A242586(n)]-A033321(n+1)`
-/

namespace A128748.P8634496402394416519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242586 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A033321 (n + 1)

end

end A128748.P8634496402394416519

namespace A128748

/-- `Δ[A242586(n)]-A033321(n+1)` -/
def P8634496402394416519.Spec : Prop :=
  ∀ n, P8634496402394416519.a n = A128748 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P8634496402394416519.correct : P8634496402394416519.Spec := by
  sequence_tactic Tactics.window7_closers_references [A128748] [A128748.P8634496402394416519.f1, A128748.P8634496402394416519.a, A128748.P7166467053256492629.f2, A128748.P7166467053256492629.f1, A128748.P7166467053256492629.a] [A033321, A033321.P18077803018006367237.f1, A033321.P18077803018006367237.a, A242586, A242586.P10140578431717822349.a, A026378, A026378.P30458128280281958.a, A091965, A091965.P4866092518920412310.a]

end A128748

/-! ## A128748.P2573248051857369487

`A128740(n+1)+A128732(n+1)`
-/

namespace A128748.P2573248051857369487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128740 (n + 1) + A128732 (n + 1)

end

end A128748.P2573248051857369487

namespace A128748

/-- `A128740(n+1)+A128732(n+1)` -/
def P2573248051857369487.Spec : Prop :=
  ∀ n, P2573248051857369487.a n = A128748 (n + 1)

end A128748

/-! ## A128748.P344014040957452538

`A026378(n+1)-A033321(n+1)`
-/

namespace A128748.P344014040957452538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026378 (n + 1) - A033321 (n + 1)

end

end A128748.P344014040957452538

namespace A128748

/-- `A026378(n+1)-A033321(n+1)` -/
def P344014040957452538.Spec : Prop :=
  ∀ n, P344014040957452538.a n = A128748 (n + 1)

end A128748

/-! ## A128748.P221762624833839499

`A128732(n+1)+Δ[A128726(n+1)]`
-/

namespace A128748.P221762624833839499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128726 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128732 (n + 1) + (f1 (n + 1) - f1 n)

end

end A128748.P221762624833839499

namespace A128748

/-- `A128732(n+1)+Δ[A128726(n+1)]` -/
def P221762624833839499.Spec : Prop :=
  ∀ n, P221762624833839499.a n = A128748 (n + 1)

end A128748

/-! ## A128748.P9412891192577589580

`A128734(n+1)+2*A128732(n+1)`
-/

namespace A128748.P9412891192577589580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128734 (n + 1) + 2 * A128732 (n + 1)

end

end A128748.P9412891192577589580

namespace A128748

/-- `A128734(n+1)+2*A128732(n+1)` -/
def P9412891192577589580.Spec : Prop :=
  ∀ n, P9412891192577589580.a n = A128748 (n + 1)

end A128748

/-! ## A128748.P6282730290705669692

`2*A128740(n+1)-A128734(n+1)`
-/

namespace A128748.P6282730290705669692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A128740 (n + 1) - A128734 (n + 1)

end

end A128748.P6282730290705669692

namespace A128748

/-- `2*A128740(n+1)-A128734(n+1)` -/
def P6282730290705669692.Spec : Prop :=
  ∀ n, P6282730290705669692.a n = A128748 (n + 1)

end A128748

/-!
# A128749: Triangle read by rows: T(n,k) is the number of skew Dyck paths of semilength n having k ascents of length 1.

The programs for A128749, there is no canonical definition to state claims against.
-/

/-! ## A128749.P3885829887555305360

`A104580(n)*A153764(A187829(n+1))`
-/

namespace A128749.P3885829887555305360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104580 n * A153764 (A187829 (n + 1)).toNat

end

end A128749.P3885829887555305360

/-!
# A128750: Number of skew Dyck paths of semilength n having no ascents of length 1.

The programs for A128750, the canonical program `A128750.P7273948003550695033` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128750 has offset 0).

The definition of A128750 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A128750.P7273948003550695033

`∑{#}[n, (-1)^(n-#)*C(floor((n+#)/2), #)*A000108(#)]`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A128750

/-- `∑{#}[n, (-1)^(n-#)*C(floor((n+#)/2), #)*A000108(#)]` -/
def P7273948003550695033.Spec : Prop :=
  ∀ n, P7273948003550695033.a n = (A128750 n : ℚ)

end A128750

/-! ## A128750.P1648326467028013038

`A085139(n)-a(n-1)` with `a(0)=1`
-/

namespace A128750.P1648326467028013038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A085139 n - a (n - 1)

end

end A128750.P1648326467028013038

namespace A128750

/-- `A085139(n)-a(n-1)` -/
def P1648326467028013038.Spec : Prop :=
  ∀ n, P1648326467028013038.a n = A128750 n

end A128750

/-! ## A128750.P7805365404701789912

`2*A247172(n)-a(n-1)` with `a(0)=1, a(1)=0`
-/

namespace A128750.P7805365404701789912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  2 * A247172 n - a (n - 1)

end

end A128750.P7805365404701789912

namespace A128750

/-- `2*A247172(n)-a(n-1)` -/
def P7805365404701789912.Spec : Prop :=
  ∀ n, P7805365404701789912.a n = A128750 n

end A128750

/-! ## A128750.P3828212804350080357

`abs(∑[A033999(n)*A085139(n)])`
-/

namespace A128750.P3828212804350080357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A085139 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A128750.P3828212804350080357

namespace A128750

/-- `abs(∑[A033999(n)*A085139(n)])` -/
def P3828212804350080357.Spec : Prop :=
  ∀ n, P3828212804350080357.a n = A128750 n

end A128750

/-! ## A128750.P2288277534553359201

`∑{#}[n, (-1)^(n-#)*C(n, #)*A059278(#)]`
-/

namespace A128750.P2288277534553359201
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A059278 k : ℚ)

end

end A128750.P2288277534553359201

namespace A128750

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A059278(#)]` -/
def P2288277534553359201.Spec : Prop :=
  ∀ n, P2288277534553359201.a n = (A128750 n : ℚ)

end A128750

/-!
# A128752: Number of ascents of length at least 2 in all skew Dyck paths of semilength n.

The programs for A128752, there is no canonical definition to state claims against.
-/

/-! ## A128752.P184226782405640013

`A128743(n)-A128721(n)`
-/

namespace A128752.P184226782405640013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128743 n - A128721 n

end

end A128752.P184226782405640013

/-! ## A128752.P2542967525754024329

`A128740(n)+∑[A128740(n)]-A128721(n)`
-/

namespace A128752.P2542967525754024329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128740 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128740 n + (∑ j ∈ Finset.range (n + 1), f1 j - A128721 n)

end

end A128752.P2542967525754024329

/-! ## A128752.P5092294338956553286

`A128740(n)+A128726(n+1)-A128721(n)`
-/

namespace A128752.P5092294338956553286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128740 n + A128726 (n + 1) - A128721 n

end

end A128752.P5092294338956553286

/-! ## A128752.P12123512095584833073

`A128743(n)+A128721(n)*A153881(n+1)`
-/

namespace A128752.P12123512095584833073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128743 n + A128721 n * A153881 (n + 1)

end

end A128752.P12123512095584833073

/-! ## A128752.P14975789775590516767

`A128726(n+1)+Δ[A128726(n)]-A128721(n)`
-/

namespace A128752.P14975789775590516767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128726 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128726 (n + 1) + (f1 (n + 1) - f1 n) - A128721 n

end

end A128752.P14975789775590516767

/-! ## A128752.P16533656024886312194

`A163841(A133263(n))%A026378(A028310(n))`
-/

namespace A128752.P16533656024886312194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A163841 (A133263 n).toNat) (A026378 (A028310 n).toNat)

end

end A128752.P16533656024886312194

/-!
# A128754: Permutation of positive integers obtained by swapping n-th natural number with the (n-g)-th sequentially, where g=prime(n+1)-prime(n)-1.

The programs for A128754, there is no canonical definition to state claims against.
-/

/-! ## A128754.P1805125609480642268

`fo[A128755(n+1)-1]+1`
-/

namespace A128754.P1805125609480642268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128755 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A128754.P1805125609480642268

/-!
# A128755: Inverse of A128754.

The programs for A128755, there is no canonical definition to state claims against.
-/

/-! ## A128755.P5571407977354262863

`fo[A128754(n+1)-1]+1`
-/

namespace A128755.P5571407977354262863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128754 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A128755.P5571407977354262863

/-!
# A128756: Permutation sequence related to lucky numbers A000959: starting with the integers, for n = 1, 2, 3, ... swap the n-th and the (n-g)-th element, where g = A000959(n+1) - A000959(n) - 1.

The programs for A128756, there is no canonical definition to state claims against.
-/

/-! ## A128756.P3910963761988136016

`fo[A128757(n+1)-1]+1`
-/

namespace A128756.P3910963761988136016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128757 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A128756.P3910963761988136016

/-!
# A128757: Inverse permutation to A128756.

The programs for A128757, there is no canonical definition to state claims against.
-/

/-! ## A128757.P14094652999023245568

`fo[A128756(n+1)-1]+1`
-/

namespace A128757.P14094652999023245568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128756 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A128757.P14094652999023245568

/-!
# A128758: Expansion of q^(-1/3) * (eta(q^3) / eta(q))^4 in powers of q.

The programs for A128758, there is no canonical definition to state claims against.
-/

/-! ## A128758.P4492901722855292737

`∑{#}[n, A328547(#)*A328547(n-#)]`
-/

namespace A128758.P4492901722855292737
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A328547 k * A328547 (n - k)

end

end A128758.P4492901722855292737

/-!
# A128759: Least k such that the Jacobsthal function A048669(k) = n.

The programs for A128759, there is no canonical definition to state claims against.
-/

/-! ## A128759.P15325522882221844543

`A070971(n+1)/ceil(3/(n+1))`
-/

namespace A128759.P15325522882221844543
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A070971 (n + 1) : ℚ) / (⌈3 / (n + 1 : ℚ)⌉ : ℚ)

end

end A128759.P15325522882221844543

/-! ## A128759.P15812947907370837557

`gcd(A070971(n+1), A130706(n))`
-/

namespace A128759.P15812947907370837557
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A070971 (n + 1)) (A130706 n)

end

end A128759.P15812947907370837557

/-! ## A128759.P389628146009388548

`floor(A070971(n+1)/A141044(n))`
-/

namespace A128759.P389628146009388548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A070971 (n + 1) : ℚ) / (A141044 n : ℚ)⌋

end

end A128759.P389628146009388548

/-! ## A128759.P6602507332788776382

`A070971(n+1)-A000038(∑{e}[n, #])`
-/

namespace A128759.P6602507332788776382
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070971 (n + 1) - A000038 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)

end

end A128759.P6602507332788776382

/-! ## A128759.P17055746924803913208

`gcd(a(n-1), A087583(n))*A070971(n+1)` with `a(0)=1, a(1)=2`
-/

namespace A128759.P17055746924803913208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (Int.gcd (a (n - 1)) (A087583 n) : ℤ) * A070971 (n + 1)

end

end A128759.P17055746924803913208

/-!
# A128760: Number of ways to write n as the absolute difference of a power of 2 and a power of 3.

The programs for A128760, there is no canonical definition to state claims against.
-/

/-! ## A128760.P14004899587303309338

`A219551(n)+A134667(A320107(n+1))`
-/

namespace A128760.P14004899587303309338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219551 n + A134667 (A320107 (n + 1)).toNat

end

end A128760.P14004899587303309338

/-! ## A128760.P15852198805126774333

`A127739(A114043(n+1))%A288179(n+1)`
-/

namespace A128760.P15852198805126774333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A127739 (A114043 (n + 1)).toNat) (A288179 (n + 1))

end

end A128760.P15852198805126774333

/-! ## A128760.P4510748228552785008

`val(A017425(A125220(2*n+1)), 2)`
-/

namespace A128760.P4510748228552785008
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A017425 (A125220 (2 * n + 1)).toNat).toNat 2

end

end A128760.P4510748228552785008

/-! ## A128760.P14224349820192079254

`A282714(A121737(n+1))+A219551(n)`
-/

namespace A128760.P14224349820192079254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282714 (A121737 (n + 1)).toNat + A219551 n

end

end A128760.P14224349820192079254

/-!
# A128761: Number of compositions of n with parts in N which avoid the consecutive pattern 123.

The programs for A128761, there is no canonical definition to state claims against.
-/

/-! ## A128761.P13708078169403935004

`A100196(A153582(n))`
-/

namespace A128761.P13708078169403935004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 (A153582 n).toNat

end

end A128761.P13708078169403935004

/-! ## A128761.P15808470375983488531

`A294922(A110725(n))`
-/

namespace A128761.P15808470375983488531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294922 (A110725 n).toNat

end

end A128761.P15808470375983488531

/-! ## A128761.P857051299848368232

`A055086(A148710(n))`
-/

namespace A128761.P857051299848368232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 (A148710 n).toNat

end

end A128761.P857051299848368232

/-! ## A128761.P12607240252510030490

`A232746(A093129(n))`
-/

namespace A128761.P12607240252510030490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232746 (A093129 n).toNat

end

end A128761.P12607240252510030490

/-! ## A128761.P14883827220234312413

`A103128(A242725(n))`
-/

namespace A128761.P14883827220234312413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103128 (A242725 n).toNat

end

end A128761.P14883827220234312413

/-!
# A128763: Expansion of chi(q^5) * chi(q^10) / ( chi(q) * chi(q^2)) in powers of q where chi() is a Ramanujan theta function.

The programs for A128763, there is no canonical definition to state claims against.
-/

/-! ## A128763.P14244359350587995561

`A058492(n)%A000120(A283642(n+1))`
-/

namespace A128763.P14244359350587995561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A058492 n) (A000120 (A283642 (n + 1)).toNat)

end

end A128763.P14244359350587995561

/-!
# A128766: Number of inequivalent n-colorings of the vertices of the 3D cube under full orthogonal group of the cube (of order 48).

The programs for A128766, the canonical program `A128766.P1864331908227293096` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128766 has offset 1).

The definition of A128766 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A128766.P1864331908227293096

`ogf((1+13x+105x^2+301x^3+301x^4+105x^5+13x^6+x^7)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A128766

/-- `ogf((1+13x+105x^2+301x^3+301x^4+105x^5+13x^6+x^7)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P1864331908227293096.Spec : Prop :=
  ∀ n, P1864331908227293096.a n = A128766 (n + 1)

theorem P1864331908227293096.correct : P1864331908227293096.Spec := by
  intro n
  simp only [A128766, Nat.add_sub_cancel]

end A128766

/-! ## A128766.P12209268228407418113

`1/48*(20*(n+1)²+21*(n+1)^4+6*(n+1)^6+(n+1)^8)`
-/

namespace A128766.P12209268228407418113
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 48 * (20 * (n + 1) ^ 2 + 21 * (n + 1) ^ 4 + 6 * (n + 1) ^ 6 + (n + 1) ^ 8 : ℚ)

end

end A128766.P12209268228407418113

namespace A128766

/-- `1/48*(20*(n+1)²+21*(n+1)^4+6*(n+1)^6+(n+1)^8)` -/
def P12209268228407418113.Spec : Prop :=
  ∀ n, P12209268228407418113.a n = (A128766 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12209268228407418113.correct : P12209268228407418113.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A128766, Nat.add_sub_cancel, A128766.P12209268228407418113.a, A128766.P1864331908227293096.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A128766

/-! ## A128766.P6440368289916836038

`∑[A100789(n)]-A337896(n+1)`
-/

namespace A128766.P6440368289916836038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100789 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A337896 (n + 1)

end

end A128766.P6440368289916836038

namespace A128766

/-- `∑[A100789(n)]-A337896(n+1)` -/
def P6440368289916836038.Spec : Prop :=
  ∀ n, P6440368289916836038.a n = A128766 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6440368289916836038.correct : P6440368289916836038.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128766] [A128766.P6440368289916836038.f1, A128766.P6440368289916836038.a, A128766.P1864331908227293096.a] [A100789, A100789.P571457685267019163.f1, A100789.P571457685267019163.a, A337896, A337896.P6953892982820022893.a, A000543, A000543.P4715054424492751162.a]

end A128766

/-! ## A128766.P3366038453485152178

`A337896(1+n)+A337897(n+1)`
-/

namespace A128766.P3366038453485152178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337896 (1 + n) + A337897 (n + 1)

end

end A128766.P3366038453485152178

namespace A128766

/-- `A337896(1+n)+A337897(n+1)` -/
def P3366038453485152178.Spec : Prop :=
  ∀ n, P3366038453485152178.a n = A128766 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3366038453485152178.correct : P3366038453485152178.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128766] [A128766.P3366038453485152178.a, A128766.P1864331908227293096.a] [A337896, A337896.P6953892982820022893.a, A337897, A337897.P10101254054845046804.a, A000543, A000543.P4715054424492751162.a]

end A128766

/-! ## A128766.P10689911922802845890

`A337896(n+1)+∑[A057813(n)]+A027480(n)²`
-/

namespace A128766.P10689911922802845890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057813 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337896 (n + 1) + (∑ j ∈ Finset.range (n + 1), f1 j + A027480 n ^ 2)

end

end A128766.P10689911922802845890

namespace A128766

/-- `A337896(n+1)+∑[A057813(n)]+A027480(n)²` -/
def P10689911922802845890.Spec : Prop :=
  ∀ n, P10689911922802845890.a n = A128766 (n + 1)

end A128766

/-! ## A128766.P15103960068335180205

`A000543(n+1)-A337896(n+1)`
-/

namespace A128766.P15103960068335180205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000543 (n + 1) - A337896 (n + 1)

end

end A128766.P15103960068335180205

namespace A128766

/-- `A000543(n+1)-A337896(n+1)` -/
def P15103960068335180205.Spec : Prop :=
  ∀ n, P15103960068335180205.a n = A128766 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15103960068335180205.correct : P15103960068335180205.Spec := by
  intro n
  simp only [A128766, Nat.add_sub_cancel, A128766.P15103960068335180205.a, A128766.P1864331908227293096.a, A000543, A000543.P4715054424492751162.a, A337896, A337896.P6953892982820022893.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128766

/-! ## A128766.P17883169752965497228

`A337896(n+1)+A071270(n+1)+A027480(n)²`
-/

namespace A128766.P17883169752965497228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337896 (n + 1) + (A071270 (n + 1) + A027480 n ^ 2)

end

end A128766.P17883169752965497228

namespace A128766

/-- `A337896(n+1)+A071270(n+1)+A027480(n)²` -/
def P17883169752965497228.Spec : Prop :=
  ∀ n, P17883169752965497228.a n = A128766 (n + 1)

end A128766

/-! ## A128766.P13426814136407010051

`A337896(n+1)+A135509(n+1)-∑[A002492(n)]`
-/

namespace A128766.P13426814136407010051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002492 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337896 (n + 1) + (A135509 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A128766.P13426814136407010051

namespace A128766

/-- `A337896(n+1)+A135509(n+1)-∑[A002492(n)]` -/
def P13426814136407010051.Spec : Prop :=
  ∀ n, P13426814136407010051.a n = A128766 (n + 1)

end A128766

/-!
# A128767: Number of inequivalent n-colorings of the 4D hypercube under the full orthogonal group of the cube (of order 2^4*4! = 384).

The programs for A128767, the canonical program `A128767.P5391098239481366286` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128767 has offset 1).

The definition of A128767 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A128767.P9974273347693240365

`A337954(n+1)+A337955(n+1)`
-/

namespace A128767.P9974273347693240365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337954 (n + 1) + A337955 (n + 1)

end

end A128767.P9974273347693240365

namespace A128767

/-- `A337954(n+1)+A337955(n+1)` -/
def P9974273347693240365.Spec : Prop :=
  ∀ n, P9974273347693240365.a n = A128767 (n + 1)

end A128767

/-! ## A128767.P5306400204185473728

`A337952(n+1)-A337954(n+1)`
-/

namespace A128767.P5306400204185473728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337952 (n + 1) - A337954 (n + 1)

end

end A128767.P5306400204185473728

namespace A128767

/-- `A337952(n+1)-A337954(n+1)` -/
def P5306400204185473728.Spec : Prop :=
  ∀ n, P5306400204185473728.a n = A128767 (n + 1)

end A128767

/-! ## A128767.P5391098239481366286

`(A337952(n+1)+A337955(n+1))/2`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A128767

/-- `(A337952(n+1)+A337955(n+1))/2` -/
def P5391098239481366286.Spec : Prop :=
  ∀ n, P5391098239481366286.a n = (A128767 (n + 1) : ℚ)

end A128767

/-! ## A128767.P7814748157155110230

`A337955(n+1)+A337954(A077168(n))`
-/

namespace A128767.P7814748157155110230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337955 (n + 1) + A337954 (A077168 n).toNat

end

end A128767.P7814748157155110230

namespace A128767

/-- `A337955(n+1)+A337954(A077168(n))` -/
def P7814748157155110230.Spec : Prop :=
  ∀ n, P7814748157155110230.a n = A128767 (n + 1)

end A128767

/-!
# A128768: Number of peak-avoiding compositions with positive parts.

The programs for A128768, there is no canonical definition to state claims against.
-/

/-! ## A128768.P1690424563003587358

`A008621(∑[∑[A319642(n)]])`
-/

namespace A128768.P1690424563003587358
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319642 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A128768.P1690424563003587358

/-! ## A128768.P17640938823367948333

`A110655(∑[∑[A319642(n)]])`
-/

namespace A128768.P17640938823367948333
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319642 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110655 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A128768.P17640938823367948333

/-! ## A128768.P8788816863940195085

`A033483(n)+A000267(A006645(n))`
-/

namespace A128768.P8788816863940195085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033483 n + A000267 (A006645 n).toNat

end

end A128768.P8788816863940195085

/-! ## A128768.P5431197613905972722

`A103128(A361758(n))`
-/

namespace A128768.P5431197613905972722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103128 (A361758 n).toNat

end

end A128768.P5431197613905972722

/-! ## A128768.P10244441082865536260

`A232746(A002605(n+1))`
-/

namespace A128768.P10244441082865536260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232746 (A002605 (n + 1)).toNat

end

end A128768.P10244441082865536260

/-!
# A128769: Number of inequivalent n-colorings of the 6D hypercube under the full orthogonal group of the cube (of order 2^6*6! = 46080).

The programs for A128769, there is no canonical definition to state claims against.
-/

/-! ## A128769.P6846245755323697438

`A325013(eq[5, A002262(n)]+1)`
-/

namespace A128769.P6846245755323697438
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325013 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A128769.P6846245755323697438

/-!
# A128770: Expansion of phi(-q^9) / phi(-q) in powers of q where phi() is a Ramanujan theta function.

The programs for A128770, there is no canonical definition to state claims against.
-/

/-! ## A128770.P5643838001710163163

`abs(A261988(n))`
-/

namespace A128770.P5643838001710163163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A261988 n|

end

end A128770.P5643838001710163163

/-! ## A128770.P4328805762847540652

`A033999(n)*A261988(n)`
-/

namespace A128770.P4328805762847540652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A261988 n

end

end A128770.P4328805762847540652

/-! ## A128770.P13707858105487303043

`gcd(A000038(n), A261988(n))`
-/

namespace A128770.P13707858105487303043
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A261988 n)

end

end A128770.P13707858105487303043

/-! ## A128770.P5792192611204674653

`lcm(A000034(n), A261988(n))`
-/

namespace A128770.P5792192611204674653
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000034 n) (A261988 n)

end

end A128770.P5792192611204674653

/-! ## A128770.P14982954951794338852

`record[ceil(2/3*A132180(n))]`
-/

namespace A128770.P14982954951794338852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) / 3 * (A132180 n : ℚ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A128770.P14982954951794338852

/-! ## A128770.P17920938143010400346

`record[A105931(A007947(n+1))*A132975(n+1)]`
-/

namespace A128770.P17920938143010400346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105931 (A007947 (n + 1)).toNat * A132975 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A128770.P17920938143010400346

/-! ## A128770.P3681596512536246896

`record[A069932(n+1)*A145977(n)]`
-/

namespace A128770.P3681596512536246896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069932 (n + 1) * A145977 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A128770.P3681596512536246896

/-! ## A128770.P7350718072138083289

`(2-A000007(n))*A145977(2*n)`
-/

namespace A128770.P7350718072138083289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A000007 n) * A145977 (2 * n)

end

end A128770.P7350718072138083289

/-! ## A128770.P10139646394468902273

`A069932(2*n+1)*A145977(2*n)`
-/

namespace A128770.P10139646394468902273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069932 (2 * n + 1) * A145977 (2 * n)

end

end A128770.P10139646394468902273

/-! ## A128770.P5295365521825728557

`(A145977(2*n)+A132180(2*n))/2`
-/

namespace A128770.P5295365521825728557
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A145977 (2 * n) + A132180 (2 * n) : ℚ) / 2

end

end A128770.P5295365521825728557

/-! ## A128770.P10379407263763563442

`(A145977(2*n)+A141094(2*n))/2`
-/

namespace A128770.P10379407263763563442
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A145977 (2 * n) + A141094 (2 * n) : ℚ) / 2

end

end A128770.P10379407263763563442

/-! ## A128770.P2251006849146560789

`(A213267(2*n)+A132180(2*n))/2`
-/

namespace A128770.P2251006849146560789
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213267 (2 * n) + A132180 (2 * n) : ℚ) / 2

end

end A128770.P2251006849146560789

/-! ## A128770.P9870686116255201203

`(A213267(2*n)+A141094(2*n))/2`
-/

namespace A128770.P9870686116255201203
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213267 (2 * n) + A141094 (2 * n) : ℚ) / 2

end

end A128770.P9870686116255201203

/-!
# A128771: Expansion of phi(-q) / phi(-q^9) in powers of q where phi() is a Ramanujan theta function.

The programs for A128771, there is no canonical definition to state claims against.
-/

/-! ## A128771.P1278196785393385420

`(-1)^n*A139380(n)`
-/

namespace A128771.P1278196785393385420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A139380 n

end

end A128771.P1278196785393385420

/-! ## A128771.P9403211257083665510

`(1+n)%3*A182034(n)`
-/

namespace A128771.P9403211257083665510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((1 + n) % 3 : ℕ) : ℤ) * A182034 n

end

end A128771.P9403211257083665510

/-! ## A128771.P2327813419148822978

`(n+1)%3*A182035(n)`
-/

namespace A128771.P2327813419148822978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) % 3 : ℕ) : ℤ) * A182035 n

end

end A128771.P2327813419148822978

/-! ## A128771.P2951135177911793405

`A114284(n)*A139032(n)`
-/

namespace A128771.P2951135177911793405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114284 n * A139032 n

end

end A128771.P2951135177911793405

/-! ## A128771.P18082788231654729826

`A131713(n)*A139032(n)`
-/

namespace A128771.P18082788231654729826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131713 n * A139032 n

end

end A128771.P18082788231654729826

/-! ## A128771.P9466632196926253512

`A139380(n)*A163810(n)`
-/

namespace A128771.P9466632196926253512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139380 n * A163810 n

end

end A128771.P9466632196926253512

/-! ## A128771.P13044776510591135863

`A139380(n)*A281727(n)`
-/

namespace A128771.P13044776510591135863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139380 n * A281727 n

end

end A128771.P13044776510591135863

/-! ## A128771.P5504304203911057984

`(2-A057079(n)²)*A139032(n)`
-/

namespace A128771.P5504304203911057984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A057079 n ^ 2) * A139032 n

end

end A128771.P5504304203911057984

/-! ## A128771.P14522652498580380056

`(2-A132954(n)²)*A139032(n)`
-/

namespace A128771.P14522652498580380056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A132954 n ^ 2) * A139032 n

end

end A128771.P14522652498580380056

/-! ## A128771.P2573576638064800318

`(2-A156283(n)²)*A139032(n)`
-/

namespace A128771.P2573576638064800318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A156283 n ^ 2) * A139032 n

end

end A128771.P2573576638064800318

/-! ## A128771.P6155616065475650054

`(2-A184334(n)²)*A139032(n)`
-/

namespace A128771.P6155616065475650054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A184334 n ^ 2) * A139032 n

end

end A128771.P6155616065475650054

/-! ## A128771.P15107614797387588016

`(2-A187340(n)²)*A139032(n)`
-/

namespace A128771.P15107614797387588016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A187340 n ^ 2) * A139032 n

end

end A128771.P15107614797387588016

/-! ## A128771.P2483568080182249897

`(2-A000007(n))*A128144(2*n)`
-/

namespace A128771.P2483568080182249897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A000007 n) * A128144 (2 * n)

end

end A128771.P2483568080182249897

/-! ## A128771.P8818907003384288361

`(2-A000122(2*n))*A128144(2*n)`
-/

namespace A128771.P8818907003384288361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A000122 (2 * n)) * A128144 (2 * n)

end

end A128771.P8818907003384288361

/-! ## A128771.P8352469313621675479

`A128770(n)*A139380(n)/A261988(n)`
-/

namespace A128771.P8352469313621675479
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128770 n * A139380 n : ℚ) / (A261988 n : ℚ)

end

end A128771.P8352469313621675479

/-!
# A128772: a(n) = numerator of r(n): r(1)=1, r(n+1) = [b(1,n);b(2,n),...,b(n,n)], a continued fraction of rational terms, where {b(k,n)} is the permutation of the first n terms of {r(k)} such that r(n+1) is maximized.

The programs for A128772, there is no canonical definition to state claims against.
-/

/-! ## A128772.P6404080430058164644

`A000040(C(a(n-1), a(n-3))+1)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A128772.P6404080430058164644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  A000040 (Nat.choose (a (n - 1)).toNat (a (n - 3)).toNat + 1)

end

end A128772.P6404080430058164644

/-! ## A128772.P12235598036181698435

`A384888(A219969(n))`
-/

namespace A128772.P12235598036181698435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384888 (A219969 n).toNat

end

end A128772.P12235598036181698435

/-!
# A128774: a(n) = numerator of r(n): r(1)=1, r(n+1) = [b(1,n);b(2,n),...,b(n,n)], a continued fraction of rational terms, where {b(k,n)} is the permutation of the first n terms of {r(k)} such that r(n+1) is minimized.

The programs for A128774, there is no canonical definition to state claims against.
-/

/-! ## A128774.P15267074692391088890

`A387050(10*(3*a(n-1)-2*a(n-2)))` with `a(0)=1, a(1)=1, a(2)=2, a(3)=4`
-/

namespace A128774.P15267074692391088890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 4] fun n a =>
  A387050 (10 * (3 * a (n - 1) - 2 * a (n - 2))).toNat

end

end A128774.P15267074692391088890

/-! ## A128774.P7196923962011665938

`A353864(A148087(n))`
-/

namespace A128774.P7196923962011665938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353864 (A148087 n).toNat

end

end A128774.P7196923962011665938

/-!
# A128775: a(n) = denominator of r(n): r(1)=1, r(n+1) = [b(1,n);b(2,n),...,b(n,n)], a continued fraction of rational terms, where {b(k,n)} is the permutation of the first n terms of {r(k)} such that r(n+1) is minimized.

The programs for A128775, there is no canonical definition to state claims against.
-/

/-! ## A128775.P1220010277941201211

`A057488(a(n-1))` with `a(0)=1, a(1)=1, a(2)=1, a(3)=3`
-/

namespace A128775.P1220010277941201211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 3] fun n a =>
  A057488 (a (n - 1)).toNat

end

end A128775.P1220010277941201211

/-! ## A128775.P5358809182021108256

`ceil(A001222((n+3)!)^(n-1-ϕ))`
-/

namespace A128775.P5358809182021108256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A001222 (Nat.factorial (n + 3)) : ℝ) ^ (((n : ℤ) - 1 : ℝ) - Real.goldenRatio)⌉

end

end A128775.P5358809182021108256

/-!
# A128778: a(n) = numerator of Product_{k=1..n} (1 + {n/k}), where {x} is the fractional part of x, {x} = x - floor(x).

The programs for A128778, there is no canonical definition to state claims against.
-/

/-! ## A128778.P5200443119780730670

`(gcd(1-n, floor(n/2))²+n)^A327104(A001045(n))`
-/

namespace A128778.P5200443119780730670
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.gcd (1 - (n : ℤ)) ⌊(n : ℚ) / 2⌋ ^ 2 + n : ℚ) ^ (A327104 (A001045 n).toNat : ℤ)

end

end A128778.P5200443119780730670

/-! ## A128778.P7507355030532995420

`A017666(A153152(n)^A110654(n))`
-/

namespace A128778.P7507355030532995420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017666 (SequenceMachineLib.roundAway ((A153152 n : ℚ) ^ (A110654 n : ℤ))).toNat

end

end A128778.P7507355030532995420

/-! ## A128778.P9387542779153560109

`A079097(n)^A327104(A001045(n))`
-/

namespace A128778.P9387542779153560109
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A079097 n : ℚ) ^ (A327104 (A001045 n).toNat : ℤ)

end

end A128778.P9387542779153560109

/-!
# A128780: Numbers n such that n^k+(n+1)^k is prime for k = 1, 2, 4.

The programs for A128780, there is no canonical definition to state claims against.
-/

/-! ## A128780.P5369253127900675321

`∩[A068501(n+1), A155211(n+1)]`
-/

namespace A128780.P5369253127900675321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068501 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155211 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A128780.P5369253127900675321

/-! ## A128780.P6142530774527798417

`∩[A155211(n+1), A178659(n+1)-1]`
-/

namespace A128780.P6142530774527798417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155211 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178659 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A128780.P6142530774527798417

/-! ## A128780.P11836839084052819732

`∩[floor(A048161(n+1)/2), A155211(n+1)]`
-/

namespace A128780.P11836839084052819732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A048161 (n + 1) : ℚ) / 2⌋

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155211 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A128780.P11836839084052819732

/-! ## A128780.P9556691065380286150

`∩[A014682(A048161(n+1)-1), A155211(n+1)]`
-/

namespace A128780.P9556691065380286150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A048161 (n + 1) - 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155211 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A128780.P9556691065380286150

/-!
# A128782: a(n) = n^2*4^n.

The programs for A128782, the canonical program `A128782.P8267303298175215525` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128782 has offset 0).

The definition of A128782 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²*4^n` (program `A128782.P8267303298175215525`, by `A128782.P8267303298175215525.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A128782.P8267303298175215525

`n²*4^n`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A128782

/-- `n²*4^n` -/
def P8267303298175215525.Spec : Prop :=
  ∀ n, (P8267303298175215525.a n : ℤ) = A128782 n

theorem P8267303298175215525.correct : P8267303298175215525.Spec := by
  intro n
  simp only [A128782]

end A128782

/-! ## A128782.P384470422635413582

`ogf((4x+16x^2)/(1-12x+48x^2-64x^3))`
-/

namespace A128782.P384470422635413582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, 16] [1, -12, 48, -64] n

end

end A128782.P384470422635413582

namespace A128782

/-- `ogf((4x+16x^2)/(1-12x+48x^2-64x^3))` -/
def P384470422635413582.Spec : Prop :=
  ∀ n, P384470422635413582.a n = A128782 n

/-- Found by the tactic `generating_function`. -/
theorem P384470422635413582.correct : P384470422635413582.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A128782, Nat.add_sub_cancel, A128782.P384470422635413582.a, A128782.P8267303298175215525.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A128782

/-! ## A128782.P14749387414886087966

`n²/tan(acot(4))^n`
-/

namespace A128782.P14749387414886087966
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℝ) / Real.tan (SequenceMachineLib.acot (4 : ℝ)) ^ n

end

end A128782.P14749387414886087966

namespace A128782

/-- `n²/tan(acot(4))^n` -/
def P14749387414886087966.Spec : Prop :=
  ∀ n, P14749387414886087966.a n = (A128782 n : ℝ)

end A128782

/-! ## A128782.P10242267889568025454

`(n*record[2*T(n-1,k-1)])²` with `a(0)=1`
-/

namespace A128782.P10242267889568025454
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) ^ 2

end

end A128782.P10242267889568025454

namespace A128782

/-- `(n*record[2*T(n-1,k-1)])²` -/
def P10242267889568025454.Spec : Prop :=
  ∀ n, (P10242267889568025454.a n : ℤ) = A128782 n

end A128782

/-! ## A128782.P8580425306150594262

`∑{#}[n, n*C(n, #)]²`
-/

namespace A128782.P8580425306150594262
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), n * Nat.choose n k) ^ 2

end

end A128782.P8580425306150594262

namespace A128782

/-- `∑{#}[n, n*C(n, #)]²` -/
def P8580425306150594262.Spec : Prop :=
  ∀ n, (P8580425306150594262.a n : ℤ) = A128782 n

end A128782

/-! ## A128782.P16805676488965295201

`lcm(2, n^2*4^n)`
-/

namespace A128782.P16805676488965295201
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (n ^ 2 * 4 ^ n)

end

end A128782.P16805676488965295201

namespace A128782

/-- `lcm(2, n^2*4^n)` -/
def P16805676488965295201.Spec : Prop :=
  ∀ n, (P16805676488965295201.a n : ℤ) = A128782 n

end A128782

/-! ## A128782.P2669415629179024874

`(record[2^col(n)]*n)^2`
-/

namespace A128782.P2669415629179024874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.triCol n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * n) ^ 2

end

end A128782.P2669415629179024874

namespace A128782

/-- `(record[2^col(n)]*n)^2` -/
def P2669415629179024874.Spec : Prop :=
  ∀ n, (P2669415629179024874.a n : ℤ) = A128782 n

end A128782

/-! ## A128782.P3145524806460301492

`fp[sqrt(n+1)]/4^-n`
-/

namespace A128782.P3145524806460301492
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n + 1 : ℝ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0 : ℚ) / (4 : ℚ) ^ (-(n : ℤ) : ℤ)

end

end A128782.P3145524806460301492

namespace A128782

/-- `fp[sqrt(n+1)]/4^-n` -/
def P3145524806460301492.Spec : Prop :=
  ∀ n, P3145524806460301492.a n = (A128782 n : ℚ)

end A128782

/-! ## A128782.P647274803460055869

`and(4^n*n*n, -n)`
-/

namespace A128782.P647274803460055869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (4 ^ n * n * n : ℤ) (-(n : ℤ))

end

end A128782.P647274803460055869

namespace A128782

/-- `and(4^n*n*n, -n)` -/
def P647274803460055869.Spec : Prop :=
  ∀ n, P647274803460055869.a n = A128782 n

end A128782

/-! ## A128782.P2887816269864072956

`(n*∏[-a(n-1)])²` with `a(0)=1, a(1)=2`
-/

namespace A128782.P2887816269864072956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * (∏ j ∈ Finset.range (n + 1), f1 j)) ^ 2

end

end A128782.P2887816269864072956

namespace A128782

/-- `(n*∏[-a(n-1)])²` -/
def P2887816269864072956.Spec : Prop :=
  ∀ n, P2887816269864072956.a n = A128782 n

end A128782

/-! ## A128782.P17547004732148444131

`(∑[2*a(n-1)]*n)²` with `a(0)=1, a(1)=1`
-/

namespace A128782.P17547004732148444131
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j) * n) ^ 2

end

end A128782.P17547004732148444131

namespace A128782

/-- `(∑[2*a(n-1)]*n)²` -/
def P17547004732148444131.Spec : Prop :=
  ∀ n, (P17547004732148444131.a n : ℤ) = A128782 n

end A128782

/-! ## A128782.P2361134268773717363

`(n*Δ[2*a(n-1)])²` with `a(0)=0, a(1)=2`
-/

namespace A128782.P2361134268773717363
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))) ^ 2

end

end A128782.P2361134268773717363

namespace A128782

/-- `(n*Δ[2*a(n-1)])²` -/
def P2361134268773717363.Spec : Prop :=
  ∀ n, P2361134268773717363.a n = A128782 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2361134268773717363.correct : P2361134268773717363.Spec := by
  sequence_tactic Tactics.keepers_merged [A128782] [A128782.P2361134268773717363.f1, A128782.P2361134268773717363.a, A128782.P8267303298175215525.a] []

end A128782

/-! ## A128782.P10547529485062767309

`4^n*∑[a(n-1)+2]` with `a(0)=0, a(1)=1`
-/

namespace A128782.P10547529485062767309
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A128782.P10547529485062767309

namespace A128782

/-- `4^n*∑[a(n-1)+2]` -/
def P10547529485062767309.Spec : Prop :=
  ∀ n, (P10547529485062767309.a n : ℤ) = A128782 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10547529485062767309.correct : P10547529485062767309.Spec := by
  sequence_tactic Tactics.keepers_merged [A128782] [A128782.P10547529485062767309.f1, A128782.P10547529485062767309.a, A128782.P8267303298175215525.a] []

end A128782

/-! ## A128782.P13683718237471146403

`∑{#}[n, n*C(n, #)*3^#*n]`
-/

namespace A128782.P13683718237471146403
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), n * Nat.choose n k * 3 ^ k * n

end

end A128782.P13683718237471146403

namespace A128782

/-- `∑{#}[n, n*C(n, #)*3^#*n]` -/
def P13683718237471146403.Spec : Prop :=
  ∀ n, (P13683718237471146403.a n : ℤ) = A128782 n

end A128782

/-! ## A128782.P5905367676889333051

`n²/4^(gcd(n, n+1)-(n+1))`
-/

namespace A128782.P5905367676889333051
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℚ) / (4 : ℚ) ^ ((Nat.gcd n (n + 1) : ℤ) - (n + 1 : ℤ) : ℤ)

end

end A128782.P5905367676889333051

namespace A128782

/-- `n²/4^(gcd(n, n+1)-(n+1))` -/
def P5905367676889333051.Spec : Prop :=
  ∀ n, P5905367676889333051.a n = (A128782 n : ℚ)

/-- Found by the tactic `unfold_simp`. -/
theorem P5905367676889333051.correct : P5905367676889333051.Spec := by
  intro n
  simp only [A128782, Nat.add_sub_cancel, A128782.P5905367676889333051.a, A128782.P8267303298175215525.a, SequenceMachineLib.memo_apply]
  try simp

end A128782

/-! ## A128782.P16320013664441355149

`a(n-1)/((n-1)/(2*n))²` with `a(0)=0, a(1)=4`
-/

namespace A128782.P16320013664441355149
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 4] fun n a =>
  a (n - 1) / (((n : ℤ) - 1 : ℚ) / (2 * n : ℚ)) ^ 2

end

end A128782.P16320013664441355149

namespace A128782

/-- `a(n-1)/((n-1)/(2*n))²` -/
def P16320013664441355149.Spec : Prop :=
  ∀ n, P16320013664441355149.a n = (A128782 n : ℚ)

end A128782

/-! ## A128782.P15211738605133404899

`A036289(n)²`
-/

namespace A128782.P15211738605133404899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036289 n ^ 2

end

end A128782.P15211738605133404899

namespace A128782

/-- `A036289(n)²` -/
def P15211738605133404899.Spec : Prop :=
  ∀ n, P15211738605133404899.a n = A128782 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15211738605133404899.correct : P15211738605133404899.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128782] [A128782.P15211738605133404899.a, A128782.P8267303298175215525.a] [A036289, A036289.P13525419631139213940.a]

end A128782

/-! ## A128782.P14590884914861227703

`A168251(2*n)`
-/

namespace A128782.P14590884914861227703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168251 (2 * n)

end

end A128782.P14590884914861227703

namespace A128782

/-- `A168251(2*n)` -/
def P14590884914861227703.Spec : Prop :=
  ∀ n, P14590884914861227703.a n = A128782 n

end A128782

/-! ## A128782.P14391649685383069967

`A097064(n+1)²`
-/

namespace A128782.P14391649685383069967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097064 (n + 1) ^ 2

end

end A128782.P14391649685383069967

namespace A128782

/-- `A097064(n+1)²` -/
def P14391649685383069967.Spec : Prop :=
  ∀ n, P14391649685383069967.a n = A128782 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14391649685383069967.correct : P14391649685383069967.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128782] [A128782.P14391649685383069967.a, A128782.P8267303298175215525.a] [A097064, A097064.P2572803576421402787.a]

end A128782

/-! ## A128782.P5303807604302637432

`A093968(2*n)²`
-/

namespace A128782.P5303807604302637432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093968 (2 * n) ^ 2

end

end A128782.P5303807604302637432

namespace A128782

/-- `A093968(2*n)²` -/
def P5303807604302637432.Spec : Prop :=
  ∀ n, P5303807604302637432.a n = A128782 n

end A128782

/-!
# A128783: Numbers whose square is a nontrivial concatenation of other squares.

The programs for A128783, there is no canonical definition to state claims against.
-/

/-! ## A128783.P15028793218930464821

`sqrt(A019547(1+n))`
-/

namespace A128783.P15028793218930464821
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A019547 (1 + n) : ℝ)

end

end A128783.P15028793218930464821

/-! ## A128783.P11630262522450200717

`root(A019547(n+1), 2)`
-/

namespace A128783.P11630262522450200717
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A019547 (n + 1) : ℝ) ^ (1 / (2 : ℝ))

end

end A128783.P11630262522450200717

/-! ## A128783.P15706322771425281858

`A056926(A019547(n+1))`
-/

namespace A128783.P15706322771425281858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (A019547 (n + 1)).toNat

end

end A128783.P15706322771425281858

/-! ## A128783.P6124935400835720267

`A018851(A019547(n+1))`
-/

namespace A128783.P6124935400835720267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018851 (A019547 (n + 1)).toNat

end

end A128783.P6124935400835720267

/-! ## A128783.P370503098587908331

`A000188(A019547(n+1))`
-/

namespace A128783.P370503098587908331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000188 (A019547 (n + 1)).toNat

end

end A128783.P370503098587908331

/-!
# A128784: a(n) = n^2*5^n.

The programs for A128784, the canonical program `A128784.P7871800214283789235` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128784 has offset 0).

The definition of A128784 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²*5^n` (program `A128784.P7871800214283789235`, by `A128784.P7871800214283789235.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A128784.P7871800214283789235

`n²*5^n`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A128784

/-- `n²*5^n` -/
def P7871800214283789235.Spec : Prop :=
  ∀ n, (P7871800214283789235.a n : ℤ) = A128784 n

theorem P7871800214283789235.correct : P7871800214283789235.Spec := by
  intro n
  simp only [A128784]

end A128784

/-! ## A128784.P3948689789508000579

`15*a(n-1)-75*a(n-2)+125*a(n-3)` with `a(0)=0, a(1)=5, a(2)=100`
-/

namespace A128784.P3948689789508000579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 5, 100] fun n a =>
  15 * a (n - 1) - 75 * a (n - 2) + 125 * a (n - 3)

end

end A128784.P3948689789508000579

namespace A128784

/-- `15*a(n-1)-75*a(n-2)+125*a(n-3)` -/
def P3948689789508000579.Spec : Prop :=
  ∀ n, P3948689789508000579.a n = A128784 n

/-- Found by the tactic `recursion_induction`. -/
theorem P3948689789508000579.correct : P3948689789508000579.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A128784, Nat.add_sub_cancel, A128784.P3948689789508000579.a, A128784.P7871800214283789235.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A128784, Nat.add_sub_cancel, A128784.P3948689789508000579.a, A128784.P7871800214283789235.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A128784

/-! ## A128784.P15115018399416194227

`ogf((5x+25x^2)/(1-15x+75x^2-125x^3))`
-/

namespace A128784.P15115018399416194227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5, 25] [1, -15, 75, -125] n

end

end A128784.P15115018399416194227

namespace A128784

/-- `ogf((5x+25x^2)/(1-15x+75x^2-125x^3))` -/
def P15115018399416194227.Spec : Prop :=
  ∀ n, P15115018399416194227.a n = A128784 n

/-- Found by the tactic `generating_function`. -/
theorem P15115018399416194227.correct : P15115018399416194227.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A128784, Nat.add_sub_cancel, A128784.P15115018399416194227.a, A128784.P7871800214283789235.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A128784

/-! ## A128784.P11232274259825703052

`(n/cos(atan(2))^n)²`
-/

namespace A128784.P11232274259825703052
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((n : ℝ) / Real.cos (Real.arctan (2 : ℝ)) ^ n) ^ 2

end

end A128784.P11232274259825703052

namespace A128784

/-- `(n/cos(atan(2))^n)²` -/
def P11232274259825703052.Spec : Prop :=
  ∀ n, P11232274259825703052.a n = (A128784 n : ℝ)

end A128784

/-! ## A128784.P4283561216171683922

`(n/sin(acot(2))^n)²`
-/

namespace A128784.P4283561216171683922
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((n : ℝ) / Real.sin (SequenceMachineLib.acot (2 : ℝ)) ^ n) ^ 2

end

end A128784.P4283561216171683922

namespace A128784

/-- `(n/sin(acot(2))^n)²` -/
def P4283561216171683922.Spec : Prop :=
  ∀ n, P4283561216171683922.a n = (A128784 n : ℝ)

end A128784

/-! ## A128784.P18312831817581700234

`lcm(5, n*n*5^n)`
-/

namespace A128784.P18312831817581700234
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 5 (n * n * 5 ^ n)

end

end A128784.P18312831817581700234

namespace A128784

/-- `lcm(5, n*n*5^n)` -/
def P18312831817581700234.Spec : Prop :=
  ∀ n, (P18312831817581700234.a n : ℤ) = A128784 n

end A128784

/-! ## A128784.P17959522719214493474

`or(5^n*n*n, char[1])`
-/

namespace A128784.P17959522719214493474
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (5 ^ n * n * n) (if ∃ j, f1 j = n then 1 else 0)

end

end A128784.P17959522719214493474

namespace A128784

/-- `or(5^n*n*n, char[1])` -/
def P17959522719214493474.Spec : Prop :=
  ∀ n, (P17959522719214493474.a n : ℤ) = A128784 n

end A128784

/-! ## A128784.P760334649364334218

`fp[sqrt(n+1)]/5^-n`
-/

namespace A128784.P760334649364334218
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n + 1 : ℝ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0 : ℚ) / (5 : ℚ) ^ (-(n : ℤ) : ℤ)

end

end A128784.P760334649364334218

namespace A128784

/-- `fp[sqrt(n+1)]/5^-n` -/
def P760334649364334218.Spec : Prop :=
  ∀ n, P760334649364334218.a n = (A128784 n : ℚ)

end A128784

/-! ## A128784.P8343885807540699182

`xor(2, n*n*5^n+2)`
-/

namespace A128784.P8343885807540699182
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (n * (n * 5 ^ n) + 2)

end

end A128784.P8343885807540699182

namespace A128784

/-- `xor(2, n*n*5^n+2)` -/
def P8343885807540699182.Spec : Prop :=
  ∀ n, (P8343885807540699182.a n : ℤ) = A128784 n

end A128784

/-! ## A128784.P4842353812948233362

`n²*∑[5*a(n-1)]` with `a(0)=1, a(1)=4`
-/

namespace A128784.P4842353812948233362
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  5 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A128784.P4842353812948233362

namespace A128784

/-- `n²*∑[5*a(n-1)]` -/
def P4842353812948233362.Spec : Prop :=
  ∀ n, (P4842353812948233362.a n : ℤ) = A128784 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4842353812948233362.correct : P4842353812948233362.Spec := by
  sequence_tactic Tactics.keepers_merged [A128784] [A128784.P4842353812948233362.f1, A128784.P4842353812948233362.a, A128784.P7871800214283789235.a] []

end A128784

/-! ## A128784.P17124253358045456368

`5^n*∑[a(n-1)+2]` with `a(0)=0, a(1)=1`
-/

namespace A128784.P17124253358045456368
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 ^ n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A128784.P17124253358045456368

namespace A128784

/-- `5^n*∑[a(n-1)+2]` -/
def P17124253358045456368.Spec : Prop :=
  ∀ n, (P17124253358045456368.a n : ℤ) = A128784 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17124253358045456368.correct : P17124253358045456368.Spec := by
  sequence_tactic Tactics.keepers_merged [A128784] [A128784.P17124253358045456368.f1, A128784.P17124253358045456368.a, A128784.P7871800214283789235.a] []

end A128784

/-! ## A128784.P3088840892028222462

`n²/5^(gcd(n, n+1)-(n+1))`
-/

namespace A128784.P3088840892028222462
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℚ) / (5 : ℚ) ^ ((Nat.gcd n (n + 1) : ℤ) - (n + 1 : ℤ) : ℤ)

end

end A128784.P3088840892028222462

namespace A128784

/-- `n²/5^(gcd(n, n+1)-(n+1))` -/
def P3088840892028222462.Spec : Prop :=
  ∀ n, P3088840892028222462.a n = (A128784 n : ℚ)

/-- Found by the tactic `unfold_simp`. -/
theorem P3088840892028222462.correct : P3088840892028222462.Spec := by
  intro n
  simp only [A128784, Nat.add_sub_cancel, A128784.P3088840892028222462.a, A128784.P7871800214283789235.a, SequenceMachineLib.memo_apply]
  try simp

end A128784

/-! ## A128784.P7600187019358570227

`n*A050916(n)-n`
-/

namespace A128784.P7600187019358570227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A050916 n - (n : ℤ)

end

end A128784.P7600187019358570227

namespace A128784

/-- `n*A050916(n)-n` -/
def P7600187019358570227.Spec : Prop :=
  ∀ n, P7600187019358570227.a n = A128784 n

/-- Found by the tactic `unfold_references`. -/
theorem P7600187019358570227.correct : P7600187019358570227.Spec := by
  intro n
  simp only [A128784, Nat.add_sub_cancel, A128784.P7600187019358570227.a, A128784.P7871800214283789235.a, A050916, A050916.P966275114646513705.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128784

/-! ## A128784.P456458129481089629

`n²*A020729(n)/2`
-/

namespace A128784.P456458129481089629
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) * A020729 n : ℚ) / 2

end

end A128784.P456458129481089629

namespace A128784

/-- `n²*A020729(n)/2` -/
def P456458129481089629.Spec : Prop :=
  ∀ n, P456458129481089629.a n = (A128784 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P456458129481089629.correct : P456458129481089629.Spec := by
  intro n
  simp only [A128784, Nat.add_sub_cancel, A128784.P456458129481089629.a, A128784.P7871800214283789235.a, A020729, A020729.P10295770726716872561.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128784

/-! ## A128784.P2706978410143255872

`n²/5^A001489(n)`
-/

namespace A128784.P2706978410143255872
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℚ) / (5 : ℚ) ^ (A001489 n : ℤ)

end

end A128784.P2706978410143255872

namespace A128784

/-- `n²/5^A001489(n)` -/
def P2706978410143255872.Spec : Prop :=
  ∀ n, P2706978410143255872.a n = (A128784 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2706978410143255872.correct : P2706978410143255872.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128784] [A128784.P2706978410143255872.a, A128784.P7871800214283789235.a] [A001489, A001489.P15233530513763566776.a]

end A128784

/-! ## A128784.P15469675684769633318

`n²*A095687(n+1)/2`
-/

namespace A128784.P15469675684769633318
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) * A095687 (n + 1) : ℚ) / 2

end

end A128784.P15469675684769633318

namespace A128784

/-- `n²*A095687(n+1)/2` -/
def P15469675684769633318.Spec : Prop :=
  ∀ n, P15469675684769633318.a n = (A128784 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15469675684769633318.correct : P15469675684769633318.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128784] [A128784.P15469675684769633318.a, A128784.P7871800214283789235.a] [A095687, A095687.P17670697872552555818.a]

end A128784

/-! ## A128784.P566489473903434624

`n*A004277(n)*5^n/2`
-/

namespace A128784.P566489473903434624
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A004277 n * (5 ^ n : ℤ) : ℚ) / 2

end

end A128784.P566489473903434624

namespace A128784

/-- `n*A004277(n)*5^n/2` -/
def P566489473903434624.Spec : Prop :=
  ∀ n, P566489473903434624.a n = (A128784 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P566489473903434624.correct : P566489473903434624.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128784] [A128784.P566489473903434624.a, A128784.P7871800214283789235.a] [A004277, A004277.P16884561295845951342.a]

end A128784

/-! ## A128784.P6397685436094671070

`char[A307009(n+1)]+n*n*5^n`
-/

namespace A128784.P6397685436094671070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307009 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = (n : ℤ) then 1 else 0) + n * (n * 5 ^ n)

end

end A128784.P6397685436094671070

namespace A128784

/-- `char[A307009(n+1)]+n*n*5^n` -/
def P6397685436094671070.Spec : Prop :=
  ∀ n, (P6397685436094671070.a n : ℤ) = A128784 n

end A128784

/-! ## A128784.P12448918626366296499

`A116156(n)+A116156(n)/A001478(n+1)`
-/

namespace A128784.P12448918626366296499
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A116156 n : ℚ) + (A116156 n : ℚ) / (A001478 (n + 1) : ℚ)

end

end A128784.P12448918626366296499

namespace A128784

/-- `A116156(n)+A116156(n)/A001478(n+1)` -/
def P12448918626366296499.Spec : Prop :=
  ∀ n, P12448918626366296499.a n = (A128784 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12448918626366296499.correct : P12448918626366296499.Spec := by
  intro n
  simp only [A128784, Nat.add_sub_cancel, A128784.P12448918626366296499.a, A128784.P7871800214283789235.a, A001478, A001478.P11279598861711037921.a, A116156, A116156.P10198225265451884607.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128784

/-! ## A128784.P8913652621415965674

`A129005(n)/(n+1)`
-/

namespace A128784.P8913652621415965674
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129005 n : ℚ) / (n + 1 : ℚ)

end

end A128784.P8913652621415965674

namespace A128784

/-- `A129005(n)/(n+1)` -/
def P8913652621415965674.Spec : Prop :=
  ∀ n, P8913652621415965674.a n = (A128784 n : ℚ)

end A128784

/-!
# A128785: a(n) = n^2*6^n.

The programs for A128785, the canonical program `A128785.P13046394259781789652` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128785 has offset 0).

The definition of A128785 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²*6^n` (program `A128785.P13046394259781789652`, by `A128785.P13046394259781789652.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A128785.P13046394259781789652

`n²*6^n`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A128785

/-- `n²*6^n` -/
def P13046394259781789652.Spec : Prop :=
  ∀ n, (P13046394259781789652.a n : ℤ) = A128785 n

theorem P13046394259781789652.correct : P13046394259781789652.Spec := by
  intro n
  simp only [A128785]

end A128785

/-! ## A128785.P1874530800654781249

`ogf((6x+36x^2)/(1-18x+108x^2-216x^3))`
-/

namespace A128785.P1874530800654781249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6, 36] [1, -18, 108, -216] n

end

end A128785.P1874530800654781249

namespace A128785

/-- `ogf((6x+36x^2)/(1-18x+108x^2-216x^3))` -/
def P1874530800654781249.Spec : Prop :=
  ∀ n, P1874530800654781249.a n = A128785 n

/-- Found by the tactic `generating_function`. -/
theorem P1874530800654781249.correct : P1874530800654781249.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A128785, Nat.add_sub_cancel, A128785.P1874530800654781249.a, A128785.P13046394259781789652.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A128785

/-! ## A128785.P12380787764168714653

`18*a(n-1)-108*a(n-2)+216*a(n-3)` with `a(0)=0, a(1)=6, a(2)=144`
-/

namespace A128785.P12380787764168714653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 6, 144] fun n a =>
  18 * a (n - 1) - 108 * a (n - 2) + 216 * a (n - 3)

end

end A128785.P12380787764168714653

namespace A128785

/-- `18*a(n-1)-108*a(n-2)+216*a(n-3)` -/
def P12380787764168714653.Spec : Prop :=
  ∀ n, P12380787764168714653.a n = A128785 n

/-- Found by the tactic `recursion_induction`. -/
theorem P12380787764168714653.correct : P12380787764168714653.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A128785, Nat.add_sub_cancel, A128785.P12380787764168714653.a, A128785.P13046394259781789652.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A128785, Nat.add_sub_cancel, A128785.P12380787764168714653.a, A128785.P13046394259781789652.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A128785

/-! ## A128785.P4655707131396817178

`lcm(2, n*6^n*n)`
-/

namespace A128785.P4655707131396817178
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (n * 6 ^ n * n)

end

end A128785.P4655707131396817178

namespace A128785

/-- `lcm(2, n*6^n*n)` -/
def P4655707131396817178.Spec : Prop :=
  ∀ n, (P4655707131396817178.a n : ℤ) = A128785 n

end A128785

/-! ## A128785.P10299275025708637605

`xor(n, n*(n*6^n+1))`
-/

namespace A128785.P10299275025708637605
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (n * (n * 6 ^ n + 1))

end

end A128785.P10299275025708637605

namespace A128785

/-- `xor(n, n*(n*6^n+1))` -/
def P10299275025708637605.Spec : Prop :=
  ∀ n, (P10299275025708637605.a n : ℤ) = A128785 n

end A128785

/-! ## A128785.P12347879314997982846

`n²*∑[6*a(n-1)]` with `a(0)=1, a(1)=5`
-/

namespace A128785.P12347879314997982846
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  6 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A128785.P12347879314997982846

namespace A128785

/-- `n²*∑[6*a(n-1)]` -/
def P12347879314997982846.Spec : Prop :=
  ∀ n, (P12347879314997982846.a n : ℤ) = A128785 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12347879314997982846.correct : P12347879314997982846.Spec := by
  sequence_tactic Tactics.keepers_merged [A128785] [A128785.P12347879314997982846.f1, A128785.P12347879314997982846.a, A128785.P13046394259781789652.a] []

end A128785

/-! ## A128785.P6899053712984818847

`n*A050917(n)-n`
-/

namespace A128785.P6899053712984818847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A050917 n - (n : ℤ)

end

end A128785.P6899053712984818847

namespace A128785

/-- `n*A050917(n)-n` -/
def P6899053712984818847.Spec : Prop :=
  ∀ n, P6899053712984818847.a n = A128785 n

/-- Found by the tactic `unfold_references`. -/
theorem P6899053712984818847.correct : P6899053712984818847.Spec := by
  intro n
  simp only [A128785, Nat.add_sub_cancel, A128785.P6899053712984818847.a, A128785.P13046394259781789652.a, A050917, A050917.P3700556668548926092.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128785

/-! ## A128785.P16284120850566264129

`n²+n²*A024062(n)`
-/

namespace A128785.P16284120850566264129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + (n ^ 2 : ℤ) * A024062 n

end

end A128785.P16284120850566264129

namespace A128785

/-- `n²+n²*A024062(n)` -/
def P16284120850566264129.Spec : Prop :=
  ∀ n, P16284120850566264129.a n = A128785 n

/-- Found by the tactic `unfold_references`. -/
theorem P16284120850566264129.correct : P16284120850566264129.Spec := by
  intro n
  simp only [A128785, Nat.add_sub_cancel, A128785.P16284120850566264129.a, A128785.P13046394259781789652.a, A024062, A024062.P10607984613619163046.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128785

/-! ## A128785.P7105619353614611210

`n²*A062394(n)-n²`
-/

namespace A128785.P7105619353614611210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A062394 n - (n ^ 2 : ℤ)

end

end A128785.P7105619353614611210

namespace A128785

/-- `n²*A062394(n)-n²` -/
def P7105619353614611210.Spec : Prop :=
  ∀ n, P7105619353614611210.a n = A128785 n

/-- Found by the tactic `unfold_references`. -/
theorem P7105619353614611210.correct : P7105619353614611210.Spec := by
  intro n
  simp only [A128785, Nat.add_sub_cancel, A128785.P7105619353614611210.a, A128785.P13046394259781789652.a, A062394, A062394.P9863555022327054882.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128785

/-! ## A128785.P10597789414824853350

`A002064(n)*A036290(n)-A036290(n)`
-/

namespace A128785.P10597789414824853350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002064 n * A036290 n - A036290 n

end

end A128785.P10597789414824853350

namespace A128785

/-- `A002064(n)*A036290(n)-A036290(n)` -/
def P10597789414824853350.Spec : Prop :=
  ∀ n, P10597789414824853350.a n = A128785 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10597789414824853350.correct : P10597789414824853350.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128785] [A128785.P10597789414824853350.a, A128785.P13046394259781789652.a] [A002064, A002064.P16424863031535762998.a, A036290, A036290.P13464595081009669665.a]

end A128785

/-! ## A128785.P14724356519374044400

`n²*A000400(n+1)/6`
-/

namespace A128785.P14724356519374044400
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) * A000400 (n + 1) : ℚ) / 6

end

end A128785.P14724356519374044400

namespace A128785

/-- `n²*A000400(n+1)/6` -/
def P14724356519374044400.Spec : Prop :=
  ∀ n, P14724356519374044400.a n = (A128785 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14724356519374044400.correct : P14724356519374044400.Spec := by
  intro n
  simp only [A128785, Nat.add_sub_cancel, A128785.P14724356519374044400.a, A128785.P13046394259781789652.a, A000400, A000400.P10889281521385558416.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128785

/-! ## A128785.P7191154763685609517

`A000400(n)*A001105(n)/2`
-/

namespace A128785.P7191154763685609517
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000400 n * A001105 n : ℚ) / 2

end

end A128785.P7191154763685609517

namespace A128785

/-- `A000400(n)*A001105(n)/2` -/
def P7191154763685609517.Spec : Prop :=
  ∀ n, P7191154763685609517.a n = (A128785 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7191154763685609517.correct : P7191154763685609517.Spec := by
  intro n
  simp only [A128785, Nat.add_sub_cancel, A128785.P7191154763685609517.a, A128785.P13046394259781789652.a, A000400, A000400.P10889281521385558416.a, A001105, A001105.P6098599260439307493.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128785

/-!
# A128786: a(n) = n^2*7^n.

The programs for A128786, the canonical program `A128786.P9666995029026690429` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128786 has offset 0).

The definition of A128786 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²*7^n` (program `A128786.P9666995029026690429`, by `A128786.P9666995029026690429.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A128786.P9666995029026690429

`n²*7^n`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A128786

/-- `n²*7^n` -/
def P9666995029026690429.Spec : Prop :=
  ∀ n, (P9666995029026690429.a n : ℤ) = A128786 n

theorem P9666995029026690429.correct : P9666995029026690429.Spec := by
  intro n
  simp only [A128786]

end A128786

/-! ## A128786.P12005622512593624214

`ogf((7x+49x^2)/(1-21x+147x^2-343x^3))`
-/

namespace A128786.P12005622512593624214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 7, 49] [1, -21, 147, -343] n

end

end A128786.P12005622512593624214

namespace A128786

/-- `ogf((7x+49x^2)/(1-21x+147x^2-343x^3))` -/
def P12005622512593624214.Spec : Prop :=
  ∀ n, P12005622512593624214.a n = A128786 n

/-- Found by the tactic `generating_function`. -/
theorem P12005622512593624214.correct : P12005622512593624214.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A128786, Nat.add_sub_cancel, A128786.P12005622512593624214.a, A128786.P9666995029026690429.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A128786

/-! ## A128786.P2188799520610905570

`21*a(n-1)-147*a(n-2)+343*a(n-3)` with `a(0)=0, a(1)=7, a(2)=196`
-/

namespace A128786.P2188799520610905570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 7, 196] fun n a =>
  21 * a (n - 1) - 147 * a (n - 2) + 343 * a (n - 3)

end

end A128786.P2188799520610905570

namespace A128786

/-- `21*a(n-1)-147*a(n-2)+343*a(n-3)` -/
def P2188799520610905570.Spec : Prop :=
  ∀ n, P2188799520610905570.a n = A128786 n

/-- Found by the tactic `recursion_induction`. -/
theorem P2188799520610905570.correct : P2188799520610905570.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A128786, Nat.add_sub_cancel, A128786.P2188799520610905570.a, A128786.P9666995029026690429.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A128786, Nat.add_sub_cancel, A128786.P2188799520610905570.a, A128786.P9666995029026690429.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A128786

/-! ## A128786.P13727415372534348323

`lcm(n, n*n*7^n)`
-/

namespace A128786.P13727415372534348323
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm n (n * (n * 7 ^ n))

end

end A128786.P13727415372534348323

namespace A128786

/-- `lcm(n, n*n*7^n)` -/
def P13727415372534348323.Spec : Prop :=
  ∀ n, (P13727415372534348323.a n : ℤ) = A128786 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P13727415372534348323.correct : P13727415372534348323.Spec := by
  intro n
  simp only [A128786, Nat.add_sub_cancel, A128786.P13727415372534348323.a, A128786.P9666995029026690429.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A128786

/-! ## A128786.P1611947844297687340

`n²*∑[7*a(n-1)]` with `a(0)=1, a(1)=6`
-/

namespace A128786.P1611947844297687340
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 6] fun n f1 =>
  7 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A128786.P1611947844297687340

namespace A128786

/-- `n²*∑[7*a(n-1)]` -/
def P1611947844297687340.Spec : Prop :=
  ∀ n, (P1611947844297687340.a n : ℤ) = A128786 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1611947844297687340.correct : P1611947844297687340.Spec := by
  sequence_tactic Tactics.keepers_merged [A128786] [A128786.P1611947844297687340.f1, A128786.P1611947844297687340.a, A128786.P9666995029026690429.a] []

end A128786

/-! ## A128786.P9461467677829118804

`∑{#}[n, n*C(n, #)*3^#*n*2^#]`
-/

namespace A128786.P9461467677829118804
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), n * Nat.choose n k * 3 ^ k * n * 2 ^ k

end

end A128786.P9461467677829118804

namespace A128786

/-- `∑{#}[n, n*C(n, #)*3^#*n*2^#]` -/
def P9461467677829118804.Spec : Prop :=
  ∀ n, (P9461467677829118804.a n : ℤ) = A128786 n

end A128786

/-! ## A128786.P16801687774409674764

`n*A050919(n)-n`
-/

namespace A128786.P16801687774409674764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A050919 n - (n : ℤ)

end

end A128786.P16801687774409674764

namespace A128786

/-- `n*A050919(n)-n` -/
def P16801687774409674764.Spec : Prop :=
  ∀ n, P16801687774409674764.a n = A128786 n

/-- Found by the tactic `unfold_references`. -/
theorem P16801687774409674764.correct : P16801687774409674764.Spec := by
  intro n
  simp only [A128786, Nat.add_sub_cancel, A128786.P16801687774409674764.a, A128786.P9666995029026690429.a, A050919, A050919.P18278914643895436143.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128786

/-! ## A128786.P17679848359538634394

`n²/7^A001489(n)`
-/

namespace A128786.P17679848359538634394
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℚ) / (7 : ℚ) ^ (A001489 n : ℤ)

end

end A128786.P17679848359538634394

namespace A128786

/-- `n²/7^A001489(n)` -/
def P17679848359538634394.Spec : Prop :=
  ∀ n, P17679848359538634394.a n = (A128786 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17679848359538634394.correct : P17679848359538634394.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128786] [A128786.P17679848359538634394.a, A128786.P9666995029026690429.a] [A001489, A001489.P15233530513763566776.a]

end A128786

/-! ## A128786.P785719463030592396

`n*(A036293(n)+1)-n`
-/

namespace A128786.P785719463030592396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A036293 n + 1) - (n : ℤ)

end

end A128786.P785719463030592396

namespace A128786

/-- `n*(A036293(n)+1)-n` -/
def P785719463030592396.Spec : Prop :=
  ∀ n, P785719463030592396.a n = A128786 n

/-- Found by the tactic `unfold_references`. -/
theorem P785719463030592396.correct : P785719463030592396.Spec := by
  intro n
  simp only [A128786, Nat.add_sub_cancel, A128786.P785719463030592396.a, A128786.P9666995029026690429.a, A036293, A036293.P8879774288884538033.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128786

/-! ## A128786.P16612605150048692834

`n²+n²*A024075(n)`
-/

namespace A128786.P16612605150048692834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + (n ^ 2 : ℤ) * A024075 n

end

end A128786.P16612605150048692834

namespace A128786

/-- `n²+n²*A024075(n)` -/
def P16612605150048692834.Spec : Prop :=
  ∀ n, P16612605150048692834.a n = A128786 n

/-- Found by the tactic `unfold_references`. -/
theorem P16612605150048692834.correct : P16612605150048692834.Spec := by
  intro n
  simp only [A128786, Nat.add_sub_cancel, A128786.P16612605150048692834.a, A128786.P9666995029026690429.a, A024075, A024075.P909197775632093808.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128786

/-! ## A128786.P1649639725110225921

`n²*A034491(n)-n²`
-/

namespace A128786.P1649639725110225921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A034491 n - (n ^ 2 : ℤ)

end

end A128786.P1649639725110225921

namespace A128786

/-- `n²*A034491(n)-n²` -/
def P1649639725110225921.Spec : Prop :=
  ∀ n, P1649639725110225921.a n = A128786 n

/-- Found by the tactic `unfold_references`. -/
theorem P1649639725110225921.correct : P1649639725110225921.Spec := by
  intro n
  simp only [A128786, Nat.add_sub_cancel, A128786.P1649639725110225921.a, A128786.P9666995029026690429.a, A034491, A034491.P8360530145105108237.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128786

/-! ## A128786.P7607808165841787071

`n²*A109808(n+1)/2`
-/

namespace A128786.P7607808165841787071
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) * A109808 (n + 1) : ℚ) / 2

end

end A128786.P7607808165841787071

namespace A128786

/-- `n²*A109808(n+1)/2` -/
def P7607808165841787071.Spec : Prop :=
  ∀ n, P7607808165841787071.a n = (A128786 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7607808165841787071.correct : P7607808165841787071.Spec := by
  intro n
  simp only [A128786, Nat.add_sub_cancel, A128786.P7607808165841787071.a, A128786.P9666995029026690429.a, A109808, A109808.P10761423487218282710.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128786

/-! ## A128786.P135457025825665793

`(A109613(2*n)-1)*n*7^n/2`
-/

namespace A128786.P135457025825665793
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A109613 (2 * n) - 1) * (n * 7 ^ n : ℤ) : ℚ) / 2

end

end A128786.P135457025825665793

namespace A128786

/-- `(A109613(2*n)-1)*n*7^n/2` -/
def P135457025825665793.Spec : Prop :=
  ∀ n, P135457025825665793.a n = (A128786 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P135457025825665793.correct : P135457025825665793.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128786] [A128786.P135457025825665793.a, A128786.P9666995029026690429.a] [A109613, A109613.P11033607296544520888.a]

end A128786

/-! ## A128786.P8911737927175097326

`n²*A208704(n+1)/4`
-/

namespace A128786.P8911737927175097326
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) * A208704 (n + 1) : ℚ) / 4

end

end A128786.P8911737927175097326

namespace A128786

/-- `n²*A208704(n+1)/4` -/
def P8911737927175097326.Spec : Prop :=
  ∀ n, P8911737927175097326.a n = (A128786 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8911737927175097326.correct : P8911737927175097326.Spec := by
  intro n
  simp only [A128786, Nat.add_sub_cancel, A128786.P8911737927175097326.a, A128786.P9666995029026690429.a, A208704, A208704.P8210822804906090689.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128786

/-!
# A128787: a(n) = n^2*8^n.

The programs for A128787, the canonical program `A128787.P2077013603776167473` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128787 has offset 0).

The definition of A128787 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²*8^n` (program `A128787.P2077013603776167473`, by `A128787.P2077013603776167473.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A128787.P2077013603776167473

`n²*8^n`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A128787

/-- `n²*8^n` -/
def P2077013603776167473.Spec : Prop :=
  ∀ n, (P2077013603776167473.a n : ℤ) = A128787 n

theorem P2077013603776167473.correct : P2077013603776167473.Spec := by
  intro n
  simp only [A128787]

end A128787

/-! ## A128787.P12101441932332660097

`ogf((8x+64x^2)/(1-24x+192x^2-512x^3))`
-/

namespace A128787.P12101441932332660097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 8, 64] [1, -24, 192, -512] n

end

end A128787.P12101441932332660097

namespace A128787

/-- `ogf((8x+64x^2)/(1-24x+192x^2-512x^3))` -/
def P12101441932332660097.Spec : Prop :=
  ∀ n, P12101441932332660097.a n = A128787 n

/-- Found by the tactic `generating_function`. -/
theorem P12101441932332660097.correct : P12101441932332660097.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A128787, Nat.add_sub_cancel, A128787.P12101441932332660097.a, A128787.P2077013603776167473.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A128787

/-! ## A128787.P17929220168845114730

`24*a(n-1)-192*a(n-2)+512*a(n-3)` with `a(0)=0, a(1)=8, a(2)=256`
-/

namespace A128787.P17929220168845114730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 8, 256] fun n a =>
  24 * a (n - 1) - 192 * a (n - 2) + 512 * a (n - 3)

end

end A128787.P17929220168845114730

namespace A128787

/-- `24*a(n-1)-192*a(n-2)+512*a(n-3)` -/
def P17929220168845114730.Spec : Prop :=
  ∀ n, P17929220168845114730.a n = A128787 n

/-- Found by the tactic `recursion_induction`. -/
theorem P17929220168845114730.correct : P17929220168845114730.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A128787, Nat.add_sub_cancel, A128787.P17929220168845114730.a, A128787.P2077013603776167473.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A128787, Nat.add_sub_cancel, A128787.P17929220168845114730.a, A128787.P2077013603776167473.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A128787

/-! ## A128787.P3971177447752647506

`round(n²/acot(8^n))`
-/

namespace A128787.P3971177447752647506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n ^ 2 : ℝ) / SequenceMachineLib.acot (8 ^ n : ℝ))

end

end A128787.P3971177447752647506

namespace A128787

/-- `round(n²/acot(8^n))` -/
def P3971177447752647506.Spec : Prop :=
  ∀ n, P3971177447752647506.a n = A128787 n

end A128787

/-! ## A128787.P4703876800592487780

`lcm(2, n^2*8^n)`
-/

namespace A128787.P4703876800592487780
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (n ^ 2 * 8 ^ n)

end

end A128787.P4703876800592487780

namespace A128787

/-- `lcm(2, n^2*8^n)` -/
def P4703876800592487780.Spec : Prop :=
  ∀ n, (P4703876800592487780.a n : ℤ) = A128787 n

end A128787

/-! ## A128787.P5438392289807287813

`and(n^2*8^n, -2)`
-/

namespace A128787.P5438392289807287813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n ^ 2 * 8 ^ n : ℤ) (-2)

end

end A128787.P5438392289807287813

namespace A128787

/-- `and(n^2*8^n, -2)` -/
def P5438392289807287813.Spec : Prop :=
  ∀ n, P5438392289807287813.a n = A128787 n

end A128787

/-! ## A128787.P13120711438862619260

`n²*∑[8*a(n-1)]` with `a(0)=1, a(1)=7`
-/

namespace A128787.P13120711438862619260
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 7] fun n f1 =>
  8 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A128787.P13120711438862619260

namespace A128787

/-- `n²*∑[8*a(n-1)]` -/
def P13120711438862619260.Spec : Prop :=
  ∀ n, (P13120711438862619260.a n : ℤ) = A128787 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13120711438862619260.correct : P13120711438862619260.Spec := by
  sequence_tactic Tactics.keepers_merged [A128787] [A128787.P13120711438862619260.f1, A128787.P13120711438862619260.a, A128787.P2077013603776167473.a] []

end A128787

/-! ## A128787.P3626122200962049162

`n²+n²*A024088(n)`
-/

namespace A128787.P3626122200962049162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + (n ^ 2 : ℤ) * A024088 n

end

end A128787.P3626122200962049162

namespace A128787

/-- `n²+n²*A024088(n)` -/
def P3626122200962049162.Spec : Prop :=
  ∀ n, P3626122200962049162.a n = A128787 n

/-- Found by the tactic `unfold_references`. -/
theorem P3626122200962049162.correct : P3626122200962049162.Spec := by
  intro n
  simp only [A128787, Nat.add_sub_cancel, A128787.P3626122200962049162.a, A128787.P2077013603776167473.a, A024088, A024088.P4916598862229937563.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128787

/-! ## A128787.P16675040346938246925

`abs(A001489(n)*A036294(n))`
-/

namespace A128787.P16675040346938246925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A001489 n * A036294 n|

end

end A128787.P16675040346938246925

namespace A128787

/-- `abs(A001489(n)*A036294(n))` -/
def P16675040346938246925.Spec : Prop :=
  ∀ n, P16675040346938246925.a n = A128787 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16675040346938246925.correct : P16675040346938246925.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128787] [A128787.P16675040346938246925.a, A128787.P2077013603776167473.a] [A001489, A001489.P15233530513763566776.a, A036294, A036294.P5330429695356076462.a]

end A128787

/-! ## A128787.P3636521411680621725

`(n*A094015(n))²/A000034(n)`
-/

namespace A128787.P3636521411680621725
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n : ℤ) * A094015 n) ^ 2 : ℚ) / (A000034 n : ℚ)

end

end A128787.P3636521411680621725

namespace A128787

/-- `(n*A094015(n))²/A000034(n)` -/
def P3636521411680621725.Spec : Prop :=
  ∀ n, P3636521411680621725.a n = (A128787 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P3636521411680621725.correct : P3636521411680621725.Spec := by
  sequence_tactic Tactics.window7_closers_references [A128787] [A128787.P3636521411680621725.a, A128787.P2077013603776167473.a] [A000034, A000034.P10773112074177680709.a, A094015, A094015.P9062174375745411170.a]

end A128787

/-! ## A128787.P6284186299573068557

`A000302(n+1)*A001788(n)/ratio[A004277(n)]`
-/

namespace A128787.P6284186299573068557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000302 (n + 1) * A001788 n : ℚ) / ((f1 (n + 1) : ℚ) / (f1 n : ℚ))

end

end A128787.P6284186299573068557

namespace A128787

/-- `A000302(n+1)*A001788(n)/ratio[A004277(n)]` -/
def P6284186299573068557.Spec : Prop :=
  ∀ n, P6284186299573068557.a n = (A128787 n : ℚ)

end A128787

/-! ## A128787.P5963400688019459112

`A007758(3*n)/9`
-/

namespace A128787.P5963400688019459112
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007758 (3 * n) : ℚ) / 9

end

end A128787.P5963400688019459112

namespace A128787

/-- `A007758(3*n)/9` -/
def P5963400688019459112.Spec : Prop :=
  ∀ n, P5963400688019459112.a n = (A128787 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5963400688019459112.correct : P5963400688019459112.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128787] [A128787.P5963400688019459112.a, A128787.P2077013603776167473.a] [A007758, A007758.P17176775618145894956.a]

end A128787

/-! ## A128787.P14743684737778638660

`n²*A013730(n)/2`
-/

namespace A128787.P14743684737778638660
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) * A013730 n : ℚ) / 2

end

end A128787.P14743684737778638660

namespace A128787

/-- `n²*A013730(n)/2` -/
def P14743684737778638660.Spec : Prop :=
  ∀ n, P14743684737778638660.a n = (A128787 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14743684737778638660.correct : P14743684737778638660.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128787] [A128787.P14743684737778638660.a, A128787.P2077013603776167473.a] [A013730, A013730.P2917030097575924018.a]

end A128787

/-! ## A128787.P8854777119121918909

`2*n²*A000079(3*n+2)/8`
-/

namespace A128787.P8854777119121918909
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * n ^ 2 : ℤ) * A000079 (3 * n + 2) : ℚ) / 8

end

end A128787.P8854777119121918909

namespace A128787

/-- `2*n²*A000079(3*n+2)/8` -/
def P8854777119121918909.Spec : Prop :=
  ∀ n, P8854777119121918909.a n = (A128787 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8854777119121918909.correct : P8854777119121918909.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128787] [A128787.P8854777119121918909.a, A128787.P2077013603776167473.a] [A000079, A000079.P10855139691139572931.a]

end A128787

/-! ## A128787.P1325788168741730208

`A097064(2*n+1)*A097064(n+1)/2`
-/

namespace A128787.P1325788168741730208
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097064 (2 * n + 1) * A097064 (n + 1) : ℚ) / 2

end

end A128787.P1325788168741730208

namespace A128787

/-- `A097064(2*n+1)*A097064(n+1)/2` -/
def P1325788168741730208.Spec : Prop :=
  ∀ n, P1325788168741730208.a n = (A128787 n : ℚ)

end A128787

/-! ## A128787.P7796009046854310600

`A036289(n)²*A036289(n)/A028310(n)`
-/

namespace A128787.P7796009046854310600
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A036289 n ^ 2 * A036289 n : ℚ) / (A028310 n : ℚ)

end

end A128787.P7796009046854310600

namespace A128787

/-- `A036289(n)²*A036289(n)/A028310(n)` -/
def P7796009046854310600.Spec : Prop :=
  ∀ n, P7796009046854310600.a n = (A128787 n : ℚ)

end A128787

/-!
# A128788: a(n) = n^2*9^n.

The programs for A128788, the canonical program `A128788.P5167137184545089802` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128788 has offset 0).

The definition of A128788 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²*9^n` (program `A128788.P5167137184545089802`, by `A128788.P5167137184545089802.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A128788.P5167137184545089802

`n²*9^n`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A128788

/-- `n²*9^n` -/
def P5167137184545089802.Spec : Prop :=
  ∀ n, (P5167137184545089802.a n : ℤ) = A128788 n

theorem P5167137184545089802.correct : P5167137184545089802.Spec := by
  intro n
  simp only [A128788]

end A128788

/-! ## A128788.P13541521872356176795

`27*a(n-1)-243*a(n-2)+729*a(n-3)` with `a(0)=0, a(1)=9, a(2)=324`
-/

namespace A128788.P13541521872356176795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 9, 324] fun n a =>
  27 * a (n - 1) - 243 * a (n - 2) + 729 * a (n - 3)

end

end A128788.P13541521872356176795

namespace A128788

/-- `27*a(n-1)-243*a(n-2)+729*a(n-3)` -/
def P13541521872356176795.Spec : Prop :=
  ∀ n, P13541521872356176795.a n = A128788 n

/-- Found by the tactic `recursion_induction`. -/
theorem P13541521872356176795.correct : P13541521872356176795.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A128788, Nat.add_sub_cancel, A128788.P13541521872356176795.a, A128788.P5167137184545089802.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A128788, Nat.add_sub_cancel, A128788.P13541521872356176795.a, A128788.P5167137184545089802.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A128788

/-! ## A128788.P6885804320861115146

`ogf((9x+81x^2)/(1-27x+243x^2-729x^3))`
-/

namespace A128788.P6885804320861115146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 9, 81] [1, -27, 243, -729] n

end

end A128788.P6885804320861115146

namespace A128788

/-- `ogf((9x+81x^2)/(1-27x+243x^2-729x^3))` -/
def P6885804320861115146.Spec : Prop :=
  ∀ n, P6885804320861115146.a n = A128788 n

/-- Found by the tactic `generating_function`. -/
theorem P6885804320861115146.correct : P6885804320861115146.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A128788, Nat.add_sub_cancel, A128788.P6885804320861115146.a, A128788.P5167137184545089802.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A128788

/-! ## A128788.P405547586864704472

`(or(1, 3^n)*n)^2`
-/

namespace A128788.P405547586864704472
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (3 ^ n) * n) ^ 2

end

end A128788.P405547586864704472

namespace A128788

/-- `(or(1, 3^n)*n)^2` -/
def P405547586864704472.Spec : Prop :=
  ∀ n, (P405547586864704472.a n : ℤ) = A128788 n

end A128788

/-! ## A128788.P518505260341060973

`lcm(9, 9^n*n*n)`
-/

namespace A128788.P518505260341060973
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 9 (9 ^ n * n * n)

end

end A128788.P518505260341060973

namespace A128788

/-- `lcm(9, 9^n*n*n)` -/
def P518505260341060973.Spec : Prop :=
  ∀ n, (P518505260341060973.a n : ℤ) = A128788 n

end A128788

/-! ## A128788.P9952078093956449615

`(n*col(record[9*T(n-1,k-1)]))²` with `a(0)=2`
-/

namespace A128788.P9952078093956449615
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  9 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n * SequenceMachineLib.triCol (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))) ^ 2

end

end A128788.P9952078093956449615

namespace A128788

/-- `(n*col(record[9*T(n-1,k-1)]))²` -/
def P9952078093956449615.Spec : Prop :=
  ∀ n, (P9952078093956449615.a n : ℤ) = A128788 n

end A128788

/-! ## A128788.P11930914374466688530

`(n*3^n)^(2%(n+7))`
-/

namespace A128788.P11930914374466688530
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n * 3 ^ n) ^ (2 % (n + 7))

end

end A128788.P11930914374466688530

namespace A128788

/-- `(n*3^n)^(2%(n+7))` -/
def P11930914374466688530.Spec : Prop :=
  ∀ n, (P11930914374466688530.a n : ℤ) = A128788 n

end A128788

/-! ## A128788.P6548997747393293495

`(n*∏[-a(n-1)])²` with `a(0)=1, a(1)=3`
-/

namespace A128788.P6548997747393293495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * (∏ j ∈ Finset.range (n + 1), f1 j)) ^ 2

end

end A128788.P6548997747393293495

namespace A128788

/-- `(n*∏[-a(n-1)])²` -/
def P6548997747393293495.Spec : Prop :=
  ∀ n, P6548997747393293495.a n = A128788 n

end A128788

/-! ## A128788.P4777907303299904029

`(n*(3%comp[∑[n]])^n)^2`
-/

namespace A128788.P4777907303299904029
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n * (3 % SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) ^ n) ^ 2

end

end A128788.P4777907303299904029

namespace A128788

/-- `(n*(3%comp[∑[n]])^n)^2` -/
def P4777907303299904029.Spec : Prop :=
  ∀ n, (P4777907303299904029.a n : ℤ) = A128788 n

end A128788

/-! ## A128788.P3832131098839673894

`(∑[3*a(n-1)]*n)²` with `a(0)=1, a(1)=2`
-/

namespace A128788.P3832131098839673894
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j) * n) ^ 2

end

end A128788.P3832131098839673894

namespace A128788

/-- `(∑[3*a(n-1)]*n)²` -/
def P3832131098839673894.Spec : Prop :=
  ∀ n, (P3832131098839673894.a n : ℤ) = A128788 n

end A128788

/-! ## A128788.P16797172911477933112

`A036290(n)²`
-/

namespace A128788.P16797172911477933112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036290 n ^ 2

end

end A128788.P16797172911477933112

namespace A128788

/-- `A036290(n)²` -/
def P16797172911477933112.Spec : Prop :=
  ∀ n, P16797172911477933112.a n = A128788 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16797172911477933112.correct : P16797172911477933112.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128788] [A128788.P16797172911477933112.a, A128788.P5167137184545089802.a] [A036290, A036290.P13464595081009669665.a]

end A128788

/-! ## A128788.P522859413191522629

`∑[A229277(n)]²`
-/

namespace A128788.P522859413191522629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229277 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A128788.P522859413191522629

namespace A128788

/-- `∑[A229277(n)]²` -/
def P522859413191522629.Spec : Prop :=
  ∀ n, P522859413191522629.a n = A128788 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P522859413191522629.correct : P522859413191522629.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128788] [A128788.P522859413191522629.f1, A128788.P522859413191522629.a, A128788.P5167137184545089802.a] [A229277, A229277.P15013331208665363495.a]

end A128788

/-! ## A128788.P213362154868681275

`(1-A050914(n))²`
-/

namespace A128788.P213362154868681275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A050914 n) ^ 2

end

end A128788.P213362154868681275

namespace A128788

/-- `(1-A050914(n))²` -/
def P213362154868681275.Spec : Prop :=
  ∀ n, P213362154868681275.a n = A128788 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P213362154868681275.correct : P213362154868681275.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128788] [A128788.P213362154868681275.a, A128788.P5167137184545089802.a] [A050914, A050914.P3795340419774393656.a]

end A128788

/-! ## A128788.P5745014458134733344

`(n*A000244(n))²`
-/

namespace A128788.P5745014458134733344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A000244 n) ^ 2

end

end A128788.P5745014458134733344

namespace A128788

/-- `(n*A000244(n))²` -/
def P5745014458134733344.Spec : Prop :=
  ∀ n, P5745014458134733344.a n = A128788 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5745014458134733344.correct : P5745014458134733344.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128788] [A128788.P5745014458134733344.a, A128788.P5167137184545089802.a] [A000244, A000244.P17162167222172810417.a]

end A128788

/-! ## A128788.P12715815018968489282

`(n*Δ[A007051(n)])²`
-/

namespace A128788.P12715815018968489282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007051 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * (f1 (n + 1) - f1 n)) ^ 2

end

end A128788.P12715815018968489282

namespace A128788

/-- `(n*Δ[A007051(n)])²` -/
def P12715815018968489282.Spec : Prop :=
  ∀ n, P12715815018968489282.a n = A128788 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12715815018968489282.correct : P12715815018968489282.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128788] [A128788.P12715815018968489282.f1, A128788.P12715815018968489282.a, A128788.P5167137184545089802.a] [A007051, A007051.P7538091996316338365.a]

end A128788

/-! ## A128788.P5402848207767062378

`(3*A027471(n+1))²`
-/

namespace A128788.P5402848207767062378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * A027471 (n + 1)) ^ 2

end

end A128788.P5402848207767062378

namespace A128788

/-- `(3*A027471(n+1))²` -/
def P5402848207767062378.Spec : Prop :=
  ∀ n, P5402848207767062378.a n = A128788 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5402848207767062378.correct : P5402848207767062378.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128788] [A128788.P5402848207767062378.a, A128788.P5167137184545089802.a] [A027471, A027471.P8490952223029099495.a]

end A128788

/-! ## A128788.P82498787848272487

`A127960(2*n)/4`
-/

namespace A128788.P82498787848272487
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127960 (2 * n) : ℚ) / 4

end

end A128788.P82498787848272487

namespace A128788

/-- `A127960(2*n)/4` -/
def P82498787848272487.Spec : Prop :=
  ∀ n, P82498787848272487.a n = (A128788 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P82498787848272487.correct : P82498787848272487.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128788] [A128788.P82498787848272487.a, A128788.P5167137184545089802.a] [A127960, A127960.P1454755808448748578.a]

end A128788

/-!
# A128789: a(n) = n^3*2^n.

The programs for A128789, the canonical program `A128789.P13129381073551512114` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128789 has offset 0).

The definition of A128789 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^3*2^n` (program `A128789.P13129381073551512114`, by `A128789.P13129381073551512114.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A128789.P13129381073551512114

`n^3*2^n`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A128789

/-- `n^3*2^n` -/
def P13129381073551512114.Spec : Prop :=
  ∀ n, (P13129381073551512114.a n : ℤ) = A128789 n

theorem P13129381073551512114.correct : P13129381073551512114.Spec := by
  intro n
  simp only [A128789]

end A128789

/-! ## A128789.P12982313381673885193

`ogf((2x+16x^2+8x^3)/(1-8x+24x^2-32x^3+16x^4))`
-/

namespace A128789.P12982313381673885193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 16, 8] [1, -8, 24, -32, 16] n

end

end A128789.P12982313381673885193

namespace A128789

/-- `ogf((2x+16x^2+8x^3)/(1-8x+24x^2-32x^3+16x^4))` -/
def P12982313381673885193.Spec : Prop :=
  ∀ n, P12982313381673885193.a n = A128789 n

/-- Found by the tactic `generating_function`. -/
theorem P12982313381673885193.correct : P12982313381673885193.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A128789, Nat.add_sub_cancel, A128789.P12982313381673885193.a, A128789.P13129381073551512114.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A128789

/-! ## A128789.P15703512207863993638

`8*a(n-1)-24*a(n-2)+32*a(n-3)-16*a(n-4)` with `a(0)=0, a(1)=2, a(2)=32, a(3)=216`
-/

namespace A128789.P15703512207863993638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 32, 216] fun n a =>
  8 * a (n - 1) - 24 * a (n - 2) + 32 * a (n - 3) - 16 * a (n - 4)

end

end A128789.P15703512207863993638

namespace A128789

/-- `8*a(n-1)-24*a(n-2)+32*a(n-3)-16*a(n-4)` -/
def P15703512207863993638.Spec : Prop :=
  ∀ n, P15703512207863993638.a n = A128789 n

/-- Found by the tactic `recursion_induction`. -/
theorem P15703512207863993638.correct : P15703512207863993638.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A128789, Nat.add_sub_cancel, A128789.P15703512207863993638.a, A128789.P13129381073551512114.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A128789, Nat.add_sub_cancel, A128789.P15703512207863993638.a, A128789.P13129381073551512114.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A128789

/-! ## A128789.P12666408761436742080

`and(n^3/2^-n, -n)`
-/

namespace A128789.P12666408761436742080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (SequenceMachineLib.roundAway ((n ^ 3 : ℚ) / (2 : ℚ) ^ (-(n : ℤ) : ℤ))) (-(n : ℤ))

end

end A128789.P12666408761436742080

namespace A128789

/-- `and(n^3/2^-n, -n)` -/
def P12666408761436742080.Spec : Prop :=
  ∀ n, P12666408761436742080.a n = A128789 n

end A128789

/-! ## A128789.P16498696945462354821

`A000578(n)/2^-n`
-/

namespace A128789.P16498696945462354821
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000578 n : ℚ) / (2 : ℚ) ^ (-(n : ℤ) : ℤ)

end

end A128789.P16498696945462354821

namespace A128789

/-- `A000578(n)/2^-n` -/
def P16498696945462354821.Spec : Prop :=
  ∀ n, P16498696945462354821.a n = (A128789 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16498696945462354821.correct : P16498696945462354821.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128789] [A128789.P16498696945462354821.a, A128789.P13129381073551512114.a] [A000578, A000578.P12162961755414704816.a]

end A128789

/-! ## A128789.P17593134739046395879

`n²*A002064(n)-n²`
-/

namespace A128789.P17593134739046395879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A002064 n - (n ^ 2 : ℤ)

end

end A128789.P17593134739046395879

namespace A128789

/-- `n²*A002064(n)-n²` -/
def P17593134739046395879.Spec : Prop :=
  ∀ n, P17593134739046395879.a n = A128789 n

/-- Found by the tactic `unfold_references`. -/
theorem P17593134739046395879.correct : P17593134739046395879.Spec := by
  intro n
  simp only [A128789, Nat.add_sub_cancel, A128789.P17593134739046395879.a, A128789.P13129381073551512114.a, A002064, A002064.P16424863031535762998.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128789

/-! ## A128789.P2901524124694591473

`n*(2*A011782(n)*n²+n)-n²`
-/

namespace A128789.P2901524124694591473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (2 * A011782 n * (n ^ 2 : ℤ) + (n : ℤ)) - (n ^ 2 : ℤ)

end

end A128789.P2901524124694591473

namespace A128789

/-- `n*(2*A011782(n)*n²+n)-n²` -/
def P2901524124694591473.Spec : Prop :=
  ∀ n, P2901524124694591473.a n = A128789 n

end A128789

/-! ## A128789.P7997856541437289992

`abs(A000578(n)*A120617(n))`
-/

namespace A128789.P7997856541437289992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000578 n * A120617 n|

end

end A128789.P7997856541437289992

namespace A128789

/-- `abs(A000578(n)*A120617(n))` -/
def P7997856541437289992.Spec : Prop :=
  ∀ n, P7997856541437289992.a n = A128789 n

end A128789

/-! ## A128789.P1218080547892892607

`A000578(n)+A000225(n)*A000578(n)`
-/

namespace A128789.P1218080547892892607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n + A000225 n * A000578 n

end

end A128789.P1218080547892892607

namespace A128789

/-- `A000578(n)+A000225(n)*A000578(n)` -/
def P1218080547892892607.Spec : Prop :=
  ∀ n, P1218080547892892607.a n = A128789 n

/-- Found by the tactic `unfold_references`. -/
theorem P1218080547892892607.correct : P1218080547892892607.Spec := by
  intro n
  simp only [A128789, Nat.add_sub_cancel, A128789.P1218080547892892607.a, A128789.P13129381073551512114.a, A000225, A000225.P6535533121115206393.a, A000578, A000578.P12162961755414704816.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128789

/-! ## A128789.P13277854329826021898

`A000051(n)*A000578(n)-A000578(n)`
-/

namespace A128789.P13277854329826021898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n * A000578 n - A000578 n

end

end A128789.P13277854329826021898

namespace A128789

/-- `A000051(n)*A000578(n)-A000578(n)` -/
def P13277854329826021898.Spec : Prop :=
  ∀ n, P13277854329826021898.a n = A128789 n

/-- Found by the tactic `unfold_references`. -/
theorem P13277854329826021898.correct : P13277854329826021898.Spec := by
  intro n
  simp only [A128789, Nat.add_sub_cancel, A128789.P13277854329826021898.a, A128789.P13129381073551512114.a, A000051, A000051.P14067217022188782580.a, A000578, A000578.P12162961755414704816.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128789

/-! ## A128789.P4767193676549095201

`A001787(n)*A058331(n)-A001787(n)`
-/

namespace A128789.P4767193676549095201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001787 n * A058331 n - A001787 n

end

end A128789.P4767193676549095201

namespace A128789

/-- `A001787(n)*A058331(n)-A001787(n)` -/
def P4767193676549095201.Spec : Prop :=
  ∀ n, P4767193676549095201.a n = A128789 n

end A128789

/-! ## A128789.P12189465606389830077

`A036289(n)+A000079(n)*A007531(n+1)`
-/

namespace A128789.P12189465606389830077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036289 n + A000079 n * A007531 (n + 1)

end

end A128789.P12189465606389830077

namespace A128789

/-- `A036289(n)+A000079(n)*A007531(n+1)` -/
def P12189465606389830077.Spec : Prop :=
  ∀ n, P12189465606389830077.a n = A128789 n

/-- Found by the tactic `unfold_references`. -/
theorem P12189465606389830077.correct : P12189465606389830077.Spec := by
  intro n
  simp only [A128789, Nat.add_sub_cancel, A128789.P12189465606389830077.a, A128789.P13129381073551512114.a, A000079, A000079.P10855139691139572931.a, A007531, A007531.P15538264737483534371.a, A036289, A036289.P13525419631139213940.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128789

/-! ## A128789.P8693215537391341033

`n²*A058922(n+1)/2`
-/

namespace A128789.P8693215537391341033
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) * A058922 (n + 1) : ℚ) / 2

end

end A128789.P8693215537391341033

namespace A128789

/-- `n²*A058922(n+1)/2` -/
def P8693215537391341033.Spec : Prop :=
  ∀ n, P8693215537391341033.a n = (A128789 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8693215537391341033.correct : P8693215537391341033.Spec := by
  intro n
  simp only [A128789, Nat.add_sub_cancel, A128789.P8693215537391341033.a, A128789.P13129381073551512114.a, A058922, A058922.P3560394704057486784.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128789

/-! ## A128789.P8304640792628220674

`n*A000079(n+1)*n²/2`
-/

namespace A128789.P8304640792628220674
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A000079 (n + 1) * (n ^ 2 : ℤ) : ℚ) / 2

end

end A128789.P8304640792628220674

namespace A128789

/-- `n*A000079(n+1)*n²/2` -/
def P8304640792628220674.Spec : Prop :=
  ∀ n, P8304640792628220674.a n = (A128789 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8304640792628220674.correct : P8304640792628220674.Spec := by
  intro n
  simp only [A128789, Nat.add_sub_cancel, A128789.P8304640792628220674.a, A128789.P13129381073551512114.a, A000079, A000079.P10855139691139572931.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128789

/-! ## A128789.P17656048838154154755

`A001105(n)*A036289(n)/2`
-/

namespace A128789.P17656048838154154755
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001105 n * A036289 n : ℚ) / 2

end

end A128789.P17656048838154154755

namespace A128789

/-- `A001105(n)*A036289(n)/2` -/
def P17656048838154154755.Spec : Prop :=
  ∀ n, P17656048838154154755.a n = (A128789 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17656048838154154755.correct : P17656048838154154755.Spec := by
  intro n
  simp only [A128789, Nat.add_sub_cancel, A128789.P17656048838154154755.a, A128789.P13129381073551512114.a, A001105, A001105.P6098599260439307493.a, A036289, A036289.P13525419631139213940.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128789

/-! ## A128789.P12141298272878080139

`A004277(n)²*A001787(n)/2`
-/

namespace A128789.P12141298272878080139
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004277 n ^ 2 * A001787 n : ℚ) / 2

end

end A128789.P12141298272878080139

namespace A128789

/-- `A004277(n)²*A001787(n)/2` -/
def P12141298272878080139.Spec : Prop :=
  ∀ n, P12141298272878080139.a n = (A128789 n : ℚ)

end A128789

/-! ## A128789.P14463935684438756414

`∑{#}[n, n*n²*C(n, #)]`
-/

namespace A128789.P14463935684438756414
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), n * n ^ 2 * Nat.choose n k

end

end A128789.P14463935684438756414

namespace A128789

/-- `∑{#}[n, n*n²*C(n, #)]` -/
def P14463935684438756414.Spec : Prop :=
  ∀ n, (P14463935684438756414.a n : ℤ) = A128789 n

end A128789

/-! ## A128789.P12140188611377626329

`A007758(n)*A128796(n+1)/A036289(n+1)`
-/

namespace A128789.P12140188611377626329
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007758 n * A128796 (n + 1) : ℚ) / (A036289 (n + 1) : ℚ)

end

end A128789.P12140188611377626329

namespace A128789

/-- `A007758(n)*A128796(n+1)/A036289(n+1)` -/
def P12140188611377626329.Spec : Prop :=
  ∀ n, P12140188611377626329.a n = (A128789 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12140188611377626329.correct : P12140188611377626329.Spec := by
  intro n
  simp only [A128789, Nat.add_sub_cancel, A128789.P12140188611377626329.a, A128789.P13129381073551512114.a, A007758, A007758.P17176775618145894956.a, A036289, A036289.P13525419631139213940.a, A128796, A128796.P2345555735138113176.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128789

/-! ## A128789.P13911074810074167691

`A128794(n)/A000079(n)²`
-/

namespace A128789.P13911074810074167691
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128794 n : ℚ) / (A000079 n ^ 2 : ℚ)

end

end A128789.P13911074810074167691

namespace A128789

/-- `A128794(n)/A000079(n)²` -/
def P13911074810074167691.Spec : Prop :=
  ∀ n, P13911074810074167691.a n = (A128789 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13911074810074167691.correct : P13911074810074167691.Spec := by
  sequence_tactic Tactics.window7_closers_references [A128789] [A128789.P13911074810074167691.a, A128789.P13129381073551512114.a] [A000079, A000079.P10855139691139572931.a, A128794, A128794.P2230672432098309614.a]

end A128789

/-!
# A128790: a(n) = n^3*4^n.

The programs for A128790, the canonical program `A128790.P18260975557873993254` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128790 has offset 0).

The definition of A128790 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^3*4^n` (program `A128790.P18260975557873993254`, by `A128790.P18260975557873993254.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A128790.P18260975557873993254

`n^3*4^n`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A128790

/-- `n^3*4^n` -/
def P18260975557873993254.Spec : Prop :=
  ∀ n, (P18260975557873993254.a n : ℤ) = A128790 n

theorem P18260975557873993254.correct : P18260975557873993254.Spec := by
  intro n
  simp only [A128790]

end A128790

/-! ## A128790.P12995600809069730254

`ogf((4x+64x^2+64x^3)/(1-16x+96x^2-256x^3+256x^4))`
-/

namespace A128790.P12995600809069730254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, 64, 64] [1, -16, 96, -256, 256] n

end

end A128790.P12995600809069730254

namespace A128790

/-- `ogf((4x+64x^2+64x^3)/(1-16x+96x^2-256x^3+256x^4))` -/
def P12995600809069730254.Spec : Prop :=
  ∀ n, P12995600809069730254.a n = A128790 n

/-- Found by the tactic `generating_function`. -/
theorem P12995600809069730254.correct : P12995600809069730254.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A128790, Nat.add_sub_cancel, A128790.P12995600809069730254.a, A128790.P18260975557873993254.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A128790

/-! ## A128790.P15854031030304197290

`n*((n*Δ[A000225(n)])²+1)-n`
-/

namespace A128790.P15854031030304197290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (((n : ℤ) * (f1 (n + 1) - f1 n)) ^ 2 + 1) - (n : ℤ)

end

end A128790.P15854031030304197290

namespace A128790

/-- `n*((n*Δ[A000225(n)])²+1)-n` -/
def P15854031030304197290.Spec : Prop :=
  ∀ n, P15854031030304197290.a n = A128790 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15854031030304197290.correct : P15854031030304197290.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128790] [A128790.P15854031030304197290.f1, A128790.P15854031030304197290.a, A128790.P18260975557873993254.a] [A000225, A000225.P6535533121115206393.a]

end A128790

/-! ## A128790.P14277969529461522453

`abs(A000578(n)*A262710(n))`
-/

namespace A128790.P14277969529461522453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000578 n * A262710 n|

end

end A128790.P14277969529461522453

namespace A128790

/-- `abs(A000578(n)*A262710(n))` -/
def P14277969529461522453.Spec : Prop :=
  ∀ n, P14277969529461522453.a n = A128790 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14277969529461522453.correct : P14277969529461522453.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128790] [A128790.P14277969529461522453.a, A128790.P18260975557873993254.a] [A000578, A000578.P12162961755414704816.a, A262710, A262710.P12654579294262269959.a]

end A128790

/-! ## A128790.P9234176957162435477

`A000578(n)/4^A001489(n)`
-/

namespace A128790.P9234176957162435477
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000578 n : ℚ) / (4 : ℚ) ^ (A001489 n : ℤ)

end

end A128790.P9234176957162435477

namespace A128790

/-- `A000578(n)/4^A001489(n)` -/
def P9234176957162435477.Spec : Prop :=
  ∀ n, P9234176957162435477.a n = (A128790 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9234176957162435477.correct : P9234176957162435477.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128790] [A128790.P9234176957162435477.a, A128790.P18260975557873993254.a] [A000578, A000578.P12162961755414704816.a, A001489, A001489.P15233530513763566776.a]

end A128790

/-! ## A128790.P1689343895036796240

`record[A025480(n)²*A001787(n)]`
-/

namespace A128790.P1689343895036796240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 n ^ 2 * A001787 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A128790.P1689343895036796240

namespace A128790

/-- `record[A025480(n)²*A001787(n)]` -/
def P1689343895036796240.Spec : Prop :=
  ∀ n, P1689343895036796240.a n = A128790 n

end A128790

/-! ## A128790.P3069077415324829144

`n*A116144(n)-A036289(n)²`
-/

namespace A128790.P3069077415324829144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A116144 n - A036289 n ^ 2

end

end A128790.P3069077415324829144

namespace A128790

/-- `n*A116144(n)-A036289(n)²` -/
def P3069077415324829144.Spec : Prop :=
  ∀ n, P3069077415324829144.a n = A128790 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3069077415324829144.correct : P3069077415324829144.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128790] [A128790.P3069077415324829144.a, A128790.P18260975557873993254.a] [A036289, A036289.P13525419631139213940.a, A116144, A116144.P18441866221327377996.a]

end A128790

/-! ## A128790.P14766137264764379975

`record[A000079(n)*A000578(A142150(n))]`
-/

namespace A128790.P14766137264764379975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A000578 (A142150 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A128790.P14766137264764379975

namespace A128790

/-- `record[A000079(n)*A000578(A142150(n))]` -/
def P14766137264764379975.Spec : Prop :=
  ∀ n, P14766137264764379975.a n = A128790 n

end A128790

/-! ## A128790.P9841454484742904687

`A002064(n)*A007758(n)-A007758(n)`
-/

namespace A128790.P9841454484742904687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002064 n * A007758 n - A007758 n

end

end A128790.P9841454484742904687

namespace A128790

/-- `A002064(n)*A007758(n)-A007758(n)` -/
def P9841454484742904687.Spec : Prop :=
  ∀ n, P9841454484742904687.a n = A128790 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9841454484742904687.correct : P9841454484742904687.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128790] [A128790.P9841454484742904687.a, A128790.P18260975557873993254.a] [A002064, A002064.P16424863031535762998.a, A007758, A007758.P17176775618145894956.a]

end A128790

/-! ## A128790.P17531719797684948608

`A036289(n)*A248917(n)-A036289(n)`
-/

namespace A128790.P17531719797684948608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036289 n * A248917 n - A036289 n

end

end A128790.P17531719797684948608

namespace A128790

/-- `A036289(n)*A248917(n)-A036289(n)` -/
def P17531719797684948608.Spec : Prop :=
  ∀ n, P17531719797684948608.a n = A128790 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17531719797684948608.correct : P17531719797684948608.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128790] [A128790.P17531719797684948608.a, A128790.P18260975557873993254.a] [A036289, A036289.P13525419631139213940.a, A248917, A248917.P11121051063052159615.a]

end A128790

/-! ## A128790.P14048836567440101589

`A001815(n+1)*A036289(n+1)-A001815(2*n+1)`
-/

namespace A128790.P14048836567440101589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001815 (n + 1) * A036289 (n + 1) - A001815 (2 * n + 1)

end

end A128790.P14048836567440101589

namespace A128790

/-- `A001815(n+1)*A036289(n+1)-A001815(2*n+1)` -/
def P14048836567440101589.Spec : Prop :=
  ∀ n, P14048836567440101589.a n = A128790 n

end A128790

/-! ## A128790.P17376448685639652710

`A000302(n)*A033431(n)/2`
-/

namespace A128790.P17376448685639652710
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000302 n * A033431 n : ℚ) / 2

end

end A128790.P17376448685639652710

namespace A128790

/-- `A000302(n)*A033431(n)/2` -/
def P17376448685639652710.Spec : Prop :=
  ∀ n, P17376448685639652710.a n = (A128790 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17376448685639652710.correct : P17376448685639652710.Spec := by
  intro n
  simp only [A128790, Nat.add_sub_cancel, A128790.P17376448685639652710.a, A128790.P18260975557873993254.a, A000302, A000302.P5166485833484575275.a, A033431, A033431.P14261726496554658204.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128790

/-! ## A128790.P1728867734033017609

`A004277(n)²*A002699(n)/2`
-/

namespace A128790.P1728867734033017609
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004277 n ^ 2 * A002699 n : ℚ) / 2

end

end A128790.P1728867734033017609

namespace A128790

/-- `A004277(n)²*A002699(n)/2` -/
def P1728867734033017609.Spec : Prop :=
  ∀ n, P1728867734033017609.a n = (A128790 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1728867734033017609.correct : P1728867734033017609.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128790] [A128790.P1728867734033017609.a, A128790.P18260975557873993254.a] [A002699, A002699.P18223606466481159600.a, A004277, A004277.P16884561295845951342.a]

end A128790

/-! ## A128790.P6873008337498875477

`A005843(n)²*A002699(n)/2`
-/

namespace A128790.P6873008337498875477
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005843 n ^ 2 * A002699 n : ℚ) / 2

end

end A128790.P6873008337498875477

namespace A128790

/-- `A005843(n)²*A002699(n)/2` -/
def P6873008337498875477.Spec : Prop :=
  ∀ n, P6873008337498875477.a n = (A128790 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6873008337498875477.correct : P6873008337498875477.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128790] [A128790.P6873008337498875477.a, A128790.P18260975557873993254.a] [A002699, A002699.P18223606466481159600.a, A005843, A005843.P3167286115683555970.a]

end A128790

/-! ## A128790.P15652038032500347026

`A128789(2*n)/8`
-/

namespace A128790.P15652038032500347026
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128789 (2 * n) : ℚ) / 8

end

end A128790.P15652038032500347026

namespace A128790

/-- `A128789(2*n)/8` -/
def P15652038032500347026.Spec : Prop :=
  ∀ n, P15652038032500347026.a n = (A128790 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15652038032500347026.correct : P15652038032500347026.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128790] [A128790.P15652038032500347026.a, A128790.P18260975557873993254.a] [A128789, A128789.P13129381073551512114.a]

end A128790

/-! ## A128790.P3105843168289594441

`∑{#}[2*n, n*n²*C(2*n, #)]`
-/

namespace A128790.P3105843168289594441
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), n * n ^ 2 * Nat.choose (2 * n) k

end

end A128790.P3105843168289594441

namespace A128790

/-- `∑{#}[2*n, n*n²*C(2*n, #)]` -/
def P3105843168289594441.Spec : Prop :=
  ∀ n, (P3105843168289594441.a n : ℤ) = A128790 n

end A128790

/-! ## A128790.P5494596649402493090

`A128794(n)/A000079(n)`
-/

namespace A128790.P5494596649402493090
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128794 n : ℚ) / (A000079 n : ℚ)

end

end A128790.P5494596649402493090

namespace A128790

/-- `A128794(n)/A000079(n)` -/
def P5494596649402493090.Spec : Prop :=
  ∀ n, P5494596649402493090.a n = (A128790 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5494596649402493090.correct : P5494596649402493090.Spec := by
  sequence_tactic Tactics.window7_closers_references [A128790] [A128790.P5494596649402493090.a, A128790.P18260975557873993254.a] [A000079, A000079.P10855139691139572931.a, A128794, A128794.P2230672432098309614.a]

end A128790

/-!
# A128791: a(n) = n^3 * 5^n.

The programs for A128791, the canonical program `A128791.P4585751115799897645` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128791 has offset 0).

The definition of A128791 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^3*5^n` (program `A128791.P4585751115799897645`, by `A128791.P4585751115799897645.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A128791.P4585751115799897645

`n^3*5^n`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A128791

/-- `n^3*5^n` -/
def P4585751115799897645.Spec : Prop :=
  ∀ n, (P4585751115799897645.a n : ℤ) = A128791 n

theorem P4585751115799897645.correct : P4585751115799897645.Spec := by
  intro n
  simp only [A128791]

end A128791

/-! ## A128791.P8694809324990177740

`ogf((5x+100x^2+125x^3)/(1-20x+150x^2-500x^3+625x^4))`
-/

namespace A128791.P8694809324990177740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5, 100, 125] [1, -20, 150, -500, 625] n

end

end A128791.P8694809324990177740

namespace A128791

/-- `ogf((5x+100x^2+125x^3)/(1-20x+150x^2-500x^3+625x^4))` -/
def P8694809324990177740.Spec : Prop :=
  ∀ n, P8694809324990177740.a n = A128791 n

/-- Found by the tactic `generating_function`. -/
theorem P8694809324990177740.correct : P8694809324990177740.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A128791, Nat.add_sub_cancel, A128791.P8694809324990177740.a, A128791.P4585751115799897645.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A128791

/-! ## A128791.P2301743238223744943

`A005843(n)*A128784(n)/2`
-/

namespace A128791.P2301743238223744943
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005843 n * A128784 n : ℚ) / 2

end

end A128791.P2301743238223744943

namespace A128791

/-- `A005843(n)*A128784(n)/2` -/
def P2301743238223744943.Spec : Prop :=
  ∀ n, P2301743238223744943.a n = (A128791 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P2301743238223744943.correct : P2301743238223744943.Spec := by
  intro n
  simp only [A128791, Nat.add_sub_cancel, A128791.P2301743238223744943.a, A128791.P4585751115799897645.a, A005843, A005843.P3167286115683555970.a, A128784, A128784.P7871800214283789235.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128791

/-! ## A128791.P4872103018394029103

`A128784(n)+n*A128799(n)`
-/

namespace A128791.P4872103018394029103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128784 n + (n : ℤ) * A128799 n

end

end A128791.P4872103018394029103

namespace A128791

/-- `A128784(n)+n*A128799(n)` -/
def P4872103018394029103.Spec : Prop :=
  ∀ n, P4872103018394029103.a n = A128791 n

/-- Found by the tactic `unfold_references`. -/
theorem P4872103018394029103.correct : P4872103018394029103.Spec := by
  intro n
  simp only [A128791, Nat.add_sub_cancel, A128791.P4872103018394029103.a, A128791.P4585751115799897645.a, A128784, A128784.P7871800214283789235.a, A128799, A128799.P2138756944582292063.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128791

/-! ## A128791.P15484078193634883013

`A000578(n)*A034474(n)-A000578(n)`
-/

namespace A128791.P15484078193634883013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n * A034474 n - A000578 n

end

end A128791.P15484078193634883013

namespace A128791

/-- `A000578(n)*A034474(n)-A000578(n)` -/
def P15484078193634883013.Spec : Prop :=
  ∀ n, P15484078193634883013.a n = A128791 n

/-- Found by the tactic `unfold_references`. -/
theorem P15484078193634883013.correct : P15484078193634883013.Spec := by
  intro n
  simp only [A128791, Nat.add_sub_cancel, A128791.P15484078193634883013.a, A128791.P4585751115799897645.a, A000578, A000578.P12162961755414704816.a, A034474, A034474.P1568972853745923564.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128791

/-! ## A128791.P855276472964514948

`A000351(n+1)*n*n²/5`
-/

namespace A128791.P855276472964514948
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000351 (n + 1) * (n * n ^ 2 : ℤ) : ℚ) / 5

end

end A128791.P855276472964514948

namespace A128791

/-- `A000351(n+1)*n*n²/5` -/
def P855276472964514948.Spec : Prop :=
  ∀ n, P855276472964514948.a n = (A128791 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P855276472964514948.correct : P855276472964514948.Spec := by
  intro n
  simp only [A128791, Nat.add_sub_cancel, A128791.P855276472964514948.a, A128791.P4585751115799897645.a, A000351, A000351.P3157381177678935815.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128791

/-!
# A128792: a(n) = n^3*6^n.

The programs for A128792, the canonical program `A128792.P7863353324319674705` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128792 has offset 0).

The definition of A128792 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^3*6^n` (program `A128792.P7863353324319674705`, by `A128792.P7863353324319674705.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A128792.P7863353324319674705

`n^3*6^n`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A128792

/-- `n^3*6^n` -/
def P7863353324319674705.Spec : Prop :=
  ∀ n, (P7863353324319674705.a n : ℤ) = A128792 n

theorem P7863353324319674705.correct : P7863353324319674705.Spec := by
  intro n
  simp only [A128792]

end A128792

/-! ## A128792.P9662299445455709399

`lcm(A062074(n), A128789(n))`
-/

namespace A128792.P9662299445455709399
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A062074 n) (A128789 n)

end

end A128792.P9662299445455709399

namespace A128792

/-- `lcm(A062074(n), A128789(n))` -/
def P9662299445455709399.Spec : Prop :=
  ∀ n, (P9662299445455709399.a n : ℤ) = A128792 n

end A128792

/-! ## A128792.P12484846395368126197

`A000578(n)/6^A001489(n)`
-/

namespace A128792.P12484846395368126197
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000578 n : ℚ) / (6 : ℚ) ^ (A001489 n : ℤ)

end

end A128792.P12484846395368126197

namespace A128792

/-- `A000578(n)/6^A001489(n)` -/
def P12484846395368126197.Spec : Prop :=
  ∀ n, P12484846395368126197.a n = (A128792 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12484846395368126197.correct : P12484846395368126197.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128792] [A128792.P12484846395368126197.a, A128792.P7863353324319674705.a] [A000578, A000578.P12162961755414704816.a, A001489, A001489.P15233530513763566776.a]

end A128792

/-! ## A128792.P267550085555167116

`A000051(n)*A062074(n)-A062074(n)`
-/

namespace A128792.P267550085555167116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n * A062074 n - A062074 n

end

end A128792.P267550085555167116

namespace A128792

/-- `A000051(n)*A062074(n)-A062074(n)` -/
def P267550085555167116.Spec : Prop :=
  ∀ n, P267550085555167116.a n = A128792 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P267550085555167116.correct : P267550085555167116.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128792] [A128792.P267550085555167116.a, A128792.P7863353324319674705.a] [A000051, A000051.P14067217022188782580.a, A062074, A062074.P4538995313456586985.a]

end A128792

/-! ## A128792.P10095090043821848656

`A000079(n)*A168299(n)-A000079(n)`
-/

namespace A128792.P10095090043821848656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A168299 n - A000079 n

end

end A128792.P10095090043821848656

namespace A128792

/-- `A000079(n)*A168299(n)-A000079(n)` -/
def P10095090043821848656.Spec : Prop :=
  ∀ n, P10095090043821848656.a n = A128792 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10095090043821848656.correct : P10095090043821848656.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128792] [A128792.P10095090043821848656.a, A128792.P7863353324319674705.a] [A000079, A000079.P10855139691139572931.a, A168299, A168299.P11582015306639737325.a]

end A128792

/-! ## A128792.P3048133156746227816

`n*A036292(n)²/A000400(n)`
-/

namespace A128792.P3048133156746227816
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A036292 n ^ 2 : ℚ) / (A000400 n : ℚ)

end

end A128792.P3048133156746227816

namespace A128792

/-- `n*A036292(n)²/A000400(n)` -/
def P3048133156746227816.Spec : Prop :=
  ∀ n, P3048133156746227816.a n = (A128792 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P3048133156746227816.correct : P3048133156746227816.Spec := by
  sequence_tactic Tactics.window7_closers_references [A128792] [A128792.P3048133156746227816.a, A128792.P7863353324319674705.a] [A000400, A000400.P10889281521385558416.a, A036292, A036292.P17934490040438387144.a]

end A128792

/-!
# A128793: a(n) = n^3*7^n.

The programs for A128793, the canonical program `A128793.P3269818969368987692` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128793 has offset 0).

The definition of A128793 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^3*7^n` (program `A128793.P3269818969368987692`, by `A128793.P3269818969368987692.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A128793.P3269818969368987692

`n^3*7^n`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A128793

/-- `n^3*7^n` -/
def P3269818969368987692.Spec : Prop :=
  ∀ n, (P3269818969368987692.a n : ℤ) = A128793 n

theorem P3269818969368987692.correct : P3269818969368987692.Spec := by
  intro n
  simp only [A128793]

end A128793

/-! ## A128793.P8388469042856645666

`A000578(n)/7^-n`
-/

namespace A128793.P8388469042856645666
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000578 n : ℚ) / (7 : ℚ) ^ (-(n : ℤ) : ℤ)

end

end A128793.P8388469042856645666

namespace A128793

/-- `A000578(n)/7^-n` -/
def P8388469042856645666.Spec : Prop :=
  ∀ n, P8388469042856645666.a n = (A128793 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8388469042856645666.correct : P8388469042856645666.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128793] [A128793.P8388469042856645666.a, A128793.P3269818969368987692.a] [A000578, A000578.P12162961755414704816.a]

end A128793

/-! ## A128793.P10318856175082588202

`n-(1-A128786(n))*n`
-/

namespace A128793.P10318856175082588202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (1 - A128786 n) * (n : ℤ)

end

end A128793.P10318856175082588202

namespace A128793

/-- `n-(1-A128786(n))*n` -/
def P10318856175082588202.Spec : Prop :=
  ∀ n, P10318856175082588202.a n = A128793 n

/-- Found by the tactic `unfold_references`. -/
theorem P10318856175082588202.correct : P10318856175082588202.Spec := by
  intro n
  simp only [A128793, Nat.add_sub_cancel, A128793.P10318856175082588202.a, A128793.P3269818969368987692.a, A128786, A128786.P9666995029026690429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128793

/-! ## A128793.P16721201935565976533

`A000420(n)*A033431(n)/2`
-/

namespace A128793.P16721201935565976533
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000420 n * A033431 n : ℚ) / 2

end

end A128793.P16721201935565976533

namespace A128793

/-- `A000420(n)*A033431(n)/2` -/
def P16721201935565976533.Spec : Prop :=
  ∀ n, P16721201935565976533.a n = (A128793 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16721201935565976533.correct : P16721201935565976533.Spec := by
  intro n
  simp only [A128793, Nat.add_sub_cancel, A128793.P16721201935565976533.a, A128793.P3269818969368987692.a, A000420, A000420.P3695589171832359676.a, A033431, A033431.P14261726496554658204.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128793

/-! ## A128793.P14627011381244984275

`A001105(n)*A036293(n)/2`
-/

namespace A128793.P14627011381244984275
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001105 n * A036293 n : ℚ) / 2

end

end A128793.P14627011381244984275

namespace A128793

/-- `A001105(n)*A036293(n)/2` -/
def P14627011381244984275.Spec : Prop :=
  ∀ n, P14627011381244984275.a n = (A128793 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14627011381244984275.correct : P14627011381244984275.Spec := by
  intro n
  simp only [A128793, Nat.add_sub_cancel, A128793.P14627011381244984275.a, A128793.P3269818969368987692.a, A001105, A001105.P6098599260439307493.a, A036293, A036293.P8879774288884538033.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128793

/-! ## A128793.P9435027292178266698

`n*A036293(n)²/A000420(n)`
-/

namespace A128793.P9435027292178266698
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A036293 n ^ 2 : ℚ) / (A000420 n : ℚ)

end

end A128793.P9435027292178266698

namespace A128793

/-- `n*A036293(n)²/A000420(n)` -/
def P9435027292178266698.Spec : Prop :=
  ∀ n, P9435027292178266698.a n = (A128793 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P9435027292178266698.correct : P9435027292178266698.Spec := by
  sequence_tactic Tactics.window7_closers_references [A128793] [A128793.P9435027292178266698.a, A128793.P3269818969368987692.a] [A000420, A000420.P3695589171832359676.a, A036293, A036293.P8879774288884538033.a]

end A128793

/-!
# A128794: a(n) = n^3*8^n.

The programs for A128794, the canonical program `A128794.P2230672432098309614` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128794 has offset 0).

The definition of A128794 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^3*8^n` (program `A128794.P2230672432098309614`, by `A128794.P2230672432098309614.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A128794.P2230672432098309614

`n^3*8^n`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A128794

/-- `n^3*8^n` -/
def P2230672432098309614.Spec : Prop :=
  ∀ n, (P2230672432098309614.a n : ℤ) = A128794 n

theorem P2230672432098309614.correct : P2230672432098309614.Spec := by
  intro n
  simp only [A128794]

end A128794

/-! ## A128794.P5502625382856476907

`A036289(n)^3`
-/

namespace A128794.P5502625382856476907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036289 n ^ 3

end

end A128794.P5502625382856476907

namespace A128794

/-- `A036289(n)^3` -/
def P5502625382856476907.Spec : Prop :=
  ∀ n, P5502625382856476907.a n = A128794 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5502625382856476907.correct : P5502625382856476907.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128794] [A128794.P5502625382856476907.a, A128794.P2230672432098309614.a] [A036289, A036289.P13525419631139213940.a]

end A128794

/-! ## A128794.P14506735064215439973

`sqrt(A128782(n))^3`
-/

namespace A128794.P14506735064215439973
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A128782 n : ℝ) ^ 3

end

end A128794.P14506735064215439973

namespace A128794

/-- `sqrt(A128782(n))^3` -/
def P14506735064215439973.Spec : Prop :=
  ∀ n, P14506735064215439973.a n = (A128794 n : ℝ)

end A128794

/-! ## A128794.P11519089787697897879

`A097064(n+1)^3`
-/

namespace A128794.P11519089787697897879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097064 (n + 1) ^ 3

end

end A128794.P11519089787697897879

namespace A128794

/-- `A097064(n+1)^3` -/
def P11519089787697897879.Spec : Prop :=
  ∀ n, P11519089787697897879.a n = A128794 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11519089787697897879.correct : P11519089787697897879.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128794] [A128794.P11519089787697897879.a, A128794.P2230672432098309614.a] [A097064, A097064.P2572803576421402787.a]

end A128794

/-! ## A128794.P8962907350938882349

`(A002064(n)-1)^3`
-/

namespace A128794.P8962907350938882349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002064 n - 1) ^ 3

end

end A128794.P8962907350938882349

namespace A128794

/-- `(A002064(n)-1)^3` -/
def P8962907350938882349.Spec : Prop :=
  ∀ n, P8962907350938882349.a n = A128794 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8962907350938882349.correct : P8962907350938882349.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128794] [A128794.P8962907350938882349.a, A128794.P2230672432098309614.a] [A002064, A002064.P16424863031535762998.a]

end A128794

/-! ## A128794.P10701885754494499008

`(2*A001787(n))^3`
-/

namespace A128794.P10701885754494499008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * A001787 n) ^ 3

end

end A128794.P10701885754494499008

namespace A128794

/-- `(2*A001787(n))^3` -/
def P10701885754494499008.Spec : Prop :=
  ∀ n, P10701885754494499008.a n = A128794 n

end A128794

/-! ## A128794.P9018731435665828158

`A093968(2*n)^3`
-/

namespace A128794.P9018731435665828158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093968 (2 * n) ^ 3

end

end A128794.P9018731435665828158

namespace A128794

/-- `A093968(2*n)^3` -/
def P9018731435665828158.Spec : Prop :=
  ∀ n, P9018731435665828158.a n = A128794 n

end A128794

/-! ## A128794.P11613932711583005182

`(A066524(n)+n)^3`
-/

namespace A128794.P11613932711583005182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A066524 n + (n : ℤ)) ^ 3

end

end A128794.P11613932711583005182

namespace A128794

/-- `(A066524(n)+n)^3` -/
def P11613932711583005182.Spec : Prop :=
  ∀ n, P11613932711583005182.a n = A128794 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11613932711583005182.correct : P11613932711583005182.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128794] [A128794.P11613932711583005182.a, A128794.P2230672432098309614.a] [A066524, A066524.P7942145865934771605.a]

end A128794

/-! ## A128794.P5928138870163825932

`(A069229(n)-n)^3`
-/

namespace A128794.P5928138870163825932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A069229 n - (n : ℤ)) ^ 3

end

end A128794.P5928138870163825932

namespace A128794

/-- `(A069229(n)-n)^3` -/
def P5928138870163825932.Spec : Prop :=
  ∀ n, P5928138870163825932.a n = A128794 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5928138870163825932.correct : P5928138870163825932.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128794] [A128794.P5928138870163825932.a, A128794.P2230672432098309614.a] [A069229, A069229.P9777305323734948243.a]

end A128794

/-! ## A128794.P12171808827827804217

`(n*A000079(n))^3`
-/

namespace A128794.P12171808827827804217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A000079 n) ^ 3

end

end A128794.P12171808827827804217

namespace A128794

/-- `(n*A000079(n))^3` -/
def P12171808827827804217.Spec : Prop :=
  ∀ n, P12171808827827804217.a n = A128794 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12171808827827804217.correct : P12171808827827804217.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128794] [A128794.P12171808827827804217.a, A128794.P2230672432098309614.a] [A000079, A000079.P10855139691139572931.a]

end A128794

/-! ## A128794.P15370783854744161060

`(n*A155559(n))^3`
-/

namespace A128794.P15370783854744161060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A155559 n) ^ 3

end

end A128794.P15370783854744161060

namespace A128794

/-- `(n*A155559(n))^3` -/
def P15370783854744161060.Spec : Prop :=
  ∀ n, P15370783854744161060.a n = A128794 n

end A128794

/-! ## A128794.P8917750888691789395

`(n*A171449(n))^3`
-/

namespace A128794.P8917750888691789395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A171449 n) ^ 3

end

end A128794.P8917750888691789395

namespace A128794

/-- `(n*A171449(n))^3` -/
def P8917750888691789395.Spec : Prop :=
  ∀ n, P8917750888691789395.a n = A128794 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8917750888691789395.correct : P8917750888691789395.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128794] [A128794.P8917750888691789395.a, A128794.P2230672432098309614.a] [A171449, A171449.P7216295599149660589.a]

end A128794

/-! ## A128794.P4861008063918901079

`(n*A171559(n))^3`
-/

namespace A128794.P4861008063918901079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A171559 n) ^ 3

end

end A128794.P4861008063918901079

namespace A128794

/-- `(n*A171559(n))^3` -/
def P4861008063918901079.Spec : Prop :=
  ∀ n, P4861008063918901079.a n = A128794 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4861008063918901079.correct : P4861008063918901079.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128794] [A128794.P4861008063918901079.a, A128794.P2230672432098309614.a] [A171559, A171559.P874109426277526269.a]

end A128794

/-!
# A128795: a(n) = n^3*9^n.

The programs for A128795, the canonical program `A128795.P16103889940377404626` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128795 has offset 0).

The definition of A128795 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^3*9^n` (program `A128795.P16103889940377404626`, by `A128795.P16103889940377404626.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A128795.P16103889940377404626

`n^3*9^n`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A128795

/-- `n^3*9^n` -/
def P16103889940377404626.Spec : Prop :=
  ∀ n, (P16103889940377404626.a n : ℤ) = A128795 n

theorem P16103889940377404626.correct : P16103889940377404626.Spec := by
  intro n
  simp only [A128795]

end A128795

/-! ## A128795.P1721031981602906162

`record[A140303(n)²*A198063(n)]`
-/

namespace A128795.P1721031981602906162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140303 n ^ 2 * A198063 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A128795.P1721031981602906162

namespace A128795

/-- `record[A140303(n)²*A198063(n)]` -/
def P1721031981602906162.Spec : Prop :=
  ∀ n, P1721031981602906162.a n = A128795 n

end A128795

/-! ## A128795.P4039709604845388147

`A000244(n)*A168299(n)-A000244(n)`
-/

namespace A128795.P4039709604845388147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n * A168299 n - A000244 n

end

end A128795.P4039709604845388147

namespace A128795

/-- `A000244(n)*A168299(n)-A000244(n)` -/
def P4039709604845388147.Spec : Prop :=
  ∀ n, P4039709604845388147.a n = A128795 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4039709604845388147.correct : P4039709604845388147.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128795] [A128795.P4039709604845388147.a, A128795.P16103889940377404626.a] [A000244, A000244.P17162167222172810417.a, A168299, A168299.P11582015306639737325.a]

end A128795

/-! ## A128795.P9753460136179082482

`A002522(n)*A158749(n)-A158749(n)`
-/

namespace A128795.P9753460136179082482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 n * A158749 n - A158749 n

end

end A128795.P9753460136179082482

namespace A128795

/-- `A002522(n)*A158749(n)-A158749(n)` -/
def P9753460136179082482.Spec : Prop :=
  ∀ n, P9753460136179082482.a n = A128795 n

/-- Found by the tactic `unfold_references`. -/
theorem P9753460136179082482.correct : P9753460136179082482.Spec := by
  intro n
  simp only [A128795, Nat.add_sub_cancel, A128795.P9753460136179082482.a, A128795.P16103889940377404626.a, A002522, A002522.P3778392011853271743.a, A158749, A158749.P15906001908003361684.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128795

/-! ## A128795.P16008876542249409501

`A062074(2*n)/8`
-/

namespace A128795.P16008876542249409501
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062074 (2 * n) : ℚ) / 8

end

end A128795.P16008876542249409501

namespace A128795

/-- `A062074(2*n)/8` -/
def P16008876542249409501.Spec : Prop :=
  ∀ n, P16008876542249409501.a n = (A128795 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16008876542249409501.correct : P16008876542249409501.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128795] [A128795.P16008876542249409501.a, A128795.P16103889940377404626.a] [A062074, A062074.P4538995313456586985.a]

end A128795

/-! ## A128795.P8320280238620429269

`A127960(n)²/A028310(n)`
-/

namespace A128795.P8320280238620429269
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127960 n ^ 2 : ℚ) / (A028310 n : ℚ)

end

end A128795.P8320280238620429269

namespace A128795

/-- `A127960(n)²/A028310(n)` -/
def P8320280238620429269.Spec : Prop :=
  ∀ n, P8320280238620429269.a n = (A128795 n : ℚ)

end A128795

/-! ## A128795.P18330430510170696294

`A069996(n)*A128800(n+1)/A036289(n+1)`
-/

namespace A128795.P18330430510170696294
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A069996 n * A128800 (n + 1) : ℚ) / (A036289 (n + 1) : ℚ)

end

end A128795.P18330430510170696294

namespace A128795

/-- `A069996(n)*A128800(n+1)/A036289(n+1)` -/
def P18330430510170696294.Spec : Prop :=
  ∀ n, P18330430510170696294.a n = (A128795 n : ℚ)

end A128795

/-!
# A128796: a(n) = n*(n-1)*2^n.

The programs for A128796, the canonical program `A128796.P2345555735138113176` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128796 has offset 0).

The definition of A128796 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(n-1)*2^n` (program `A128796.P2345555735138113176`, by `A128796.P2345555735138113176.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A128796.P11001728018559904989

`(n²-n)*2^n`
-/

namespace A128796.P11001728018559904989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) - (n : ℤ)) * (2 ^ n : ℤ)

end

end A128796.P11001728018559904989

namespace A128796

/-- `(n²-n)*2^n` -/
def P11001728018559904989.Spec : Prop :=
  ∀ n, P11001728018559904989.a n = A128796 n

/-- Found by the tactic `unfold_ring`. -/
theorem P11001728018559904989.correct : P11001728018559904989.Spec := by
  intro n
  simp only [A128796, Nat.add_sub_cancel, A128796.P11001728018559904989.a, A128796.P2345555735138113176.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A128796

/-! ## A128796.P2345555735138113176

`n*(n-1)*2^n`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A128796

/-- `n*(n-1)*2^n` -/
def P2345555735138113176.Spec : Prop :=
  ∀ n, P2345555735138113176.a n = A128796 n

theorem P2345555735138113176.correct : P2345555735138113176.Spec := by
  intro n
  simp only [A128796]

end A128796

/-! ## A128796.P16850799947110993781

`ogf(8x^2/(1-6x+12x^2-8x^3))`
-/

namespace A128796.P16850799947110993781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 8] [1, -6, 12, -8] n

end

end A128796.P16850799947110993781

namespace A128796

/-- `ogf(8x^2/(1-6x+12x^2-8x^3))` -/
def P16850799947110993781.Spec : Prop :=
  ∀ n, P16850799947110993781.a n = A128796 n

/-- Found by the tactic `generating_function`. -/
theorem P16850799947110993781.correct : P16850799947110993781.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A128796, Nat.add_sub_cancel, A128796.P16850799947110993781.a, A128796.P2345555735138113176.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A128796

/-! ## A128796.P11805824973254112541

`C(n, 2)/2^-(n+1)`
-/

namespace A128796.P11805824973254112541
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℚ) / (2 : ℚ) ^ (-(n + 1 : ℤ) : ℤ)

end

end A128796.P11805824973254112541

namespace A128796

/-- `C(n, 2)/2^-(n+1)` -/
def P11805824973254112541.Spec : Prop :=
  ∀ n, P11805824973254112541.a n = (A128796 n : ℚ)

end A128796

/-! ## A128796.P2443695902987700953

`lcm(n, n-1)/2^-n`
-/

namespace A128796.P2443695902987700953
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (n : ℤ) ((n : ℤ) - 1) : ℚ) / (2 : ℚ) ^ (-(n : ℤ) : ℤ)

end

end A128796.P2443695902987700953

namespace A128796

/-- `lcm(n, n-1)/2^-n` -/
def P2443695902987700953.Spec : Prop :=
  ∀ n, P2443695902987700953.a n = (A128796 n : ℚ)

end A128796

/-! ## A128796.P586749570946468415

`abs(n*A159964(n))`
-/

namespace A128796.P586749570946468415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) * A159964 n|

end

end A128796.P586749570946468415

namespace A128796

/-- `abs(n*A159964(n))` -/
def P586749570946468415.Spec : Prop :=
  ∀ n, P586749570946468415.a n = A128796 n

end A128796

/-! ## A128796.P14366296839555628963

`A100381(n)+A100381(n)`
-/

namespace A128796.P14366296839555628963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100381 n + A100381 n

end

end A128796.P14366296839555628963

namespace A128796

/-- `A100381(n)+A100381(n)` -/
def P14366296839555628963.Spec : Prop :=
  ∀ n, P14366296839555628963.a n = A128796 n

/-- Found by the tactic `unfold_references`. -/
theorem P14366296839555628963.correct : P14366296839555628963.Spec := by
  intro n
  simp only [A128796, Nat.add_sub_cancel, A128796.P14366296839555628963.a, A128796.P2345555735138113176.a, A100381, A100381.P11000662029855507408.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128796

/-! ## A128796.P16699213137256618230

`A178987(n)+A084857(n)`
-/

namespace A128796.P16699213137256618230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178987 n + A084857 n

end

end A128796.P16699213137256618230

namespace A128796

/-- `A178987(n)+A084857(n)` -/
def P16699213137256618230.Spec : Prop :=
  ∀ n, P16699213137256618230.a n = A128796 n

end A128796

/-! ## A128796.P16322138468266388528

`A007758(n)-A036289(n)`
-/

namespace A128796.P16322138468266388528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007758 n - A036289 n

end

end A128796.P16322138468266388528

namespace A128796

/-- `A007758(n)-A036289(n)` -/
def P16322138468266388528.Spec : Prop :=
  ∀ n, P16322138468266388528.a n = A128796 n

/-- Found by the tactic `unfold_references`. -/
theorem P16322138468266388528.correct : P16322138468266388528.Spec := by
  intro n
  simp only [A128796, Nat.add_sub_cancel, A128796.P16322138468266388528.a, A128796.P2345555735138113176.a, A007758, A007758.P17176775618145894956.a, A036289, A036289.P13525419631139213940.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128796

/-! ## A128796.P12912817545249997145

`A086950(n)-A001787(n)`
-/

namespace A128796.P12912817545249997145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086950 n - A001787 n

end

end A128796.P12912817545249997145

namespace A128796

/-- `A086950(n)-A001787(n)` -/
def P12912817545249997145.Spec : Prop :=
  ∀ n, P12912817545249997145.a n = A128796 n

end A128796

/-! ## A128796.P5520522684324178963

`A014477(n)-A130129(n)`
-/

namespace A128796.P5520522684324178963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014477 n - A130129 n

end

end A128796.P5520522684324178963

namespace A128796

/-- `A014477(n)-A130129(n)` -/
def P5520522684324178963.Spec : Prop :=
  ∀ n, P5520522684324178963.a n = A128796 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5520522684324178963.correct : P5520522684324178963.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128796] [A128796.P5520522684324178963.a, A128796.P2345555735138113176.a] [A014477, A014477.P15801602020113746063.a, A130129, A130129.P11653450629785786375.a]

end A128796

/-! ## A128796.P7697334446488599141

`A248917(n)-A002064(n)`
-/

namespace A128796.P7697334446488599141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248917 n - A002064 n

end

end A128796.P7697334446488599141

namespace A128796

/-- `A248917(n)-A002064(n)` -/
def P7697334446488599141.Spec : Prop :=
  ∀ n, P7697334446488599141.a n = A128796 n

/-- Found by the tactic `unfold_references`. -/
theorem P7697334446488599141.correct : P7697334446488599141.Spec := by
  intro n
  simp only [A128796, Nat.add_sub_cancel, A128796.P7697334446488599141.a, A128796.P2345555735138113176.a, A002064, A002064.P16424863031535762998.a, A248917, A248917.P11121051063052159615.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128796

/-! ## A128796.P13966162043820812758

`A276041(n)-A014480(n)`
-/

namespace A128796.P13966162043820812758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276041 n - A014480 n

end

end A128796.P13966162043820812758

namespace A128796

/-- `A276041(n)-A014480(n)` -/
def P13966162043820812758.Spec : Prop :=
  ∀ n, P13966162043820812758.a n = A128796 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13966162043820812758.correct : P13966162043820812758.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128796] [A128796.P13966162043820812758.a, A128796.P2345555735138113176.a] [A014480, A014480.P10023141099273982588.a, A276041, A276041.P16318605907472583512.a]

end A128796

/-! ## A128796.P4653295571881676531

`lcm(A036289(n), A159964(n))`
-/

namespace A128796.P4653295571881676531
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A036289 n) (A159964 n)

end

end A128796.P4653295571881676531

namespace A128796

/-- `lcm(A036289(n), A159964(n))` -/
def P4653295571881676531.Spec : Prop :=
  ∀ n, (P4653295571881676531.a n : ℤ) = A128796 n

end A128796

/-! ## A128796.P9636954081784382072

`A178987(n+1)+A052481(n)`
-/

namespace A128796.P9636954081784382072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178987 (n + 1) + A052481 n

end

end A128796.P9636954081784382072

namespace A128796

/-- `A178987(n+1)+A052481(n)` -/
def P9636954081784382072.Spec : Prop :=
  ∀ n, P9636954081784382072.a n = A128796 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9636954081784382072.correct : P9636954081784382072.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128796] [A128796.P9636954081784382072.a, A128796.P2345555735138113176.a] [A052481, A052481.P12009171480250880183.a, A178987, A178987.P12516379404190588547.a]

end A128796

/-! ## A128796.P17720784788030113658

`A007758(n)+1-A002064(n)`
-/

namespace A128796.P17720784788030113658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007758 n + (1 - A002064 n)

end

end A128796.P17720784788030113658

namespace A128796

/-- `A007758(n)+1-A002064(n)` -/
def P17720784788030113658.Spec : Prop :=
  ∀ n, P17720784788030113658.a n = A128796 n

/-- Found by the tactic `unfold_references`. -/
theorem P17720784788030113658.correct : P17720784788030113658.Spec := by
  intro n
  simp only [A128796, Nat.add_sub_cancel, A128796.P17720784788030113658.a, A128796.P2345555735138113176.a, A002064, A002064.P16424863031535762998.a, A007758, A007758.P17176775618145894956.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128796

/-! ## A128796.P2923441586176934157

`A055580(n)-A003261(n+1)`
-/

namespace A128796.P2923441586176934157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055580 n - A003261 (n + 1)

end

end A128796.P2923441586176934157

namespace A128796

/-- `A055580(n)-A003261(n+1)` -/
def P2923441586176934157.Spec : Prop :=
  ∀ n, P2923441586176934157.a n = A128796 n

/-- Found by the tactic `unfold_references`. -/
theorem P2923441586176934157.correct : P2923441586176934157.Spec := by
  intro n
  simp only [A128796, Nat.add_sub_cancel, A128796.P2923441586176934157.a, A128796.P2345555735138113176.a, A003261, A003261.P10775905742820185947.a, A055580, A055580.P7902495367089633892.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128796

/-! ## A128796.P8694888290454616798

`A007758(n)-A097064(n+1)`
-/

namespace A128796.P8694888290454616798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007758 n - A097064 (n + 1)

end

end A128796.P8694888290454616798

namespace A128796

/-- `A007758(n)-A097064(n+1)` -/
def P8694888290454616798.Spec : Prop :=
  ∀ n, P8694888290454616798.a n = A128796 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8694888290454616798.correct : P8694888290454616798.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128796] [A128796.P8694888290454616798.a, A128796.P2345555735138113176.a] [A007758, A007758.P17176775618145894956.a, A097064, A097064.P2572803576421402787.a]

end A128796

/-! ## A128796.P7688874460719306207

`A248917(n)-(A036289(n)+1)`
-/

namespace A128796.P7688874460719306207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248917 n - (A036289 n + 1)

end

end A128796.P7688874460719306207

namespace A128796

/-- `A248917(n)-(A036289(n)+1)` -/
def P7688874460719306207.Spec : Prop :=
  ∀ n, P7688874460719306207.a n = A128796 n

/-- Found by the tactic `unfold_references`. -/
theorem P7688874460719306207.correct : P7688874460719306207.Spec := by
  intro n
  simp only [A128796, Nat.add_sub_cancel, A128796.P7688874460719306207.a, A128796.P2345555735138113176.a, A036289, A036289.P13525419631139213940.a, A248917, A248917.P11121051063052159615.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128796

/-! ## A128796.P16834228159197594869

`A196508(n)-A028399(n+2)`
-/

namespace A128796.P16834228159197594869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196508 n - A028399 (n + 2)

end

end A128796.P16834228159197594869

namespace A128796

/-- `A196508(n)-A028399(n+2)` -/
def P16834228159197594869.Spec : Prop :=
  ∀ n, P16834228159197594869.a n = A128796 n

/-- Found by the tactic `unfold_references`. -/
theorem P16834228159197594869.correct : P16834228159197594869.Spec := by
  intro n
  simp only [A128796, Nat.add_sub_cancel, A128796.P16834228159197594869.a, A128796.P2345555735138113176.a, A028399, A028399.P13231387857369289055.a, A196508, A196508.P5950256969241296671.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128796

/-!
# A128797: a(n) = (n^2-n)*3^n.

The programs for A128797, the canonical program `A128797.P16414781802524646076` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128797 has offset 0).

The definition of A128797 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n²-n)*3^n` (program `A128797.P16414781802524646076`, by `A128797.P16414781802524646076.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A128797.P16414781802524646076

`(n²-n)*3^n`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A128797

/-- `(n²-n)*3^n` -/
def P16414781802524646076.Spec : Prop :=
  ∀ n, P16414781802524646076.a n = A128797 n

theorem P16414781802524646076.correct : P16414781802524646076.Spec := by
  intro n
  simp only [A128797]

end A128797

/-! ## A128797.P10424531896118936494

`ogf(18x^2/(1-9x+27x^2-27x^3))`
-/

namespace A128797.P10424531896118936494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 18] [1, -9, 27, -27] n

end

end A128797.P10424531896118936494

namespace A128797

/-- `ogf(18x^2/(1-9x+27x^2-27x^3))` -/
def P10424531896118936494.Spec : Prop :=
  ∀ n, P10424531896118936494.a n = A128797 n

/-- Found by the tactic `generating_function`. -/
theorem P10424531896118936494.correct : P10424531896118936494.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A128797, Nat.add_sub_cancel, A128797.P10424531896118936494.a, A128797.P16414781802524646076.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A128797

/-! ## A128797.P14913268861191883822

`Δ[3^n]*C(n, 2)`
-/

namespace A128797.P14913268861191883822
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * (Nat.choose n 2 : ℤ)

end

end A128797.P14913268861191883822

namespace A128797

/-- `Δ[3^n]*C(n, 2)` -/
def P14913268861191883822.Spec : Prop :=
  ∀ n, P14913268861191883822.a n = A128797 n

/-- Found by the tactic `unfold_references`. -/
theorem P14913268861191883822.correct : P14913268861191883822.Spec := by
  intro n
  simp only [A128797, Nat.add_sub_cancel, A128797.P14913268861191883822.f1, A128797.P14913268861191883822.a, A128797.P16414781802524646076.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128797

/-! ## A128797.P16916981428246189069

`2*C(n, 2)/3^-n`
-/

namespace A128797.P16916981428246189069
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * Nat.choose n 2 : ℚ) / (3 : ℚ) ^ (-(n : ℤ) : ℤ)

end

end A128797.P16916981428246189069

namespace A128797

/-- `2*C(n, 2)/3^-n` -/
def P16916981428246189069.Spec : Prop :=
  ∀ n, P16916981428246189069.a n = (A128797 n : ℚ)

end A128797

/-! ## A128797.P16295976049813462433

`lcm(n, n-1)/3^-n`
-/

namespace A128797.P16295976049813462433
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (n : ℤ) ((n : ℤ) - 1) : ℚ) / (3 : ℚ) ^ (-(n : ℤ) : ℤ)

end

end A128797.P16295976049813462433

namespace A128797

/-- `lcm(n, n-1)/3^-n` -/
def P16295976049813462433.Spec : Prop :=
  ∀ n, P16295976049813462433.a n = (A128797 n : ℚ)

end A128797

/-! ## A128797.P1924250185874290962

`lcm(2, (n-1)*3^n*n)`
-/

namespace A128797.P1924250185874290962
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (((n : ℤ) - 1) * (3 ^ n : ℤ) * (n : ℤ))

end

end A128797.P1924250185874290962

namespace A128797

/-- `lcm(2, (n-1)*3^n*n)` -/
def P1924250185874290962.Spec : Prop :=
  ∀ n, (P1924250185874290962.a n : ℤ) = A128797 n

end A128797

/-! ## A128797.P4358052454593479687

`3^n*∑[a(n-1)+2]` with `a(0)=0, a(1)=0`
-/

namespace A128797.P4358052454593479687
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A128797.P4358052454593479687

namespace A128797

/-- `3^n*∑[a(n-1)+2]` -/
def P4358052454593479687.Spec : Prop :=
  ∀ n, (P4358052454593479687.a n : ℤ) = A128797 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4358052454593479687.correct : P4358052454593479687.Spec := by
  sequence_tactic Tactics.keepers_merged [A128797] [A128797.P4358052454593479687.f1, A128797.P4358052454593479687.a, A128797.P16414781802524646076.a] []

end A128797

/-! ## A128797.P5351523024769601256

`xor(1, n*abs(1-n)*3^n+1)`
-/

namespace A128797.P5351523024769601256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((n : ℤ) * |1 - (n : ℤ)| * (3 ^ n : ℤ) + 1)

end

end A128797.P5351523024769601256

namespace A128797

/-- `xor(1, n*abs(1-n)*3^n+1)` -/
def P5351523024769601256.Spec : Prop :=
  ∀ n, P5351523024769601256.a n = A128797 n

end A128797

/-! ## A128797.P6517952676440537794

`2*A161680(n)/3^-n`
-/

namespace A128797.P6517952676440537794
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A161680 n : ℚ) / (3 : ℚ) ^ (-(n : ℤ) : ℤ)

end

end A128797.P6517952676440537794

namespace A128797

/-- `2*A161680(n)/3^-n` -/
def P6517952676440537794.Spec : Prop :=
  ∀ n, P6517952676440537794.a n = (A128797 n : ℚ)

end A128797

/-! ## A128797.P4198169168431622008

`(A036290(n)+1)*(n-1)+1-n`
-/

namespace A128797.P4198169168431622008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A036290 n + 1) * ((n : ℤ) - 1) + 1 - (n : ℤ)

end

end A128797.P4198169168431622008

namespace A128797

/-- `(A036290(n)+1)*(n-1)+1-n` -/
def P4198169168431622008.Spec : Prop :=
  ∀ n, P4198169168431622008.a n = A128797 n

/-- Found by the tactic `unfold_references`. -/
theorem P4198169168431622008.correct : P4198169168431622008.Spec := by
  intro n
  simp only [A128797, Nat.add_sub_cancel, A128797.P4198169168431622008.a, A128797.P16414781802524646076.a, A036290, A036290.P13464595081009669665.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128797

/-! ## A128797.P6235297111752874564

`A127960(n)-A036290(n)`
-/

namespace A128797.P6235297111752874564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127960 n - A036290 n

end

end A128797.P6235297111752874564

namespace A128797

/-- `A127960(n)-A036290(n)` -/
def P6235297111752874564.Spec : Prop :=
  ∀ n, P6235297111752874564.a n = A128797 n

/-- Found by the tactic `unfold_references`. -/
theorem P6235297111752874564.correct : P6235297111752874564.Spec := by
  intro n
  simp only [A128797, Nat.add_sub_cancel, A128797.P6235297111752874564.a, A128797.P16414781802524646076.a, A036290, A036290.P13464595081009669665.a, A127960, A127960.P1454755808448748578.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128797

/-! ## A128797.P16127358056201188283

`A127960(n)-n*A000244(n)`
-/

namespace A128797.P16127358056201188283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127960 n - (n : ℤ) * A000244 n

end

end A128797.P16127358056201188283

namespace A128797

/-- `A127960(n)-n*A000244(n)` -/
def P16127358056201188283.Spec : Prop :=
  ∀ n, P16127358056201188283.a n = A128797 n

/-- Found by the tactic `unfold_references`. -/
theorem P16127358056201188283.correct : P16127358056201188283.Spec := by
  intro n
  simp only [A128797, Nat.add_sub_cancel, A128797.P16127358056201188283.a, A128797.P16414781802524646076.a, A000244, A000244.P17162167222172810417.a, A127960, A127960.P1454755808448748578.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128797

/-! ## A128797.P14049822806798907040

`A116138(n)-A036290(n)-A036290(n)`
-/

namespace A128797.P14049822806798907040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116138 n - A036290 n - A036290 n

end

end A128797.P14049822806798907040

namespace A128797

/-- `A116138(n)-A036290(n)-A036290(n)` -/
def P14049822806798907040.Spec : Prop :=
  ∀ n, P14049822806798907040.a n = A128797 n

/-- Found by the tactic `unfold_references`. -/
theorem P14049822806798907040.correct : P14049822806798907040.Spec := by
  intro n
  simp only [A128797, Nat.add_sub_cancel, A128797.P14049822806798907040.a, A128797.P16414781802524646076.a, A036290, A036290.P13464595081009669665.a, A116138, A116138.P12016771194482355886.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128797

/-! ## A128797.P13151561627769643615

`A000244(n)*A002061(n)-A000244(n)`
-/

namespace A128797.P13151561627769643615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n * A002061 n - A000244 n

end

end A128797.P13151561627769643615

namespace A128797

/-- `A000244(n)*A002061(n)-A000244(n)` -/
def P13151561627769643615.Spec : Prop :=
  ∀ n, P13151561627769643615.a n = A128797 n

/-- Found by the tactic `unfold_references`. -/
theorem P13151561627769643615.correct : P13151561627769643615.Spec := by
  intro n
  simp only [A128797, Nat.add_sub_cancel, A128797.P13151561627769643615.a, A128797.P16414781802524646076.a, A000244, A000244.P17162167222172810417.a, A002061, A002061.P13016590216674735232.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128797

/-! ## A128797.P11103290418030417562

`A127960(n)-A127960(n)/A028310(n)`
-/

namespace A128797.P11103290418030417562
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127960 n : ℚ) - (A127960 n : ℚ) / (A028310 n : ℚ)

end

end A128797.P11103290418030417562

namespace A128797

/-- `A127960(n)-A127960(n)/A028310(n)` -/
def P11103290418030417562.Spec : Prop :=
  ∀ n, P11103290418030417562.a n = (A128797 n : ℚ)

end A128797

/-! ## A128797.P5660691912847769182

`A128800(n)/2^n`
-/

namespace A128797.P5660691912847769182
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128800 n : ℚ) / (2 ^ n : ℚ)

end

end A128797.P5660691912847769182

namespace A128797

/-- `A128800(n)/2^n` -/
def P5660691912847769182.Spec : Prop :=
  ∀ n, P5660691912847769182.a n = (A128797 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5660691912847769182.correct : P5660691912847769182.Spec := by
  sequence_tactic Tactics.window7_closers_references [A128797] [A128797.P5660691912847769182.a, A128797.P16414781802524646076.a] [A128800, A128800.P8865242343372732918.a]

end A128797

/-! ## A128797.P178964423905025397

`A128803(n)/3^n`
-/

namespace A128797.P178964423905025397
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128803 n : ℚ) / (3 ^ n : ℚ)

end

end A128797.P178964423905025397

namespace A128797

/-- `A128803(n)/3^n` -/
def P178964423905025397.Spec : Prop :=
  ∀ n, P178964423905025397.a n = (A128797 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P178964423905025397.correct : P178964423905025397.Spec := by
  sequence_tactic Tactics.window7_closers_references [A128797] [A128797.P178964423905025397.a, A128797.P16414781802524646076.a] [A128803, A128803.P4280394860633928794.a]

end A128797

/-! ## A128797.P8772059256355628806

`A036290(n)²/A000244(n)-A036290(n)`
-/

namespace A128797.P8772059256355628806
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A036290 n ^ 2 : ℚ) / (A000244 n : ℚ) - (A036290 n : ℚ)

end

end A128797.P8772059256355628806

namespace A128797

/-- `A036290(n)²/A000244(n)-A036290(n)` -/
def P8772059256355628806.Spec : Prop :=
  ∀ n, P8772059256355628806.a n = (A128797 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P8772059256355628806.correct : P8772059256355628806.Spec := by
  sequence_tactic Tactics.window7_closers_references [A128797] [A128797.P8772059256355628806.a, A128797.P16414781802524646076.a] [A000244, A000244.P17162167222172810417.a, A036290, A036290.P13464595081009669665.a]

end A128797

/-!
# A128798: a(n) = n*(n-1)*4^n.

The programs for A128798, the canonical program `A128798.P11634242177375116821` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128798 has offset 0).

The definition of A128798 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(n-1)*4^n` (program `A128798.P11634242177375116821`, by `A128798.P11634242177375116821.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A128798.P12672053167085855813

`(n²-n)*4^n`
-/

namespace A128798.P12672053167085855813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) - (n : ℤ)) * (4 ^ n : ℤ)

end

end A128798.P12672053167085855813

namespace A128798

/-- `(n²-n)*4^n` -/
def P12672053167085855813.Spec : Prop :=
  ∀ n, P12672053167085855813.a n = A128798 n

/-- Found by the tactic `unfold_ring`. -/
theorem P12672053167085855813.correct : P12672053167085855813.Spec := by
  intro n
  simp only [A128798, Nat.add_sub_cancel, A128798.P12672053167085855813.a, A128798.P11634242177375116821.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A128798

/-! ## A128798.P11634242177375116821

`n*(n-1)*4^n`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A128798

/-- `n*(n-1)*4^n` -/
def P11634242177375116821.Spec : Prop :=
  ∀ n, P11634242177375116821.a n = A128798 n

theorem P11634242177375116821.correct : P11634242177375116821.Spec := by
  intro n
  simp only [A128798]

end A128798

/-! ## A128798.P12568964495633661087

`ogf(32x^2/(1-12x+48x^2-64x^3))`
-/

namespace A128798.P12568964495633661087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 32] [1, -12, 48, -64] n

end

end A128798.P12568964495633661087

namespace A128798

/-- `ogf(32x^2/(1-12x+48x^2-64x^3))` -/
def P12568964495633661087.Spec : Prop :=
  ∀ n, P12568964495633661087.a n = A128798 n

/-- Found by the tactic `generating_function`. -/
theorem P12568964495633661087.correct : P12568964495633661087.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A128798, Nat.add_sub_cancel, A128798.P12568964495633661087.a, A128798.P11634242177375116821.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A128798

/-! ## A128798.P9975812323662206248

`lcm(n-1, n)/4^-n`
-/

namespace A128798.P9975812323662206248
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm ((n : ℤ) - 1) (n : ℤ) : ℚ) / (4 : ℚ) ^ (-(n : ℤ) : ℤ)

end

end A128798.P9975812323662206248

namespace A128798

/-- `lcm(n-1, n)/4^-n` -/
def P9975812323662206248.Spec : Prop :=
  ∀ n, P9975812323662206248.a n = (A128798 n : ℚ)

end A128798

/-! ## A128798.P5207324664138403918

`4^(n+1)*C(n, 2)/2`
-/

namespace A128798.P5207324664138403918
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 ^ (n + 1) * Nat.choose n 2 : ℚ) / 2

end

end A128798.P5207324664138403918

namespace A128798

/-- `4^(n+1)*C(n, 2)/2` -/
def P5207324664138403918.Spec : Prop :=
  ∀ n, P5207324664138403918.a n = (A128798 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5207324664138403918.correct : P5207324664138403918.Spec := by
  intro n
  simp only [A128798, Nat.add_sub_cancel, A128798.P5207324664138403918.a, A128798.P11634242177375116821.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128798

/-! ## A128798.P14417089358264634026

`A128782(n)-A018215(n)`
-/

namespace A128798.P14417089358264634026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128782 n - A018215 n

end

end A128798.P14417089358264634026

namespace A128798

/-- `A128782(n)-A018215(n)` -/
def P14417089358264634026.Spec : Prop :=
  ∀ n, P14417089358264634026.a n = A128798 n

/-- Found by the tactic `unfold_references`. -/
theorem P14417089358264634026.correct : P14417089358264634026.Spec := by
  intro n
  simp only [A128798, Nat.add_sub_cancel, A128798.P14417089358264634026.a, A128798.P11634242177375116821.a, A018215, A018215.P2890906494214168874.a, A128782, A128782.P8267303298175215525.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128798

/-! ## A128798.P9397803478683701984

`A036289(n)²-A018215(n)`
-/

namespace A128798.P9397803478683701984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036289 n ^ 2 - A018215 n

end

end A128798.P9397803478683701984

namespace A128798

/-- `A036289(n)²-A018215(n)` -/
def P9397803478683701984.Spec : Prop :=
  ∀ n, P9397803478683701984.a n = A128798 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9397803478683701984.correct : P9397803478683701984.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128798] [A128798.P9397803478683701984.a, A128798.P11634242177375116821.a] [A018215, A018215.P2890906494214168874.a, A036289, A036289.P13525419631139213940.a]

end A128798

/-! ## A128798.P17212909972290226970

`A116144(n)-A036289(2*n)`
-/

namespace A128798.P17212909972290226970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116144 n - A036289 (2 * n)

end

end A128798.P17212909972290226970

namespace A128798

/-- `A116144(n)-A036289(2*n)` -/
def P17212909972290226970.Spec : Prop :=
  ∀ n, P17212909972290226970.a n = A128798 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17212909972290226970.correct : P17212909972290226970.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A128798] [A128798.P17212909972290226970.a, A128798.P11634242177375116821.a] [A036289, A036289.P13525419631139213940.a, A116144, A116144.P18441866221327377996.a]

end A128798

/-! ## A128798.P15355681491730478635

`lcm(2, A036289(n)*A159964(n))`
-/

namespace A128798.P15355681491730478635
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A036289 n * A159964 n)

end

end A128798.P15355681491730478635

namespace A128798

/-- `lcm(2, A036289(n)*A159964(n))` -/
def P15355681491730478635.Spec : Prop :=
  ∀ n, (P15355681491730478635.a n : ℤ) = A128798 n

end A128798

/-! ## A128798.P10188242922470734499

`A001815(2*n)-A274497(2*n)`
-/

namespace A128798.P10188242922470734499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001815 (2 * n) - A274497 (2 * n)

end

end A128798.P10188242922470734499

namespace A128798

/-- `A001815(2*n)-A274497(2*n)` -/
def P10188242922470734499.Spec : Prop :=
  ∀ n, P10188242922470734499.a n = A128798 n

end A128798

/-! ## A128798.P14574627463825529915

`A097064(n+1)²-A001787(2*n)`
-/

namespace A128798.P14574627463825529915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097064 (n + 1) ^ 2 - A001787 (2 * n)

end

end A128798.P14574627463825529915

namespace A128798

/-- `A097064(n+1)²-A001787(2*n)` -/
def P14574627463825529915.Spec : Prop :=
  ∀ n, P14574627463825529915.a n = A128798 n

end A128798

/-! ## A128798.P1036709212684345919

`A340257(2*n)-A001787(n+1)²`
-/

namespace A128798.P1036709212684345919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340257 (2 * n) - A001787 (n + 1) ^ 2

end

end A128798.P1036709212684345919

namespace A128798

/-- `A340257(2*n)-A001787(n+1)²` -/
def P1036709212684345919.Spec : Prop :=
  ∀ n, P1036709212684345919.a n = A128798 n

end A128798

/-! ## A128798.P2664171362719830373

`(2*A001787(n))²-A001787(2*n)`
-/

namespace A128798.P2664171362719830373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * A001787 n) ^ 2 - A001787 (2 * n)

end

end A128798.P2664171362719830373

namespace A128798

/-- `(2*A001787(n))²-A001787(2*n)` -/
def P2664171362719830373.Spec : Prop :=
  ∀ n, P2664171362719830373.a n = A128798 n

end A128798

/-! ## A128798.P5373269129151369665

`A011782(n+1)²*A050187(2*n)/2`
-/

namespace A128798.P5373269129151369665
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A011782 (n + 1) ^ 2 * A050187 (2 * n) : ℚ) / 2

end

end A128798.P5373269129151369665

namespace A128798

/-- `A011782(n+1)²*A050187(2*n)/2` -/
def P5373269129151369665.Spec : Prop :=
  ∀ n, P5373269129151369665.a n = (A128798 n : ℚ)

end A128798

/-! ## A128798.P12384449164578676251

`A300451(2*n)-A081908(2*n+1)/2`
-/

namespace A128798.P12384449164578676251
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A300451 (2 * n) : ℚ) - (A081908 (2 * n + 1) : ℚ) / 2

end

end A128798.P12384449164578676251

namespace A128798

/-- `A300451(2*n)-A081908(2*n+1)/2` -/
def P12384449164578676251.Spec : Prop :=
  ∀ n, P12384449164578676251.a n = (A128798 n : ℚ)

end A128798

/-! ## A128798.P10032882011158265508

`A011782(2*n+1)*A050187(2*n)/2`
-/

namespace A128798.P10032882011158265508
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A011782 (2 * n + 1) * A050187 (2 * n) : ℚ) / 2

end

end A128798.P10032882011158265508

namespace A128798

/-- `A011782(2*n+1)*A050187(2*n)/2` -/
def P10032882011158265508.Spec : Prop :=
  ∀ n, P10032882011158265508.a n = (A128798 n : ℚ)

end A128798

/-! ## A128798.P17449699334369424578

`A139756(2*n+1)*A289207(2*n)/2`
-/

namespace A128798.P17449699334369424578
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139756 (2 * n + 1) * A289207 (2 * n) : ℚ) / 2

end

end A128798.P17449699334369424578

namespace A128798

/-- `A139756(2*n+1)*A289207(2*n)/2` -/
def P17449699334369424578.Spec : Prop :=
  ∀ n, P17449699334369424578.a n = (A128798 n : ℚ)

end A128798

/-! ## A128798.P1395830885524559511

`(A356888(2*n+1)-A001787(2*n+1))/2`
-/

namespace A128798.P1395830885524559511
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A356888 (2 * n + 1) - A001787 (2 * n + 1) : ℚ) / 2

end

end A128798.P1395830885524559511

namespace A128798

/-- `(A356888(2*n+1)-A001787(2*n+1))/2` -/
def P1395830885524559511.Spec : Prop :=
  ∀ n, P1395830885524559511.a n = (A128798 n : ℚ)

end A128798

/-! ## A128798.P2868392060111347408

`A001815(2*n)-A001815(2*n+1)/(4*n+2)`
-/

namespace A128798.P2868392060111347408
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001815 (2 * n) : ℚ) - (A001815 (2 * n + 1) : ℚ) / (4 * n + 2 : ℚ)

end

end A128798.P2868392060111347408

namespace A128798

/-- `A001815(2*n)-A001815(2*n+1)/(4*n+2)` -/
def P2868392060111347408.Spec : Prop :=
  ∀ n, P2868392060111347408.a n = (A128798 n : ℚ)

end A128798

/-! ## A128798.P4572377601299906637

`A128796(n)*A276041(n)/A002061(n+1)`
-/

namespace A128798.P4572377601299906637
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128796 n * A276041 n : ℚ) / (A002061 (n + 1) : ℚ)

end

end A128798.P4572377601299906637

namespace A128798

/-- `A128796(n)*A276041(n)/A002061(n+1)` -/
def P4572377601299906637.Spec : Prop :=
  ∀ n, P4572377601299906637.a n = (A128798 n : ℚ)

end A128798

/-!
# A128799: a(n) = n*(n-1)*5^n.

The programs for A128799, the canonical program `A128799.P2138756944582292063` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A128799 has offset 0).

The definition of A128799 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(n-1)*5^n` (program `A128799.P2138756944582292063`, by `A128799.P2138756944582292063.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A128799.P12750771605096695499

`(n²-n)*5^n`
-/

namespace A128799.P12750771605096695499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) - (n : ℤ)) * (5 ^ n : ℤ)

end

end A128799.P12750771605096695499

namespace A128799

/-- `(n²-n)*5^n` -/
def P12750771605096695499.Spec : Prop :=
  ∀ n, P12750771605096695499.a n = A128799 n

/-- Found by the tactic `unfold_ring`. -/
theorem P12750771605096695499.correct : P12750771605096695499.Spec := by
  intro n
  simp only [A128799, Nat.add_sub_cancel, A128799.P12750771605096695499.a, A128799.P2138756944582292063.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A128799

/-! ## A128799.P2138756944582292063

`n*(n-1)*5^n`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A128799

/-- `n*(n-1)*5^n` -/
def P2138756944582292063.Spec : Prop :=
  ∀ n, P2138756944582292063.a n = A128799 n

theorem P2138756944582292063.correct : P2138756944582292063.Spec := by
  intro n
  simp only [A128799]

end A128799

/-! ## A128799.P1874715120977077589

`15*a(n-1)-75*a(n-2)+125*a(n-3)` with `a(0)=0, a(1)=0, a(2)=50`
-/

namespace A128799.P1874715120977077589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 50] fun n a =>
  15 * a (n - 1) - 75 * a (n - 2) + 125 * a (n - 3)

end

end A128799.P1874715120977077589

namespace A128799

/-- `15*a(n-1)-75*a(n-2)+125*a(n-3)` -/
def P1874715120977077589.Spec : Prop :=
  ∀ n, P1874715120977077589.a n = A128799 n

/-- Found by the tactic `recursion_induction`. -/
theorem P1874715120977077589.correct : P1874715120977077589.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A128799, Nat.add_sub_cancel, A128799.P1874715120977077589.a, A128799.P2138756944582292063.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A128799, Nat.add_sub_cancel, A128799.P1874715120977077589.a, A128799.P2138756944582292063.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A128799

/-! ## A128799.P1046196708996678429

`ogf(50x^2/(1-15x+75x^2-125x^3))`
-/

namespace A128799.P1046196708996678429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 50] [1, -15, 75, -125] n

end

end A128799.P1046196708996678429

namespace A128799

/-- `ogf(50x^2/(1-15x+75x^2-125x^3))` -/
def P1046196708996678429.Spec : Prop :=
  ∀ n, P1046196708996678429.a n = A128799 n

/-- Found by the tactic `generating_function`. -/
theorem P1046196708996678429.correct : P1046196708996678429.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A128799, Nat.add_sub_cancel, A128799.P1046196708996678429.a, A128799.P2138756944582292063.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A128799

/-! ## A128799.P10480980445937205694

`lcm(n, n-1)/5^-n`
-/

namespace A128799.P10480980445937205694
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (n : ℤ) ((n : ℤ) - 1) : ℚ) / (5 : ℚ) ^ (-(n : ℤ) : ℤ)

end

end A128799.P10480980445937205694

namespace A128799

/-- `lcm(n, n-1)/5^-n` -/
def P10480980445937205694.Spec : Prop :=
  ∀ n, P10480980445937205694.a n = (A128799 n : ℚ)

end A128799

/-! ## A128799.P10180622765304261694

`4*C(n, 2)*5^n/2`
-/

namespace A128799.P10180622765304261694
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * Nat.choose n 2 * 5 ^ n : ℚ) / 2

end

end A128799.P10180622765304261694

namespace A128799

/-- `4*C(n, 2)*5^n/2` -/
def P10180622765304261694.Spec : Prop :=
  ∀ n, P10180622765304261694.a n = (A128799 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10180622765304261694.correct : P10180622765304261694.Spec := by
  intro n
  simp only [A128799, Nat.add_sub_cancel, A128799.P10180622765304261694.a, A128799.P2138756944582292063.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A128799

/-! ## A128799.P11692280004366660082

`A128784(n)-n*5^n`
-/

namespace A128799.P11692280004366660082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128784 n - (n * 5 ^ n : ℤ)

end

end A128799.P11692280004366660082

namespace A128799

/-- `A128784(n)-n*5^n` -/
def P11692280004366660082.Spec : Prop :=
  ∀ n, P11692280004366660082.a n = A128799 n

/-- Found by the tactic `unfold_references`. -/
theorem P11692280004366660082.correct : P11692280004366660082.Spec := by
  intro n
  simp only [A128799, Nat.add_sub_cancel, A128799.P11692280004366660082.a, A128799.P2138756944582292063.a, A128784, A128784.P7871800214283789235.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128799

/-! ## A128799.P7470706158357846238

`-((n-n²)*A000351(n))`
-/

namespace A128799.P7470706158357846238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(((n : ℤ) - (n ^ 2 : ℤ)) * A000351 n)

end

end A128799.P7470706158357846238

namespace A128799

/-- `-((n-n²)*A000351(n))` -/
def P7470706158357846238.Spec : Prop :=
  ∀ n, P7470706158357846238.a n = A128799 n

/-- Found by the tactic `unfold_references`. -/
theorem P7470706158357846238.correct : P7470706158357846238.Spec := by
  intro n
  simp only [A128799, Nat.add_sub_cancel, A128799.P7470706158357846238.a, A128799.P2138756944582292063.a, A000351, A000351.P3157381177678935815.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128799

/-! ## A128799.P5230418995826634645

`n*(A050916(n)-1)-(A050916(n)-1)`
-/

namespace A128799.P5230418995826634645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A050916 n - 1) - (A050916 n - 1)

end

end A128799.P5230418995826634645

namespace A128799

/-- `n*(A050916(n)-1)-(A050916(n)-1)` -/
def P5230418995826634645.Spec : Prop :=
  ∀ n, P5230418995826634645.a n = A128799 n

/-- Found by the tactic `unfold_references`. -/
theorem P5230418995826634645.correct : P5230418995826634645.Spec := by
  intro n
  simp only [A128799, Nat.add_sub_cancel, A128799.P5230418995826634645.a, A128799.P2138756944582292063.a, A050916, A050916.P966275114646513705.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128799

/-! ## A128799.P4974503275642118485

`A000351(n)*A002061(n)-A000351(n)`
-/

namespace A128799.P4974503275642118485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000351 n * A002061 n - A000351 n

end

end A128799.P4974503275642118485

namespace A128799

/-- `A000351(n)*A002061(n)-A000351(n)` -/
def P4974503275642118485.Spec : Prop :=
  ∀ n, P4974503275642118485.a n = A128799 n

/-- Found by the tactic `unfold_references`. -/
theorem P4974503275642118485.correct : P4974503275642118485.Spec := by
  intro n
  simp only [A128799, Nat.add_sub_cancel, A128799.P4974503275642118485.a, A128799.P2138756944582292063.a, A000351, A000351.P3157381177678935815.a, A002061, A002061.P13016590216674735232.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A128799

/-! ## A128799.P10941770562432493520

`A128963(A000007(n)+n)/(n+1)`
-/

namespace A128799.P10941770562432493520
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128963 (A000007 n + (n : ℤ)).toNat : ℚ) / (n + 1 : ℚ)

end

end A128799.P10941770562432493520

namespace A128799

/-- `A128963(A000007(n)+n)/(n+1)` -/
def P10941770562432493520.Spec : Prop :=
  ∀ n, P10941770562432493520.a n = (A128799 n : ℚ)

end A128799

/-! ## A128799.P10778099708112810592

`A000351(n)*A045991(n)/A028310(n)`
-/

namespace A128799.P10778099708112810592
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000351 n * A045991 n : ℚ) / (A028310 n : ℚ)

end

end A128799.P10778099708112810592

namespace A128799

/-- `A000351(n)*A045991(n)/A028310(n)` -/
def P10778099708112810592.Spec : Prop :=
  ∀ n, P10778099708112810592.a n = (A128799 n : ℚ)

end A128799

