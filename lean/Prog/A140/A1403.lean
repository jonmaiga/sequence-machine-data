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
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C051
import Seq.B000.C052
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
import Seq.B001.C013
import Seq.B001.C014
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
import Seq.B005.C003
import Seq.B006.C000
import Seq.B007.C001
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A140300: a(n) = 1024^n.

The programs for A140300, the canonical program `A140300.P3961732963358043709` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140300 has offset 0).

The definition of A140300 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A140300.P3961732963358043709

`2^(10*n)`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140300

/-- `2^(10*n)` -/
def P3961732963358043709.Spec : Prop :=
  ∀ n, (P3961732963358043709.a n : ℤ) = A140300 n

theorem P3961732963358043709.correct : P3961732963358043709.Spec := by
  intro n
  simp only [A140300]

end A140300

/-!
# A140302: b(n)=A000749(n+1)-2*A000749(n)=0, 0, 1, 2, 2, 0, -4, -8, -8, = 0, A009545 and its three differences by columns on line.

The programs for A140302, there is no canonical definition to state claims against.
-/

/-! ## A140302.P6162969193794034531

`A137171(n+4)-A005843(A137171(n))`
-/

namespace A140302.P6162969193794034531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137171 (n + 4) - A005843 (A137171 n).toNat

end

end A140302.P6162969193794034531

/-! ## A140302.P1170099336691496400

`A137171(A020705(n))-2*A137171(n)`
-/

namespace A140302.P1170099336691496400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137171 (A020705 n).toNat - 2 * A137171 n

end

end A140302.P1170099336691496400

/-! ## A140302.P16749362953756199419

`Δ[A326194(A217777(n+1))]`
-/

namespace A140302.P16749362953756199419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326194 (A217777 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A140302.P16749362953756199419

/-! ## A140302.P7166588742732778710

`Δ[A281461(n+4)%A281463(n+1)]`
-/

namespace A140302.P7166588742732778710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A281461 (n + 4)) (A281463 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A140302.P7166588742732778710

/-! ## A140302.P10059063052850611766

`Δ[A036584(A337632(A037019(n+1)))]`
-/

namespace A140302.P10059063052850611766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036584 (A337632 (A037019 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A140302.P10059063052850611766

/-!
# A140303: Triangle T(n,k) = 3^(n-k) read by rows.

The programs for A140303, the canonical program `A140303.P12138749446598600265` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140303 has offset 0).

The definition of A140303 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A140303.anchor (n : ℕ) : (A140303 n : ℚ) = (3 : ℚ) ^ ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n + 1 : ℤ) : ℤ)` in `Proof.A140.A140303`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140303.P13895490332387972077

`3^(row(n)-col(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A140303.P13895490332387972077
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ)

end

end A140303.P13895490332387972077

namespace A140303

/-- `3^(row(n)-col(n))` -/
def P13895490332387972077.Spec : Prop :=
  ∀ n, P13895490332387972077.a n = (A140303 n : ℚ)

end A140303

/-! ## A140303.P12138749446598600265

`3^(row(n)+1-(col(n)+1))`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140303

/-- `3^(row(n)+1-(col(n)+1))` -/
def P12138749446598600265.Spec : Prop :=
  ∀ n, P12138749446598600265.a n = (A140303 n : ℚ)

end A140303

/-! ## A140303.P8111893884846108163

`A000244(row(n)-col(n))`
-/

namespace A140303.P8111893884846108163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 (SequenceMachineLib.triRow n - SequenceMachineLib.triCol n)

end

end A140303.P8111893884846108163

namespace A140303

/-- `A000244(row(n)-col(n))` -/
def P8111893884846108163.Spec : Prop :=
  ∀ n, P8111893884846108163.a n = A140303 n

end A140303

/-! ## A140303.P7500916725762711519

`or(1, 3*T(n-1,k))` with `a(0)=1`
-/

namespace A140303.P7500916725762711519
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor 1 (3 * SequenceMachineLib.triUp a n)

end

end A140303.P7500916725762711519

namespace A140303

/-- `or(1, 3*T(n-1,k))` -/
def P7500916725762711519.Spec : Prop :=
  ∀ n, (P7500916725762711519.a n : ℤ) = A140303 n

end A140303

/-! ## A140303.P344920685613388264

`gcd(3*T(n-1,k), T(n-1,k-1))` with `a(0)=1`
-/

namespace A140303.P344920685613388264
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.gcd (3 * SequenceMachineLib.triUp a n) (SequenceMachineLib.triUpLeft a n)

end

end A140303.P344920685613388264

namespace A140303

/-- `gcd(3*T(n-1,k), T(n-1,k-1))` -/
def P344920685613388264.Spec : Prop :=
  ∀ n, (P344920685613388264.a n : ℤ) = A140303 n

end A140303

/-! ## A140303.P15172412628281586735

`3^row(n)/3^col(n)`
-/

namespace A140303.P15172412628281586735
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 ^ SequenceMachineLib.triRow n : ℚ) / (3 ^ SequenceMachineLib.triCol n : ℚ)

end

end A140303.P15172412628281586735

namespace A140303

/-- `3^row(n)/3^col(n)` -/
def P15172412628281586735.Spec : Prop :=
  ∀ n, P15172412628281586735.a n = (A140303 n : ℚ)

end A140303

/-! ## A140303.P4528080166856803266

`T(n-1,k-1)-3*T(n-2,k-1)+3*T(n-1,k)` with `a(0)=1`
-/

namespace A140303.P4528080166856803266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - 3 * SequenceMachineLib.triUp2Left a n + 3 * SequenceMachineLib.triUp a n

end

end A140303.P4528080166856803266

namespace A140303

/-- `T(n-1,k-1)-3*T(n-2,k-1)+3*T(n-1,k)` -/
def P4528080166856803266.Spec : Prop :=
  ∀ n, P4528080166856803266.a n = A140303 n

end A140303

/-! ## A140303.P2145677080999272892

`T(T(n-1,k+1), T(n-1,k))+T(n-1,k)+2*T(n-1,k)` with `a(0)=1`
-/

namespace A140303.P2145677080999272892
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) ((SequenceMachineLib.triUp a n : ℕ) : ℤ) + SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUp a n

end

end A140303.P2145677080999272892

namespace A140303

/-- `T(T(n-1,k+1), T(n-1,k))+T(n-1,k)+2*T(n-1,k)` -/
def P2145677080999272892.Spec : Prop :=
  ∀ n, (P2145677080999272892.a n : ℤ) = A140303 n

end A140303

/-! ## A140303.P16220905085676206877

`T(n-1,k-1)+(1-T(n-1,k-1))*(3*T(n-1,k)-T(n-1,k-1))` with `a(0)=1`
-/

namespace A140303.P16220905085676206877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + (1 - SequenceMachineLib.triUpLeft a n) * (3 * SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n)

end

end A140303.P16220905085676206877

namespace A140303

/-- `T(n-1,k-1)+(1-T(n-1,k-1))*(3*T(n-1,k)-T(n-1,k-1))` -/
def P16220905085676206877.Spec : Prop :=
  ∀ n, P16220905085676206877.a n = A140303 n

end A140303

/-! ## A140303.P17590330890436047774

`T(n-1,k-1)-(1-T(n-1,k-1))*(T(n-1,k-1)-3*T(n-1,k))` with `a(0)=1`
-/

namespace A140303.P17590330890436047774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - (1 - SequenceMachineLib.triUpLeft a n) * (SequenceMachineLib.triUpLeft a n - 3 * SequenceMachineLib.triUp a n)

end

end A140303.P17590330890436047774

namespace A140303

/-- `T(n-1,k-1)-(1-T(n-1,k-1))*(T(n-1,k-1)-3*T(n-1,k))` -/
def P17590330890436047774.Spec : Prop :=
  ∀ n, P17590330890436047774.a n = A140303 n

end A140303

/-! ## A140303.P15388720718641399330

`T(T(n-1,k), 2*T(n-1,k))+T(n-1,k)+2*T(n-1,k)` with `a(0)=1`
-/

namespace A140303.P15388720718641399330
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUp a n : ℕ) : ℤ) (2 * SequenceMachineLib.triUp a n : ℤ) + SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUp a n

end

end A140303.P15388720718641399330

namespace A140303

/-- `T(T(n-1,k), 2*T(n-1,k))+T(n-1,k)+2*T(n-1,k)` -/
def P15388720718641399330.Spec : Prop :=
  ∀ n, (P15388720718641399330.a n : ℤ) = A140303 n

end A140303

/-! ## A140303.P9870434391970819832

`3^(C(comp[∑[n]]-n, 2)-(n+1))`
-/

namespace A140303.P9870434391970819832
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n + 1 : ℤ) : ℤ)

end

end A140303.P9870434391970819832

namespace A140303

/-- `3^(C(comp[∑[n]]-n, 2)-(n+1))` -/
def P9870434391970819832.Spec : Prop :=
  ∀ n, P9870434391970819832.a n = (A140303 n : ℚ)

end A140303

/-! ## A140303.P3769227632723678696

`3^A025581(n)`
-/

namespace A140303.P3769227632723678696
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A025581 n : ℤ)

end

end A140303.P3769227632723678696

namespace A140303

/-- `3^A025581(n)` -/
def P3769227632723678696.Spec : Prop :=
  ∀ n, P3769227632723678696.a n = (A140303 n : ℚ)

end A140303

/-! ## A140303.P586268690428800591

`3^log2(A130321(n))`
-/

namespace A140303.P586268690428800591
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (3 : ℝ) ^ (Real.logb 2 (A130321 n : ℝ))

end

end A140303.P586268690428800591

namespace A140303

/-- `3^log2(A130321(n))` -/
def P586268690428800591.Spec : Prop :=
  ∀ n, P586268690428800591.a n = (A140303 n : ℝ)

end A140303

/-! ## A140303.P13152498058698778723

`3^sqrt(A095831(n+1))`
-/

namespace A140303.P13152498058698778723
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (3 : ℝ) ^ (Real.sqrt (A095831 (n + 1) : ℝ))

end

end A140303.P13152498058698778723

namespace A140303

/-- `3^sqrt(A095831(n+1))` -/
def P13152498058698778723.Spec : Prop :=
  ∀ n, P13152498058698778723.a n = (A140303 n : ℝ)

end A140303

/-! ## A140303.P1728851012569315313

`3^(A004736(n+1)-1)`
-/

namespace A140303.P1728851012569315313
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A004736 (n + 1) - 1 : ℤ)

end

end A140303.P1728851012569315313

namespace A140303

/-- `3^(A004736(n+1)-1)` -/
def P1728851012569315313.Spec : Prop :=
  ∀ n, P1728851012569315313.a n = (A140303 n : ℚ)

end A140303

/-! ## A140303.P1643284468792642482

`3^A057554(2*(n+1))`
-/

namespace A140303.P1643284468792642482
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A057554 (2 * (n + 1)) : ℤ)

end

end A140303.P1643284468792642482

namespace A140303

/-- `3^A057554(2*(n+1))` -/
def P1643284468792642482.Spec : Prop :=
  ∀ n, P1643284468792642482.a n = (A140303 n : ℚ)

end A140303

/-! ## A140303.P1473460242974423153

`A133494(row(n)+1-col(n))`
-/

namespace A140303.P1473460242974423153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133494 (SequenceMachineLib.triRow n + 1 - SequenceMachineLib.triCol n)

end

end A140303.P1473460242974423153

namespace A140303

/-- `A133494(row(n)+1-col(n))` -/
def P1473460242974423153.Spec : Prop :=
  ∀ n, P1473460242974423153.a n = A140303 n

end A140303

/-! ## A140303.P13574265302652326858

`3^(A127739(n+1)-(n+1))`
-/

namespace A140303.P13574265302652326858
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A127739 (n + 1) - (n + 1 : ℤ) : ℤ)

end

end A140303.P13574265302652326858

namespace A140303

/-- `3^(A127739(n+1)-(n+1))` -/
def P13574265302652326858.Spec : Prop :=
  ∀ n, P13574265302652326858.a n = (A140303 n : ℚ)

end A140303

/-! ## A140303.P2631880009668245489

`3^(A004202(n+1)%(n+1))`
-/

namespace A140303.P2631880009668245489
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (Int.tmod (A004202 (n + 1)) (n + 1 : ℤ) : ℤ)

end

end A140303.P2631880009668245489

namespace A140303

/-- `3^(A004202(n+1)%(n+1))` -/
def P2631880009668245489.Spec : Prop :=
  ∀ n, P2631880009668245489.a n = (A140303 n : ℚ)

end A140303

/-!
# A140304: Number of n X n binary matrices with no more than one 1 in any 3 X 3 sub-block.

The programs for A140304, there is no canonical definition to state claims against.
-/

/-! ## A140304.P2991088594923452223

`∑[A300089(A007716(n))]`
-/

namespace A140304.P2991088594923452223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300089 (A007716 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A140304.P2991088594923452223

/-! ## A140304.P10463677498807854566

`A130981(A292809(n+1)+n)`
-/

namespace A140304.P10463677498807854566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130981 (A292809 (n + 1) + (n : ℤ)).toNat

end

end A140304.P10463677498807854566

/-!
# A140305: Number of n X n binary matrices containing no more than two 1s in any 3 X 3 sub-block.

The programs for A140305, there is no canonical definition to state claims against.
-/

/-! ## A140305.P17500645216454539980

`A189566(n+1)+A002372(A052782(n))`
-/

namespace A140305.P17500645216454539980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189566 (n + 1) + A002372 (A052782 n).toNat

end

end A140305.P17500645216454539980

/-!
# A140306: Number of n X n binary matrices containing at most three 1's in any 3 X 3 sub-block.

The programs for A140306, there is no canonical definition to state claims against.
-/

/-! ## A140306.P16059043315545480428

`A007310(A201511(n))*A324347(n)`
-/

namespace A140306.P16059043315545480428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007310 (A201511 n).toNat * A324347 n

end

end A140306.P16059043315545480428

/-!
# A140307: Number of n X n binary matrices containing at most four 1's in any 3 X 3 sub-block.

The programs for A140307, there is no canonical definition to state claims against.
-/

/-! ## A140307.P677996769309446267

`A006068(A319122(n+1))-A054925(n)`
-/

namespace A140307.P677996769309446267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006068 (A319122 (n + 1)).toNat - A054925 n

end

end A140307.P677996769309446267

/-!
# A140312: Number of distinct values of Product_{p is in P} (m(p,P)+1) where m(p,P) is the multiplicity of part p in partition P, when P ranges over all partitions of n.

The programs for A140312, there is no canonical definition to state claims against.
-/

/-! ## A140312.P16623303062441992304

`A337584(2*A154517(n+1))`
-/

namespace A140312.P16623303062441992304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337584 (2 * A154517 (n + 1)).toNat

end

end A140312.P16623303062441992304

/-!
# A140313: First differences of A140298.

The programs for A140313, the canonical program `A140313.P2459466888775170660` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140313 has offset 0).

The definition of A140313 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A140313.P2459466888775170660

`ogf((1+x+x^2-2x^3-x^4)/(1+x+x^2-3x^3-3x^4-3x^5))`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140313

/-- `ogf((1+x+x^2-2x^3-x^4)/(1+x+x^2-3x^3-3x^4-3x^5))` -/
def P2459466888775170660.Spec : Prop :=
  ∀ n, P2459466888775170660.a n = A140313 n

theorem P2459466888775170660.correct : P2459466888775170660.Spec := by
  intro n
  simp only [A140313]

end A140313

/-! ## A140313.P14708941762040753786

`A232801(xor(1, A102899(n)))`
-/

namespace A140313.P14708941762040753786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232801 (Int.xor 1 (A102899 n)).toNat

end

end A140313.P14708941762040753786

namespace A140313

/-- `A232801(xor(1, A102899(n)))` -/
def P14708941762040753786.Spec : Prop :=
  ∀ n, P14708941762040753786.a n = A140313 n

end A140313

/-! ## A140313.P14339055674996592297

`A003462(A057979(A004396(n)))`
-/

namespace A140313.P14339055674996592297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 (A057979 (A004396 n).toNat).toNat

end

end A140313.P14339055674996592297

namespace A140313

/-- `A003462(A057979(A004396(n)))` -/
def P14339055674996592297.Spec : Prop :=
  ∀ n, P14339055674996592297.a n = A140313 n

end A140313

/-! ## A140313.P5214040708903368516

`A007051(A002264(n)^Δ[A004523(n)])-1`
-/

namespace A140313.P5214040708903368516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007051 (SequenceMachineLib.roundAway ((A002264 n : ℚ) ^ (f1 (n + 1) - f1 n : ℤ))).toNat - 1

end

end A140313.P5214040708903368516

namespace A140313

/-- `A007051(A002264(n)^Δ[A004523(n)])-1` -/
def P5214040708903368516.Spec : Prop :=
  ∀ n, P5214040708903368516.a n = A140313 n

end A140313

/-! ## A140313.P170069241014425262

`abs(A048328(A004396(n))-A127975(n))`
-/

namespace A140313.P170069241014425262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A048328 (A004396 n).toNat - A127975 n|

end

end A140313.P170069241014425262

namespace A140313

/-- `abs(A048328(A004396(n))-A127975(n))` -/
def P170069241014425262.Spec : Prop :=
  ∀ n, P170069241014425262.a n = A140313 n

end A140313

/-! ## A140313.P13402394281683413988

`∑{d}[A034008(A087508(n)), A003959(#)]`
-/

namespace A140313.P13402394281683413988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034008 (A087508 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A003959 d

end

end A140313.P13402394281683413988

namespace A140313

/-- `∑{d}[A034008(A087508(n)), A003959(#)]` -/
def P13402394281683413988.Spec : Prop :=
  ∀ n, P13402394281683413988.a n = A140313 n

end A140313

/-!
# A140314: Number of n X n binary matrices containing no more than two 1's in any 2 X 2 subblock.

The programs for A140314, there is no canonical definition to state claims against.
-/

/-! ## A140314.P15718047710100667792

`record[A141504(n)]`
-/

namespace A140314.P15718047710100667792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140314.P15718047710100667792

/-! ## A140314.P15935401982965800097

`A141504(A004273(n))`
-/

namespace A140314.P15935401982965800097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141504 (A004273 n).toNat

end

end A140314.P15935401982965800097

/-!
# A140315: Numbers k such that k!/k#-1 and k!/k#+1 are a twin prime pair.

The programs for A140315, there is no canonical definition to state claims against.
-/

/-! ## A140315.P8991537368364955238

`filter[A140293(n+1), A082956(#)]`
-/

namespace A140315.P8991537368364955238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140293 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A082956 (f1 j).toNat = 1) n)

end

end A140315.P8991537368364955238

/-!
# A140316: Write n in base 3, delete 0's.

The programs for A140316, there is no canonical definition to state claims against.
-/

/-! ## A140316.P7225017277272027893

`A007089(A348706(1+n))`
-/

namespace A140316.P7225017277272027893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007089 (A348706 (1 + n)).toNat

end

end A140316.P7225017277272027893

/-! ## A140316.P11661687475502885633

`A004719(Δ[A121718(n)])`
-/

namespace A140316.P11661687475502885633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121718 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004719 (f1 (n + 1) - f1 n).toNat

end

end A140316.P11661687475502885633

/-!
# A140317: Smallest n-digit number divisible by n^2.

The programs for A140317, the canonical program `A140317.P3341020748688778893` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140317 has offset 1).

The definition of A140317 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A140317.P3341020748688778893

`(n+1)²*ceil(10^n/(n+1)²)`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140317

/-- `(n+1)²*ceil(10^n/(n+1)²)` -/
def P3341020748688778893.Spec : Prop :=
  ∀ n, P3341020748688778893.a n = A140317 (n + 1)

theorem P3341020748688778893.correct : P3341020748688778893.Spec := by
  intro n
  simp only [A140317, Nat.add_sub_cancel]

end A140317

/-! ## A140317.P17186682461898144325

`A131711(A389062(2*n+1))+A011557(n)`
-/

namespace A140317.P17186682461898144325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131711 (A389062 (2 * n + 1)).toNat + A011557 n

end

end A140317.P17186682461898144325

namespace A140317

/-- `A131711(A389062(2*n+1))+A011557(n)` -/
def P17186682461898144325.Spec : Prop :=
  ∀ n, P17186682461898144325.a n = A140317 (n + 1)

end A140317

/-!
# A140318: Period 18: repeat 0, 1, -1, 1, 0, -1, 1, -1, 0, 0, -1, 1, -1, 0, 1, -1, 1, 0.

The programs for A140318, the canonical program `A140318.P14291702275352180720` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140318 has offset 0).

The definition of A140318 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A140318.anchor (n : ℕ) : A140318 n = [0, 1, -1, 1, 0, -1, 1, -1, 0, 0, -1, 1, -1, 0, 1, -1, 1, 0].getD (n % 18) 0` in `Proof.A140.A140318`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140318.P2782525290446336344

`ogf((x-x^2+x^3-x^4)/(1-x^3+x^6))`
-/

namespace A140318.P2782525290446336344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -1, 1, -1] [1, 0, 0, -1, 0, 0, 1] n

end

end A140318.P2782525290446336344

namespace A140318

/-- `ogf((x-x^2+x^3-x^4)/(1-x^3+x^6))` -/
def P2782525290446336344.Spec : Prop :=
  ∀ n, P2782525290446336344.a n = A140318 n

/-- Found by the tactic `generating_function`. -/
theorem P2782525290446336344.correct : P2782525290446336344.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A140318, Nat.add_sub_cancel, A140318.P2782525290446336344.a, A140318.P14291702275352180720.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A140318

/-! ## A140318.P14291702275352180720

`a(n-3)-a(n-6)` with `a(0)=0, a(1)=1, a(2)=-1, a(3)=1, a(4)=0, a(5)=-1`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140318

/-- `a(n-3)-a(n-6)` -/
def P14291702275352180720.Spec : Prop :=
  ∀ n, P14291702275352180720.a n = A140318 n

theorem P14291702275352180720.correct : P14291702275352180720.Spec := by
  intro n
  simp only [A140318]

end A140318

/-!
# A140320: a(n) = A137576((3^n-1)/2).

The programs for A140320, the canonical program `A140320.P9429960293437043341` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140320 has offset 0).

The definition of A140320 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A140320.P9429960293437043341

`3*a(n-1)+2*3^(n-1)-2` with `a(0)=1`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140320

/-- `3*a(n-1)+2*3^(n-1)-2` -/
def P9429960293437043341.Spec : Prop :=
  ∀ n, P9429960293437043341.a n = (A140320 n : ℚ)

end A140320

/-! ## A140320.P9038751031468231465

`A137576((3^n-1)/2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A140320.P9038751031468231465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137576 (SequenceMachineLib.roundAway (((3 ^ n : ℤ) - 1 : ℚ) / 2)).toNat

end

end A140320.P9038751031468231465

namespace A140320

/-- `A137576((3^n-1)/2)` -/
def P9038751031468231465.Spec : Prop :=
  ∀ n, P9038751031468231465.a n = A140320 n

end A140320

/-! ## A140320.P15808658088602464844

`ogf((1-4x+7x^2)/(1-7x+15x^2-9x^3))`
-/

namespace A140320.P15808658088602464844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 7] [1, -7, 15, -9] n

end

end A140320.P15808658088602464844

namespace A140320

/-- `ogf((1-4x+7x^2)/(1-7x+15x^2-9x^3))` -/
def P15808658088602464844.Spec : Prop :=
  ∀ n, P15808658088602464844.a n = A140320 n

end A140320

/-! ## A140320.P17583345132450677205

`∑[ogf((1-4x+7x^2)/(1-6x+9x^2))]`
-/

namespace A140320.P17583345132450677205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 7] [1, -6, 9] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A140320.P17583345132450677205

namespace A140320

/-- `∑[ogf((1-4x+7x^2)/(1-6x+9x^2))]` -/
def P17583345132450677205.Spec : Prop :=
  ∀ n, P17583345132450677205.a n = A140320 n

end A140320

/-! ## A140320.P6444660196356798377

`1+Δ[3^(n-1)]*n`
-/

namespace A140320.P6444660196356798377
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 + (f1 (n + 1) - f1 n) * (n : ℚ)

end

end A140320.P6444660196356798377

namespace A140320

/-- `1+Δ[3^(n-1)]*n` -/
def P6444660196356798377.Spec : Prop :=
  ∀ n, P6444660196356798377.a n = (A140320 n : ℚ)

end A140320

/-! ## A140320.P15376243013577667425

`or(1, n*Δ[3^(n-1)])`
-/

namespace A140320.P15376243013577667425
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (SequenceMachineLib.roundAway ((n : ℚ) * (f1 (n + 1) - f1 n)))

end

end A140320.P15376243013577667425

namespace A140320

/-- `or(1, n*Δ[3^(n-1)])` -/
def P15376243013577667425.Spec : Prop :=
  ∀ n, P15376243013577667425.a n = A140320 n

end A140320

/-! ## A140320.P117318166431773623

`xor(1, n*Δ[3^(n-1)])`
-/

namespace A140320.P117318166431773623
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (SequenceMachineLib.roundAway ((n : ℚ) * (f1 (n + 1) - f1 n)))

end

end A140320.P117318166431773623

namespace A140320

/-- `xor(1, n*Δ[3^(n-1)])` -/
def P117318166431773623.Spec : Prop :=
  ∀ n, P117318166431773623.a n = A140320 n

end A140320

/-! ## A140320.P3162426613759120950

`∑{#}[n, C(n, #)*A134401(#)]`
-/

namespace A140320.P3162426613759120950
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A134401 k

end

end A140320.P3162426613759120950

namespace A140320

/-- `∑{#}[n, C(n, #)*A134401(#)]` -/
def P3162426613759120950.Spec : Prop :=
  ∀ n, P3162426613759120950.a n = A140320 n

end A140320

/-! ## A140320.P16305843844510169775

`(n*lcm(2, 3^n)+3)/3`
-/

namespace A140320.P16305843844510169775
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * Nat.lcm 2 (3 ^ n) + 3 : ℚ) / 3

end

end A140320.P16305843844510169775

namespace A140320

/-- `(n*lcm(2, 3^n)+3)/3` -/
def P16305843844510169775.Spec : Prop :=
  ∀ n, P16305843844510169775.a n = (A140320 n : ℚ)

end A140320

/-! ## A140320.P11088734723318514330

`(A230540(n)+A000244(n))/A000244(n)`
-/

namespace A140320.P11088734723318514330
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A230540 n + A000244 n : ℚ) / (A000244 n : ℚ)

end

end A140320.P11088734723318514330

namespace A140320

/-- `(A230540(n)+A000244(n))/A000244(n)` -/
def P11088734723318514330.Spec : Prop :=
  ∀ n, P11088734723318514330.a n = (A140320 n : ℚ)

end A140320

/-!
# A140322: a(n) = -1/6 + (-1)^n/2 + 2*4^n/3.

The programs for A140322, the canonical program `A140322.P13323243155975956851` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140322 has offset 0).

The definition of A140322 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `-1/6+(-1)^n/2+2*4^n/3` (program `A140322.P12578970181296655608`, by `A140322.P12578970181296655608.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140322.P8499715770011237659

`ogf((1-2x+2x^2)/(1-4x-x^2+4x^3))`
-/

namespace A140322.P8499715770011237659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 2] [1, -4, -1, 4] n

end

end A140322.P8499715770011237659

namespace A140322

/-- `ogf((1-2x+2x^2)/(1-4x-x^2+4x^3))` -/
def P8499715770011237659.Spec : Prop :=
  ∀ n, P8499715770011237659.a n = A140322 n

/-- Found by the tactic `generating_function`. -/
theorem P8499715770011237659.correct : P8499715770011237659.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A140322, Nat.add_sub_cancel, A140322.P8499715770011237659.a, A140322.P13323243155975956851.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A140322

/-! ## A140322.P13323243155975956851

`4*a(n-1)+a(n-2)-4*a(n-3)` with `a(0)=1, a(1)=2, a(2)=11`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140322

/-- `4*a(n-1)+a(n-2)-4*a(n-3)` -/
def P13323243155975956851.Spec : Prop :=
  ∀ n, P13323243155975956851.a n = A140322 n

theorem P13323243155975956851.correct : P13323243155975956851.Spec := by
  intro n
  simp only [A140322]

end A140322

/-! ## A140322.P12578970181296655608

`-1/6+(-1)^n/2+2*4^n/3`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A140322.P12578970181296655608
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) / 6 + ((-1) ^ n : ℚ) / 2 + (2 * 4 ^ n : ℚ) / 3

end

end A140322.P12578970181296655608

namespace A140322

/-- `-1/6+(-1)^n/2+2*4^n/3` -/
def P12578970181296655608.Spec : Prop :=
  ∀ n, P12578970181296655608.a n = (A140322 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P12578970181296655608.correct : P12578970181296655608.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A140322, Nat.add_sub_cancel, A140322.P12578970181296655608.a, A140322.P13323243155975956851.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A140322, Nat.add_sub_cancel, A140322.P12578970181296655608.a, A140322.P13323243155975956851.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A140322

/-! ## A140322.P13780429641846468007

`xor(1, a(n-1)+4^n/2)` with `a(0)=1`
-/

namespace A140322.P13780429641846468007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.xor 1 (SequenceMachineLib.roundAway ((a (n - 1) : ℚ) + (4 ^ n : ℚ) / 2))

end

end A140322.P13780429641846468007

namespace A140322

/-- `xor(1, a(n-1)+4^n/2)` -/
def P13780429641846468007.Spec : Prop :=
  ∀ n, P13780429641846468007.a n = A140322 n

end A140322

/-! ## A140322.P4593378445056275111

`xor(1, xor(4^n/2, a(n-1)))` with `a(0)=1`
-/

namespace A140322.P4593378445056275111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.xor 1 (Int.xor (SequenceMachineLib.roundAway ((4 ^ n : ℚ) / 2)) (a (n - 1)))

end

end A140322.P4593378445056275111

namespace A140322

/-- `xor(1, xor(4^n/2, a(n-1)))` -/
def P4593378445056275111.Spec : Prop :=
  ∀ n, P4593378445056275111.a n = A140322 n

end A140322

/-! ## A140322.P16721523651175762792

`1+3*a(n-1)+4*a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A140322.P16721523651175762792
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  1 + (3 * a (n - 1) + 4 * a (n - 2))

end

end A140322.P16721523651175762792

namespace A140322

/-- `1+3*a(n-1)+4*a(n-2)` -/
def P16721523651175762792.Spec : Prop :=
  ∀ n, (P16721523651175762792.a n : ℤ) = A140322 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16721523651175762792.correct : P16721523651175762792.Spec := by
  sequence_tactic Tactics.keepers_merged [A140322] [A140322.P16721523651175762792.a, A140322.P13323243155975956851.a] []

end A140322

/-! ## A140322.P4189443239285047069

`xor(n%2, A007583(n))`
-/

namespace A140322.P4189443239285047069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((n % 2 : ℕ) : ℤ) (A007583 n)

end

end A140322.P4189443239285047069

namespace A140322

/-- `xor(n%2, A007583(n))` -/
def P4189443239285047069.Spec : Prop :=
  ∀ n, P4189443239285047069.a n = A140322 n

end A140322

/-! ## A140322.P4908819456065604498

`A140323(n)+a(n-1)` with `a(0)=1`
-/

namespace A140322.P4908819456065604498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A140323 n + a (n - 1)

end

end A140322.P4908819456065604498

namespace A140322

/-- `A140323(n)+a(n-1)` -/
def P4908819456065604498.Spec : Prop :=
  ∀ n, P4908819456065604498.a n = A140322 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4908819456065604498.correct : P4908819456065604498.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A140322] [A140322.P4908819456065604498.a, A140322.P13323243155975956851.a] [A140323, A140323.P1828472889089173478.a]

end A140322

/-! ## A140322.P17742643624860717356

`record[A084247(n)-val(or(4, n+1), 2)]`
-/

namespace A140322.P17742643624860717356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084247 n - (SequenceMachineLib.valuation (Nat.lor 4 (n + 1)) 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140322.P17742643624860717356

namespace A140322

/-- `record[A084247(n)-val(or(4, n+1), 2)]` -/
def P17742643624860717356.Spec : Prop :=
  ∀ n, P17742643624860717356.a n = A140322 n

end A140322

/-! ## A140322.P10499800248179431650

`A133684(comp[or(2, n)-1]+2*(n+1))`
-/

namespace A140322.P10499800248179431650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 2 n : ℤ) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133684 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2 * (n + 1))

end

end A140322.P10499800248179431650

namespace A140322

/-- `A133684(comp[or(2, n)-1]+2*(n+1))` -/
def P10499800248179431650.Spec : Prop :=
  ∀ n, P10499800248179431650.a n = A140322 n

end A140322

/-! ## A140322.P15424887581299083332

`A193652(A042963(n+1))`
-/

namespace A140322.P15424887581299083332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193652 (A042963 (n + 1)).toNat

end

end A140322.P15424887581299083332

namespace A140322

/-- `A193652(A042963(n+1))` -/
def P15424887581299083332.Spec : Prop :=
  ∀ n, P15424887581299083332.a n = A140322 n

end A140322

/-! ## A140322.P4838385322674478020

`and(A007583(n), A126019(n))`
-/

namespace A140322.P4838385322674478020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007583 n) (A126019 n)

end

end A140322.P4838385322674478020

namespace A140322

/-- `and(A007583(n), A126019(n))` -/
def P4838385322674478020.Spec : Prop :=
  ∀ n, P4838385322674478020.a n = A140322 n

end A140322

/-! ## A140322.P11468506429103770866

`xor(A000035(n), A007583(n))`
-/

namespace A140322.P11468506429103770866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000035 n) (A007583 n)

end

end A140322.P11468506429103770866

namespace A140322

/-- `xor(A000035(n), A007583(n))` -/
def P11468506429103770866.Spec : Prop :=
  ∀ n, P11468506429103770866.a n = A140322 n

end A140322

/-! ## A140322.P4476353773544753628

`xor(A020988(n), A059841(n))`
-/

namespace A140322.P4476353773544753628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A020988 n) (A059841 n)

end

end A140322.P4476353773544753628

namespace A140322

/-- `xor(A020988(n), A059841(n))` -/
def P4476353773544753628.Spec : Prop :=
  ∀ n, P4476353773544753628.a n = A140322 n

end A140322

/-! ## A140322.P12693481582636897859

`or(A000034(n), A000975(2*n))`
-/

namespace A140322.P12693481582636897859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000034 n) (A000975 (2 * n))

end

end A140322.P12693481582636897859

namespace A140322

/-- `or(A000034(n), A000975(2*n))` -/
def P12693481582636897859.Spec : Prop :=
  ∀ n, P12693481582636897859.a n = A140322 n

end A140322

/-! ## A140322.P17781635474306742283

`or(A000975(2*n), A134187(A020639(n+1)))`
-/

namespace A140322.P17781635474306742283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000975 (2 * n)) (A134187 (A020639 (n + 1)).toNat)

end

end A140322.P17781635474306742283

namespace A140322

/-- `or(A000975(2*n), A134187(A020639(n+1)))` -/
def P17781635474306742283.Spec : Prop :=
  ∀ n, P17781635474306742283.a n = A140322 n

end A140322

/-! ## A140322.P8072975935286070516

`∑[lcm(2, 4^n)]/2-n%2`
-/

namespace A140322.P8072975935286070516
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (4 ^ n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2 - ((n % 2 : ℕ) : ℚ)

end

end A140322.P8072975935286070516

namespace A140322

/-- `∑[lcm(2, 4^n)]/2-n%2` -/
def P8072975935286070516.Spec : Prop :=
  ∀ n, P8072975935286070516.a n = (A140322 n : ℚ)

end A140322

/-! ## A140322.P10167767856661514854

`A139763(Δ[n²])/2`
-/

namespace A140322.P10167767856661514854
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139763 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A140322.P10167767856661514854

namespace A140322

/-- `A139763(Δ[n²])/2` -/
def P10167767856661514854.Spec : Prop :=
  ∀ n, P10167767856661514854.a n = (A140322 n : ℚ)

end A140322

/-! ## A140322.P2951384575216680234

`∪[A020988(2*n+1), A007583(2*n)]`
-/

namespace A140322.P2951384575216680234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020988 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007583 (2 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A140322.P2951384575216680234

namespace A140322

/-- `∪[A020988(2*n+1), A007583(2*n)]` -/
def P2951384575216680234.Spec : Prop :=
  ∀ n, (P2951384575216680234.a n : ℤ) = A140322 n

end A140322

/-! ## A140322.P14255283092051050166

`and(A126019(n), A206373(n))`
-/

namespace A140322.P14255283092051050166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A126019 n) (A206373 n)

end

end A140322.P14255283092051050166

namespace A140322

/-- `and(A126019(n), A206373(n))` -/
def P14255283092051050166.Spec : Prop :=
  ∀ n, P14255283092051050166.a n = A140322 n

end A140322

/-!
# A140323: First differences of A140322.

The programs for A140323, the canonical program `A140323.P1828472889089173478` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140323 has offset 1).

The definition of A140323 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A140323.P2666944291500736182

`ogf((1+6x)/(1-3x-4x^2))`
-/

namespace A140323.P2666944291500736182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6] [1, -3, -4] n

end

end A140323.P2666944291500736182

namespace A140323

/-- `ogf((1+6x)/(1-3x-4x^2))` -/
def P2666944291500736182.Spec : Prop :=
  ∀ n, P2666944291500736182.a n = A140323 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2666944291500736182.correct : P2666944291500736182.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A140323, Nat.add_sub_cancel, A140323.P2666944291500736182.a, A140323.P1828472889089173478.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A140323

/-! ## A140323.P1828472889089173478

`2*4^n-(-1)^n`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140323

/-- `2*4^n-(-1)^n` -/
def P1828472889089173478.Spec : Prop :=
  ∀ n, P1828472889089173478.a n = A140323 (n + 1)

theorem P1828472889089173478.correct : P1828472889089173478.Spec := by
  intro n
  simp only [A140323, Nat.add_sub_cancel]

end A140323

/-! ## A140323.P11342485024042036345

`30*4^(n-2)+a(n-2)` with `a(0)=1, a(1)=9`
-/

namespace A140323.P11342485024042036345
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 9] fun n a =>
  30 * (4 : ℚ) ^ ((n : ℤ) - 2 : ℤ) + a (n - 2)

end

end A140323.P11342485024042036345

namespace A140323

/-- `30*4^(n-2)+a(n-2)` -/
def P11342485024042036345.Spec : Prop :=
  ∀ n, P11342485024042036345.a n = (A140323 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P11342485024042036345.correct : P11342485024042036345.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A140323, Nat.add_sub_cancel, A140323.P11342485024042036345.a, A140323.P1828472889089173478.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h2 := ih m (by omega)
      simp only [A140323, Nat.add_sub_cancel, A140323.P11342485024042036345.a, A140323.P1828472889089173478.a, SequenceMachineLib.memo_apply] at h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h2 ⊢
      rw [h2]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A140323

/-! ## A140323.P5123603094382156757

`abs(3*a(n-1)+4*a(n-2))` with `a(0)=1, a(1)=9`
-/

namespace A140323.P5123603094382156757
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 9] fun n a =>
  3 * a (n - 1) + 4 * a (n - 2)

end

end A140323.P5123603094382156757

namespace A140323

/-- `abs(3*a(n-1)+4*a(n-2))` -/
def P5123603094382156757.Spec : Prop :=
  ∀ n, (P5123603094382156757.a n : ℤ) = A140323 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P5123603094382156757.correct : P5123603094382156757.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A140323, Nat.add_sub_cancel, A140323.P5123603094382156757.a, A140323.P1828472889089173478.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A140323, Nat.add_sub_cancel, A140323.P5123603094382156757.a, A140323.P1828472889089173478.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A140323

/-! ## A140323.P6599272782217895348

`round(3*a(n-1)+4*a(n-2))` with `a(0)=1, a(1)=9`

`round` is left out, it is the identity on integers.
-/

namespace A140323.P6599272782217895348
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 9] fun n a =>
  3 * a (n - 1) + 4 * a (n - 2)

end

end A140323.P6599272782217895348

namespace A140323

/-- `round(3*a(n-1)+4*a(n-2))` -/
def P6599272782217895348.Spec : Prop :=
  ∀ n, (P6599272782217895348.a n : ℤ) = A140323 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P6599272782217895348.correct : P6599272782217895348.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A140323, Nat.add_sub_cancel, A140323.P6599272782217895348.a, A140323.P1828472889089173478.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A140323, Nat.add_sub_cancel, A140323.P6599272782217895348.a, A140323.P1828472889089173478.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A140323

/-! ## A140323.P7313703126958846146

`Δ[3*a(n-1)+4*a(n-2)+1]` with `a(0)=1, a(1)=2`
-/

namespace A140323.P7313703126958846146
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  3 * f1 (n - 1) + (4 * f1 (n - 2) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A140323.P7313703126958846146

namespace A140323

/-- `Δ[3*a(n-1)+4*a(n-2)+1]` -/
def P7313703126958846146.Spec : Prop :=
  ∀ n, P7313703126958846146.a n = A140323 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7313703126958846146.correct : P7313703126958846146.Spec := by
  sequence_tactic Tactics.keepers_merged [A140323] [A140323.P7313703126958846146.f1, A140323.P7313703126958846146.a, A140323.P1828472889089173478.a] []

end A140323

/-! ## A140323.P4503923052765759323

`Δ[A140322(n)]`
-/

namespace A140323.P4503923052765759323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140322 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A140323.P4503923052765759323

namespace A140323

/-- `Δ[A140322(n)]` -/
def P4503923052765759323.Spec : Prop :=
  ∀ n, P4503923052765759323.a n = A140323 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4503923052765759323.correct : P4503923052765759323.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A140323] [A140323.P4503923052765759323.f1, A140323.P4503923052765759323.a, A140323.P1828472889089173478.a] [A140322, A140322.P13323243155975956851.a]

end A140323

/-! ## A140323.P10428858217910924816

`A007679(2*(n+1))`
-/

namespace A140323.P10428858217910924816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007679 (2 * (n + 1))

end

end A140323.P10428858217910924816

namespace A140323

/-- `A007679(2*(n+1))` -/
def P10428858217910924816.Spec : Prop :=
  ∀ n, P10428858217910924816.a n = A140323 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10428858217910924816.correct : P10428858217910924816.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A140323] [A140323.P10428858217910924816.a, A140323.P1828472889089173478.a] [A007679, A007679.P14526759962440073437.a]

end A140323

/-! ## A140323.P13358384557590177792

`record[abs(A321632(2*n))]`
-/

namespace A140323.P13358384557590177792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A321632 (2 * n)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140323.P13358384557590177792

namespace A140323

/-- `record[abs(A321632(2*n))]` -/
def P13358384557590177792.Spec : Prop :=
  ∀ n, P13358384557590177792.a n = A140323 (n + 1)

end A140323

/-! ## A140323.P4125343852827028848

`record[A282453(n)+and(2, n)]`
-/

namespace A140323.P4125343852827028848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282453 n + (Nat.land 2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140323.P4125343852827028848

namespace A140323

/-- `record[A282453(n)+and(2, n)]` -/
def P4125343852827028848.Spec : Prop :=
  ∀ n, P4125343852827028848.a n = A140323 (n + 1)

end A140323

/-! ## A140323.P15001978418258200830

`record[abs(1-A009545(2*n))]`
-/

namespace A140323.P15001978418258200830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A009545 (2 * n)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140323.P15001978418258200830

namespace A140323

/-- `record[abs(1-A009545(2*n))]` -/
def P15001978418258200830.Spec : Prop :=
  ∀ n, P15001978418258200830.a n = A140323 (n + 1)

end A140323

/-! ## A140323.P364288861516382387

`record[abs(1-A099087(2*n+1))]`
-/

namespace A140323.P364288861516382387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A099087 (2 * n + 1)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140323.P364288861516382387

namespace A140323

/-- `record[abs(1-A099087(2*n+1))]` -/
def P364288861516382387.Spec : Prop :=
  ∀ n, P364288861516382387.a n = A140323 (n + 1)

end A140323

/-! ## A140323.P14349581830083991442

`Δ[A059841(n)+∑[4^n/2]]`
-/

namespace A140323.P14349581830083991442
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059841 n : ℚ) + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A140323.P14349581830083991442

namespace A140323

/-- `Δ[A059841(n)+∑[4^n/2]]` -/
def P14349581830083991442.Spec : Prop :=
  ∀ n, P14349581830083991442.a n = (A140323 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14349581830083991442.correct : P14349581830083991442.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A140323] [A140323.P14349581830083991442.f2, A140323.P14349581830083991442.f1, A140323.P14349581830083991442.a, A140323.P1828472889089173478.a] [A059841, A059841.P7264174615531153985.a]

end A140323

/-! ## A140323.P8722370910203840601

`A086341(A047615(n+1))`
-/

namespace A140323.P8722370910203840601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086341 (A047615 (n + 1)).toNat

end

end A140323.P8722370910203840601

namespace A140323

/-- `A086341(A047615(n+1))` -/
def P8722370910203840601.Spec : Prop :=
  ∀ n, P8722370910203840601.a n = A140323 (n + 1)

end A140323

/-! ## A140323.P9596926754311854082

`A140407(A047521(n+1))`
-/

namespace A140323.P9596926754311854082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140407 (A047521 (n + 1)).toNat

end

end A140323.P9596926754311854082

namespace A140323

/-- `A140407(A047521(n+1))` -/
def P9596926754311854082.Spec : Prop :=
  ∀ n, P9596926754311854082.a n = A140323 (n + 1)

end A140323

/-! ## A140323.P8958071670928156419

`A321632(A047398(n+1))`
-/

namespace A140323.P8958071670928156419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321632 (A047398 (n + 1)).toNat

end

end A140323.P8958071670928156419

namespace A140323

/-- `A321632(A047398(n+1))` -/
def P8958071670928156419.Spec : Prop :=
  ∀ n, P8958071670928156419.a n = A140323 (n + 1)

end A140323

/-!
# A140325: a(n) = binomial(n+8,8) * 2^n.

The programs for A140325, the canonical program `A140325.P10332638443376746558` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140325 has offset 0).

The definition of A140325 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(n+8, 8)*2^n` (program `A140325.P10332638443376746558`, by `A140325.P10332638443376746558.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140325.P11346817253485623384

`2^n*C(n+8, 8)`
-/

namespace A140325.P11346817253485623384
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * Nat.choose (n + 8) 8

end

end A140325.P11346817253485623384

namespace A140325

/-- `2^n*C(n+8, 8)` -/
def P11346817253485623384.Spec : Prop :=
  ∀ n, (P11346817253485623384.a n : ℤ) = A140325 n

/-- Found by the tactic `unfold_ring`. -/
theorem P11346817253485623384.correct : P11346817253485623384.Spec := by
  intro n
  simp only [A140325, Nat.add_sub_cancel, A140325.P11346817253485623384.a, A140325.P10332638443376746558.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A140325

/-! ## A140325.P10332638443376746558

`C(n+8, 8)*2^n`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140325

/-- `C(n+8, 8)*2^n` -/
def P10332638443376746558.Spec : Prop :=
  ∀ n, (P10332638443376746558.a n : ℤ) = A140325 n

theorem P10332638443376746558.correct : P10332638443376746558.Spec := by
  intro n
  simp only [A140325]

end A140325

/-! ## A140325.P1587957186258659642

`(16/n+2)*a(n-1)` with `a(0)=1`
-/

namespace A140325.P1587957186258659642
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (16 / (n : ℚ) + 2) * a (n - 1)

end

end A140325.P1587957186258659642

namespace A140325

/-- `(16/n+2)*a(n-1)` -/
def P1587957186258659642.Spec : Prop :=
  ∀ n, P1587957186258659642.a n = (A140325 n : ℚ)

end A140325

/-! ## A140325.P4029850130939629507

`(A165618(n)+1)*2^n`
-/

namespace A140325.P4029850130939629507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A165618 n + 1) * (2 ^ n : ℤ)

end

end A140325.P4029850130939629507

namespace A140325

/-- `(A165618(n)+1)*2^n` -/
def P4029850130939629507.Spec : Prop :=
  ∀ n, P4029850130939629507.a n = A140325 n

/-- Found by the tactic `unfold_references`. -/
theorem P4029850130939629507.correct : P4029850130939629507.Spec := by
  intro n
  simp only [A140325, Nat.add_sub_cancel, A140325.P4029850130939629507.a, A140325.P10332638443376746558.a, A165618, A165618.P15483055962896292448.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A140325

/-! ## A140325.P12425619696334995230

`2^n*A000581(n+8)`
-/

namespace A140325.P12425619696334995230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A000581 (n + 8)

end

end A140325.P12425619696334995230

namespace A140325

/-- `2^n*A000581(n+8)` -/
def P12425619696334995230.Spec : Prop :=
  ∀ n, P12425619696334995230.a n = A140325 n

/-- Found by the tactic `unfold_references`. -/
theorem P12425619696334995230.correct : P12425619696334995230.Spec := by
  intro n
  simp only [A140325, Nat.add_sub_cancel, A140325.P12425619696334995230.a, A140325.P10332638443376746558.a, A000581, A000581.P12083568850536544774.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A140325

/-! ## A140325.P14819690204803711566

`2^n*∑[A000580(n+7)]`
-/

namespace A140325.P14819690204803711566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000580 (n + 7)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A140325.P14819690204803711566

namespace A140325

/-- `2^n*∑[A000580(n+7)]` -/
def P14819690204803711566.Spec : Prop :=
  ∀ n, P14819690204803711566.a n = A140325 n

end A140325

/-! ## A140325.P17951669451683933422

`2*a(n-1)+A054851(n+7)` with `a(0)=1`
-/

namespace A140325.P17951669451683933422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + A054851 (n + 7)

end

end A140325.P17951669451683933422

namespace A140325

/-- `2*a(n-1)+A054851(n+7)` -/
def P17951669451683933422.Spec : Prop :=
  ∀ n, P17951669451683933422.a n = A140325 n

end A140325

/-! ## A140325.P8176973346098536139

`∑[A000580(n+7)]*A000079(n)`
-/

namespace A140325.P8176973346098536139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000580 (n + 7)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000079 n

end

end A140325.P8176973346098536139

namespace A140325

/-- `∑[A000580(n+7)]*A000079(n)` -/
def P8176973346098536139.Spec : Prop :=
  ∀ n, P8176973346098536139.a n = A140325 n

end A140325

/-! ## A140325.P9307989639249433566

`A000581(n+8)*A011782(n+1)`
-/

namespace A140325.P9307989639249433566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000581 (n + 8) * A011782 (n + 1)

end

end A140325.P9307989639249433566

namespace A140325

/-- `A000581(n+8)*A011782(n+1)` -/
def P9307989639249433566.Spec : Prop :=
  ∀ n, P9307989639249433566.a n = A140325 n

end A140325

/-! ## A140325.P3894456186351227696

`A000581(n+8)*A131577(n+1)`
-/

namespace A140325.P3894456186351227696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000581 (n + 8) * A131577 (n + 1)

end

end A140325.P3894456186351227696

namespace A140325

/-- `A000581(n+8)*A131577(n+1)` -/
def P3894456186351227696.Spec : Prop :=
  ∀ n, P3894456186351227696.a n = A140325 n

end A140325

/-! ## A140325.P10407632963847255945

`A056122(n)/A017077(n+1)*A005010(n)`
-/

namespace A140325.P10407632963847255945
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056122 n : ℚ) / (A017077 (n + 1) : ℚ) * (A005010 n : ℚ)

end

end A140325.P10407632963847255945

namespace A140325

/-- `A056122(n)/A017077(n+1)*A005010(n)` -/
def P10407632963847255945.Spec : Prop :=
  ∀ n, P10407632963847255945.a n = (A140325 n : ℚ)

end A140325

/-! ## A140325.P8384451095408742001

`∑{#}[n, C(n, #)*A008417(#)]`
-/

namespace A140325.P8384451095408742001
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A008417 k

end

end A140325.P8384451095408742001

namespace A140325

/-- `∑{#}[n, C(n, #)*A008417(#)]` -/
def P8384451095408742001.Spec : Prop :=
  ∀ n, P8384451095408742001.a n = A140325 n

end A140325

/-! ## A140325.P9856237631834325502

`∑{#}[n+1, C(n+1, #)*A099195(#)]`
-/

namespace A140325.P9856237631834325502
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A099195 k

end

end A140325.P9856237631834325502

namespace A140325

/-- `∑{#}[n+1, C(n+1, #)*A099195(#)]` -/
def P9856237631834325502.Spec : Prop :=
  ∀ n, P9856237631834325502.a n = A140325 n

end A140325

/-! ## A140325.P10748792179819153818

`A054339(n)/A000079(n)`
-/

namespace A140325.P10748792179819153818
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054339 n : ℚ) / (A000079 n : ℚ)

end

end A140325.P10748792179819153818

namespace A140325

/-- `A054339(n)/A000079(n)` -/
def P10748792179819153818.Spec : Prop :=
  ∀ n, P10748792179819153818.a n = (A140325 n : ℚ)

end A140325

/-! ## A140325.P16523565835074083003

`A054339(n)/(A000051(n)-1)`
-/

namespace A140325.P16523565835074083003
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054339 n : ℚ) / (A000051 n - 1 : ℚ)

end

end A140325.P16523565835074083003

namespace A140325

/-- `A054339(n)/(A000051(n)-1)` -/
def P16523565835074083003.Spec : Prop :=
  ∀ n, P16523565835074083003.a n = (A140325 n : ℚ)

end A140325

/-! ## A140325.P7982210236619236833

`A172501(n)/3^n`
-/

namespace A140325.P7982210236619236833
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A172501 n : ℚ) / (3 ^ n : ℚ)

end

end A140325.P7982210236619236833

namespace A140325

/-- `A172501(n)/3^n` -/
def P7982210236619236833.Spec : Prop :=
  ∀ n, P7982210236619236833.a n = (A140325 n : ℚ)

end A140325

/-!
# A140327: a(0)=1. For n >=1, a(n) is the smallest prime that is > a(n-1) and equals n*k -1, for some positive integer k.

The programs for A140327, there is no canonical definition to state claims against.
-/

/-! ## A140327.P7392127694840641665

`record[A039634(n+1)-A114401(n)]`
-/

namespace A140327.P7392127694840641665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039634 (n + 1) - A114401 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140327.P7392127694840641665

/-! ## A140327.P9714377934221823752

`eq[gcd(7, A242421(n+1)), A072491(n)]`
-/

namespace A140327.P9714377934221823752
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 7 (A242421 (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072491 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A140327.P9714377934221823752

/-! ## A140327.P13524127703468935919

`record[A014963(A050969(n+1)%(2*(n+1)+1))]`
-/

namespace A140327.P13524127703468935919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (Int.tmod (A050969 (n + 1)) (2 * (n + 1) + 1 : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140327.P13524127703468935919

/-! ## A140327.P4428299982456370836

`record[A063918(A373272(n+1))]`
-/

namespace A140327.P4428299982456370836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063918 (A373272 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140327.P4428299982456370836

/-! ## A140327.P9040762583918732346

`lt[A309479(A214500(n+3)), ∑{d}[n+1, #]-(n+1)]`
-/

namespace A140327.P9040762583918732346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309479 (A214500 (n + 3)).toNat

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f3 n), d : ℕ) : ℤ) - (n + 1 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A140327.P9040762583918732346

/-!
# A140328: Sum of two squares of Lucas numbers (A000032).

The programs for A140328, there is no canonical definition to state claims against.
-/

/-! ## A140328.P12762270979330880378

`record[A070216(A255054(n))]`
-/

namespace A140328.P12762270979330880378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070216 (A255054 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140328.P12762270979330880378

/-! ## A140328.P4610098061876377670

`lt[A036849(n+1), A037214(n)]`
-/

namespace A140328.P4610098061876377670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036849 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037214 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A140328.P4610098061876377670

/-! ## A140328.P1266295780891263689

`A025284(∑[A000670(C(n, 9)+1)])`
-/

namespace A140328.P1266295780891263689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000670 (Nat.choose n 9 + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025284 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A140328.P1266295780891263689

/-! ## A140328.P3966842811391407679

`∩[∑[A329314(3*n+1)], A000404(n+1)]`
-/

namespace A140328.P3966842811391407679
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329314 (3 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000404 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f3 j = (x : ℤ)) n

end

end A140328.P3966842811391407679

/-! ## A140328.P18377550435525936891

`eq[A009204(A079688(n)), A025426(n)]`
-/

namespace A140328.P18377550435525936891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009204 (A079688 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025426 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A140328.P18377550435525936891

/-!
# A140330: Smallest nonprime with Hamming weight n (i.e., with exactly n 1's when written in binary).

The programs for A140330, there is no canonical definition to state claims against.
-/

/-! ## A140330.P16146791269137102121

`gcd(floor(acot(n)), A089226(n+1))`
-/

namespace A140330.P16146791269137102121
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ⌊SequenceMachineLib.acot (n : ℝ)⌋ (A089226 (n + 1))

end

end A140330.P16146791269137102121

/-! ## A140330.P14102364153799894241

`A089226(n+1)%A000917(n)`
-/

namespace A140330.P14102364153799894241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A089226 (n + 1)) (A000917 n)

end

end A140330.P14102364153799894241

/-! ## A140330.P9592931290435573116

`gcd(A088157(n), A089226(n+1))`
-/

namespace A140330.P9592931290435573116
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A088157 n) (A089226 (n + 1))

end

end A140330.P9592931290435573116

/-! ## A140330.P9755519170768555017

`min(A089226(n+1), A089998(n+1))`
-/

namespace A140330.P9755519170768555017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A089226 (n + 1)) (A089998 (n + 1))

end

end A140330.P9755519170768555017

/-! ## A140330.P8167286426577719949

`A089226(n+1)/(A000007(n)+1)²`
-/

namespace A140330.P8167286426577719949
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A089226 (n + 1) : ℚ) / ((A000007 n + 1) ^ 2 : ℚ)

end

end A140330.P8167286426577719949

/-!
# A140331: Smallest k such that 3^(3^n) - k is prime.

The programs for A140331, there is no canonical definition to state claims against.
-/

/-! ## A140331.P11516923124650838516

`A013604(3^n)`
-/

namespace A140331.P11516923124650838516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013604 (3 ^ n)

end

end A140331.P11516923124650838516

/-!
# A140332: Products of two palindromes in base 10.

The programs for A140332, there is no canonical definition to state claims against.
-/

/-! ## A140332.P899584030321746148

`∪[A002113(n+1), A115683(n+1)]`
-/

namespace A140332.P899584030321746148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115683 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A140332.P899584030321746148

/-! ## A140332.P5670386104925545399

`∪[A002113(n+1), A141322(n+1)]`
-/

namespace A140332.P5670386104925545399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141322 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A140332.P5670386104925545399

/-! ## A140332.P514343827256573089

`∪[A004920(n), A174995(n+1)]`
-/

namespace A140332.P514343827256573089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004920 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174995 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A140332.P514343827256573089

/-! ## A140332.P5076772159298069001

`∪[A008593(n), A174995(n+1)]`
-/

namespace A140332.P5076772159298069001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008593 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174995 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A140332.P5076772159298069001

/-!
# A140335: Smallest number greater than a(n-1) that, when adding the reciprocals of all the terms up to it, the sum is <= 3.

The programs for A140335, there is no canonical definition to state claims against.
-/

/-! ## A140335.P17603604497106971825

`lt[A375802(n+1), 4]+1`
-/

namespace A140335.P17603604497106971825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375802 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A140335.P17603604497106971825

/-! ## A140335.P9936364049528728829

`∑[A080632(A309659(n))]`
-/

namespace A140335.P9936364049528728829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080632 (A309659 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A140335.P9936364049528728829

/-! ## A140335.P6538002764322207160

`∑[A191145(A309864(n))]`
-/

namespace A140335.P6538002764322207160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191145 (A309864 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A140335.P6538002764322207160

/-! ## A140335.P12336968995264275112

`∑[A001651(A309864(n)²)]`
-/

namespace A140335.P12336968995264275112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (A309864 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A140335.P12336968995264275112

/-! ## A140335.P471394908263506664

`∑[A003159(A309864(n)²)]`
-/

namespace A140335.P471394908263506664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003159 (A309864 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A140335.P471394908263506664

/-!
# A140336: Half the number of n X n binary matrices differing in at most one position between adjacent rows and at most one position between adjacent columns.

The programs for A140336, there is no canonical definition to state claims against.
-/

/-! ## A140336.P1835521289620908885

`A371156(A299589(n+2))`
-/

namespace A140336.P1835521289620908885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371156 (A299589 (n + 2)).toNat

end

end A140336.P1835521289620908885

/-! ## A140336.P3156854212314199385

`A075531(2*(n+2))-A075530(n)`
-/

namespace A140336.P3156854212314199385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075531 (2 * (n + 2)) - A075530 n

end

end A140336.P3156854212314199385

/-!
# A140340: Square array read by rows: T(n,k) = 19*n^2+10*k^2-(n-1)*(20*(k-1)+10), with 14 columns.

The programs for A140340, there is no canonical definition to state claims against.
-/

/-! ## A140340.P11946186696735464378

`A140754(A077168(n))`
-/

namespace A140340.P11946186696735464378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140754 (A077168 n).toNat

end

end A140340.P11946186696735464378

/-! ## A140340.P7624939689037553242

`A137936(A157919(n+1))`
-/

namespace A140340.P7624939689037553242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137936 (A157919 (n + 1)).toNat

end

end A140340.P7624939689037553242

/-!
# A140341: The number of bits needed to write the universal code for an Elias delta coding, the simplest asymptotically optimal code.

The programs for A140341, the canonical program `A140341.P3573548250837569440` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140341 has offset 1).

The definition of A140341 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140341.P647591949156044845

`∑{digits}[A281150(1+n), #!]`
-/

namespace A140341.P647591949156044845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281150 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => Nat.factorial x).sum

end

end A140341.P647591949156044845

namespace A140341

/-- `∑{digits}[A281150(1+n), #!]` -/
def P647591949156044845.Spec : Prop :=
  ∀ n, (P647591949156044845.a n : ℤ) = A140341 (n + 1)

end A140341

/-! ## A140341.P14172744418509608546

`∑{digits}[A281150(n+1), A000041(#)]`
-/

namespace A140341.P14172744418509608546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281150 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000041 x).sum

end

end A140341.P14172744418509608546

namespace A140341

/-- `∑{digits}[A281150(n+1), A000041(#)]` -/
def P14172744418509608546.Spec : Prop :=
  ∀ n, P14172744418509608546.a n = A140341 (n + 1)

end A140341

/-! ## A140341.P13389670948924225459

`∑{digits}[A281150(1+n), A000108(#)]`
-/

namespace A140341.P13389670948924225459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281150 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000108 x).sum

end

end A140341.P13389670948924225459

namespace A140341

/-- `∑{digits}[A281150(1+n), A000108(#)]` -/
def P13389670948924225459.Spec : Prop :=
  ∀ n, P13389670948924225459.a n = A140341 (n + 1)

end A140341

/-! ## A140341.P17566615220882704276

`∑{digits}[A281150(n+1), A000142(#)]`
-/

namespace A140341.P17566615220882704276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281150 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000142 x).sum

end

end A140341.P17566615220882704276

namespace A140341

/-- `∑{digits}[A281150(n+1), A000142(#)]` -/
def P17566615220882704276.Spec : Prop :=
  ∀ n, P17566615220882704276.a n = A140341 (n + 1)

end A140341

/-! ## A140341.P18059236090930262304

`∑{digits}[A281150(n+1), A000700(#)]`
-/

namespace A140341.P18059236090930262304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281150 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000700 x).sum

end

end A140341.P18059236090930262304

namespace A140341

/-- `∑{digits}[A281150(n+1), A000700(#)]` -/
def P18059236090930262304.Spec : Prop :=
  ∀ n, P18059236090930262304.a n = A140341 (n + 1)

end A140341

/-! ## A140341.P16424138713516068430

`∑{digits}[A281150(n+1), A007318(#)]`
-/

namespace A140341.P16424138713516068430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281150 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A007318 x).sum

end

end A140341.P16424138713516068430

namespace A140341

/-- `∑{digits}[A281150(n+1), A007318(#)]` -/
def P16424138713516068430.Spec : Prop :=
  ∀ n, P16424138713516068430.a n = A140341 (n + 1)

end A140341

/-! ## A140341.P2253406792489268760

`∑{digits}[A281150(n+1), A053404(#)]`
-/

namespace A140341.P2253406792489268760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281150 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A053404 x).sum

end

end A140341.P2253406792489268760

namespace A140341

/-- `∑{digits}[A281150(n+1), A053404(#)]` -/
def P2253406792489268760.Spec : Prop :=
  ∀ n, P2253406792489268760.a n = A140341 (n + 1)

end A140341

/-! ## A140341.P10969259547509851242

`∑[or(A209229(n+1), A255309(2*(n+1)))]`
-/

namespace A140341.P10969259547509851242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A209229 (n + 1)) (A255309 (2 * (n + 1)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A140341.P10969259547509851242

namespace A140341

/-- `∑[or(A209229(n+1), A255309(2*(n+1)))]` -/
def P10969259547509851242.Spec : Prop :=
  ∀ n, P10969259547509851242.a n = A140341 (n + 1)

end A140341

/-! ## A140341.P3573548250837569440

`A005843(A000523(A000523(n+1)+1))+A000523(n+1)+1`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A140341

/-- `A005843(A000523(A000523(n+1)+1))+A000523(n+1)+1` -/
def P3573548250837569440.Spec : Prop :=
  ∀ n, P3573548250837569440.a n = A140341 (n + 1)

theorem P3573548250837569440.correct : P3573548250837569440.Spec := by
  intro n
  simp only [A140341, Nat.add_sub_cancel]

end A140341

/-! ## A140341.P13689817917365482734

`A070939(A281225(n+1))`
-/

namespace A140341.P13689817917365482734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A281225 (n + 1)).toNat

end

end A140341.P13689817917365482734

namespace A140341

/-- `A070939(A281225(n+1))` -/
def P13689817917365482734.Spec : Prop :=
  ∀ n, P13689817917365482734.a n = A140341 (n + 1)

end A140341

/-!
# A140342: a(n)=5a(n-1)-11a(n-2)+13a(n-3)-9a(n-4)+3a(n-5)-a(n-6).

The programs for A140342, the canonical program `A140342.P1731253758648258470` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140342 has offset 0).

The definition of A140342 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A140342.P1731253758648258470

`ogf(x^5/(1-5x+11x^2-13x^3+9x^4-3x^5+x^6))`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140342

/-- `ogf(x^5/(1-5x+11x^2-13x^3+9x^4-3x^5+x^6))` -/
def P1731253758648258470.Spec : Prop :=
  ∀ n, P1731253758648258470.a n = A140342 n

theorem P1731253758648258470.correct : P1731253758648258470.Spec := by
  intro n
  simp only [A140342]

end A140342

/-! ## A140342.P14649621072394182650

`Δ[A290994(n)]-A290994(n)`
-/

namespace A140342.P14649621072394182650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290994 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A290994 n

end

end A140342.P14649621072394182650

namespace A140342

/-- `Δ[A290994(n)]-A290994(n)` -/
def P14649621072394182650.Spec : Prop :=
  ∀ n, P14649621072394182650.a n = A140342 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14649621072394182650.correct : P14649621072394182650.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A140342, Nat.add_sub_cancel, A140342.P14649621072394182650.f1, A140342.P14649621072394182650.a, A140342.P1731253758648258470.a, A290994, A290994.P15528206589518788618.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 13 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [0, 0, 0, 0, 0, 1] [1, -5, 11, -13, 9, -3, 1] [1, -7, 21, -35, 35, -21, 7, -2] [1, -12, 67, -230, 541, -920, 1163, -1108, 801, -442, 187, -60, 13, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega, show m + 13 - 11 = m + 2 by omega, show m + 13 - 12 = m + 1 by omega, show m + 13 - 13 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 14) [0, 0, 0, 0, 0, 0, 1] [1, -7, 21, -35, 35, -21, 7, -2] [1, -5, 11, -13, 9, -3, 1] [1, -12, 67, -230, 541, -920, 1163, -1108, 801, -442, 187, -60, 13, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 14 - 1 = m + 13 by omega, show m + 14 - 2 = m + 12 by omega, show m + 14 - 3 = m + 11 by omega, show m + 14 - 4 = m + 10 by omega, show m + 14 - 5 = m + 9 by omega, show m + 14 - 6 = m + 8 by omega, show m + 14 - 7 = m + 7 by omega, show m + 14 - 8 = m + 6 by omega, show m + 14 - 9 = m + 5 by omega, show m + 14 - 10 = m + 4 by omega, show m + 14 - 11 = m + 3 by omega, show m + 14 - 12 = m + 2 by omega, show m + 14 - 13 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [0, 0, 0, 0, 0, 0, 1] [1, -7, 21, -35, 35, -21, 7, -2] [1, -5, 11, -13, 9, -3, 1] [1, -12, 67, -230, 541, -920, 1163, -1108, 801, -442, 187, -60, 13, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega, show m + 13 - 11 = m + 2 by omega, show m + 13 - 12 = m + 1 by omega, show m + 13 - 13 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A140342

/-! ## A140342.P16939313542127240693

`A290994(n+1)-2*A290994(n)`
-/

namespace A140342.P16939313542127240693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290994 (n + 1) - 2 * A290994 n

end

end A140342.P16939313542127240693

namespace A140342

/-- `A290994(n+1)-2*A290994(n)` -/
def P16939313542127240693.Spec : Prop :=
  ∀ n, P16939313542127240693.a n = A140342 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16939313542127240693.correct : P16939313542127240693.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A140342, Nat.add_sub_cancel, A140342.P16939313542127240693.a, A140342.P1731253758648258470.a, A290994, A290994.P15528206589518788618.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 13 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [0, 0, 0, 0, 0, 1] [1, -5, 11, -13, 9, -3, 1] [1, -7, 21, -35, 35, -21, 7, -2] [1, -12, 67, -230, 541, -920, 1163, -1108, 801, -442, 187, -60, 13, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega, show m + 13 - 11 = m + 2 by omega, show m + 13 - 12 = m + 1 by omega, show m + 13 - 13 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 14) [0, 0, 0, 0, 0, 0, 1] [1, -7, 21, -35, 35, -21, 7, -2] [1, -5, 11, -13, 9, -3, 1] [1, -12, 67, -230, 541, -920, 1163, -1108, 801, -442, 187, -60, 13, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 14 - 1 = m + 13 by omega, show m + 14 - 2 = m + 12 by omega, show m + 14 - 3 = m + 11 by omega, show m + 14 - 4 = m + 10 by omega, show m + 14 - 5 = m + 9 by omega, show m + 14 - 6 = m + 8 by omega, show m + 14 - 7 = m + 7 by omega, show m + 14 - 8 = m + 6 by omega, show m + 14 - 9 = m + 5 by omega, show m + 14 - 10 = m + 4 by omega, show m + 14 - 11 = m + 3 by omega, show m + 14 - 12 = m + 2 by omega, show m + 14 - 13 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [0, 0, 0, 0, 0, 0, 1] [1, -7, 21, -35, 35, -21, 7, -2] [1, -5, 11, -13, 9, -3, 1] [1, -12, 67, -230, 541, -920, 1163, -1108, 801, -442, 187, -60, 13, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega, show m + 13 - 11 = m + 2 by omega, show m + 13 - 12 = m + 1 by omega, show m + 13 - 13 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A140342

/-! ## A140342.P14833060995405850136

`A290994(-xor(n, -1))-A290994(n)-A290994(n)`
-/

namespace A140342.P14833060995405850136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290994 (-Int.xor (n : ℤ) (-1)).toNat - A290994 n - A290994 n

end

end A140342.P14833060995405850136

namespace A140342

/-- `A290994(-xor(n, -1))-A290994(n)-A290994(n)` -/
def P14833060995405850136.Spec : Prop :=
  ∀ n, P14833060995405850136.a n = A140342 n

end A140342

/-! ## A140342.P17247724430895290226

`A290994(A000027(n+1))-A290994(n)-A290994(n)`
-/

namespace A140342.P17247724430895290226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290994 (A000027 (n + 1)).toNat - A290994 n - A290994 n

end

end A140342.P17247724430895290226

namespace A140342

/-- `A290994(A000027(n+1))-A290994(n)-A290994(n)` -/
def P17247724430895290226.Spec : Prop :=
  ∀ n, P17247724430895290226.a n = A140342 n

end A140342

/-! ## A140342.P10467801935781399599

`Δ[Δ[A306852(n)]-A306852(n)]`
-/

namespace A140342.P10467801935781399599
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306852 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A306852 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A140342.P10467801935781399599

namespace A140342

/-- `Δ[Δ[A306852(n)]-A306852(n)]` -/
def P10467801935781399599.Spec : Prop :=
  ∀ n, P10467801935781399599.a n = A140342 n

end A140342

/-!
# A140343: a(n)=4a(n-1)-7a(n-2)+6a(n-3)-3a(n-4), n>4.

The programs for A140343, the canonical program `A140343.P6829968733307683035` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140343 has offset 0).

The definition of A140343 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-1)-7*a(n-2)+6*a(n-3)-3*a(n-4)` (program `A140343.P6829968733307683035`, by `A140343.P6829968733307683035.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140343.P6003917540631545626

`ogf(x^4/(1-4x+7x^2-6x^3+3x^4))`
-/

namespace A140343.P6003917540631545626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 1] [1, -4, 7, -6, 3] n

end

end A140343.P6003917540631545626

namespace A140343

/-- `ogf(x^4/(1-4x+7x^2-6x^3+3x^4))` -/
def P6003917540631545626.Spec : Prop :=
  ∀ n, P6003917540631545626.a n = A140343 n

/-- Found by the tactic `generating_function`. -/
theorem P6003917540631545626.correct : P6003917540631545626.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A140343, Nat.add_sub_cancel, A140343.P6003917540631545626.a, A140343.P6829968733307683035.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A140343

/-! ## A140343.P6829968733307683035

`4*a(n-1)-7*a(n-2)+6*a(n-3)-3*a(n-4)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=1`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140343

/-- `4*a(n-1)-7*a(n-2)+6*a(n-3)-3*a(n-4)` -/
def P6829968733307683035.Spec : Prop :=
  ∀ n, P6829968733307683035.a n = A140343 n

theorem P6829968733307683035.correct : P6829968733307683035.Spec := by
  intro n
  simp only [A140343]

end A140343

/-! ## A140343.P11083991061753563134

`(A163806(n)-A057681(n))/2`
-/

namespace A140343.P11083991061753563134
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163806 n - A057681 n : ℚ) / 2

end

end A140343.P11083991061753563134

namespace A140343

/-- `(A163806(n)-A057681(n))/2` -/
def P11083991061753563134.Spec : Prop :=
  ∀ n, P11083991061753563134.a n = (A140343 n : ℚ)

end A140343

/-! ## A140343.P7830524890393778867

`A134581(n)-A057682(n)`
-/

namespace A140343.P7830524890393778867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134581 n - A057682 n

end

end A140343.P7830524890393778867

namespace A140343

/-- `A134581(n)-A057682(n)` -/
def P7830524890393778867.Spec : Prop :=
  ∀ n, P7830524890393778867.a n = A140343 n

end A140343

/-! ## A140343.P17952933965571593167

`Δ[A290993(n)]-A290993(n)`
-/

namespace A140343.P17952933965571593167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290993 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A290993 n

end

end A140343.P17952933965571593167

namespace A140343

/-- `Δ[A290993(n)]-A290993(n)` -/
def P17952933965571593167.Spec : Prop :=
  ∀ n, P17952933965571593167.a n = A140343 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17952933965571593167.correct : P17952933965571593167.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A140343] [A140343.P17952933965571593167.f1, A140343.P17952933965571593167.a, A140343.P6829968733307683035.a] [A290993, A290993.P13518551992393626238.a]

end A140343

/-! ## A140343.P7087497136804656499

`A290993(n+1)-2*A290993(n)`
-/

namespace A140343.P7087497136804656499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290993 (n + 1) - 2 * A290993 n

end

end A140343.P7087497136804656499

namespace A140343

/-- `A290993(n+1)-2*A290993(n)` -/
def P7087497136804656499.Spec : Prop :=
  ∀ n, P7087497136804656499.a n = A140343 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7087497136804656499.correct : P7087497136804656499.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A140343] [A140343.P7087497136804656499.a, A140343.P6829968733307683035.a] [A290993, A290993.P13518551992393626238.a]

end A140343

/-! ## A140343.P15842820330804625888

`A024493(log2(A011782(n)))-A306847(n)`
-/

namespace A140343.P15842820330804625888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024493 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat - A306847 n

end

end A140343.P15842820330804625888

namespace A140343

/-- `A024493(log2(A011782(n)))-A306847(n)` -/
def P15842820330804625888.Spec : Prop :=
  ∀ n, P15842820330804625888.a n = A140343 n

end A140343

/-! ## A140343.P531247320503051403

`A227430(n+1)-(A057682(n)+A024495(n))`
-/

namespace A140343.P531247320503051403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227430 (n + 1) - (A057682 n + A024495 n)

end

end A140343.P531247320503051403

namespace A140343

/-- `A227430(n+1)-(A057682(n)+A024495(n))` -/
def P531247320503051403.Spec : Prop :=
  ∀ n, P531247320503051403.a n = A140343 n

end A140343

/-! ## A140343.P9109771169369932238

`A119336(n)-(A306847(n+1)+A057682(n))`
-/

namespace A140343.P9109771169369932238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119336 n - (A306847 (n + 1) + A057682 n)

end

end A140343.P9109771169369932238

namespace A140343

/-- `A119336(n)-(A306847(n+1)+A057682(n))` -/
def P9109771169369932238.Spec : Prop :=
  ∀ n, P9109771169369932238.a n = A140343 n

end A140343

/-! ## A140343.P17764358801651161129

`∑{#}[n, C(n, #)*A131533(#)]`
-/

namespace A140343.P17764358801651161129
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A131533 k

end

end A140343.P17764358801651161129

namespace A140343

/-- `∑{#}[n, C(n, #)*A131533(#)]` -/
def P17764358801651161129.Spec : Prop :=
  ∀ n, P17764358801651161129.a n = A140343 n

end A140343

/-!
# A140344: Catalan triangle A009766 prepended by n zeros in its n-th row.

The programs for A140344, there is no canonical definition to state claims against.
-/

/-! ## A140344.P10066540108724189198

`A053121(A091995(1+n)-1)`
-/

namespace A140344.P10066540108724189198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053121 (A091995 (1 + n) - 1).toNat

end

end A140344.P10066540108724189198

/-! ## A140344.P16679972412770942900

`A130020(A037458(1+n)+A000196(n))`
-/

namespace A140344.P16679972412770942900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130020 (A037458 (1 + n) + A000196 n).toNat

end

end A140344.P16679972412770942900

/-! ## A140344.P6158857663105584051

`A053121(A090894(n))`
-/

namespace A140344.P6158857663105584051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053121 (A090894 n).toNat

end

end A140344.P6158857663105584051

/-!
# A140345: a(n) = a(n-1)^2 - a(n-2) - a(n-3) - a(n-4), a(1) = a(2) = a(3) = a(4) = 1.

The programs for A140345, the canonical program `A140345.P11271392789611923456` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140345 has offset 1).

The definition of A140345 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)²-a(n-2)-a(n-3)-a(n-4)` (program `A140345.P11271392789611923456`, by `A140345.P11271392789611923456.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140345.P11271392789611923456

`a(n-1)²-a(n-2)-a(n-3)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140345

/-- `a(n-1)²-a(n-2)-a(n-3)-a(n-4)` -/
def P11271392789611923456.Spec : Prop :=
  ∀ n, P11271392789611923456.a n = A140345 (n + 1)

theorem P11271392789611923456.correct : P11271392789611923456.Spec := by
  intro n
  simp only [A140345, Nat.add_sub_cancel]

end A140345

/-!
# A140346: a(n) = binomial(n+8, 8)*5^n.

The programs for A140346, the canonical program `A140346.P1704645817214565272` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140346 has offset 0).

The definition of A140346 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(n+8, 8)*5^n` (program `A140346.P1704645817214565272`, by `A140346.P1704645817214565272.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140346.P1704645817214565272

`C(n+8, 8)*5^n`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140346

/-- `C(n+8, 8)*5^n` -/
def P1704645817214565272.Spec : Prop :=
  ∀ n, (P1704645817214565272.a n : ℤ) = A140346 n

theorem P1704645817214565272.correct : P1704645817214565272.Spec := by
  intro n
  simp only [A140346]

end A140346

/-! ## A140346.P15604340162584530511

`(40/n+5)*a(n-1)` with `a(0)=1`
-/

namespace A140346.P15604340162584530511
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (40 / (n : ℚ) + 5) * a (n - 1)

end

end A140346.P15604340162584530511

namespace A140346

/-- `(40/n+5)*a(n-1)` -/
def P15604340162584530511.Spec : Prop :=
  ∀ n, P15604340162584530511.a n = (A140346 n : ℚ)

end A140346

/-! ## A140346.P2708184631195664998

`5^n*A000581(n+8)`
-/

namespace A140346.P2708184631195664998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 ^ n : ℤ) * A000581 (n + 8)

end

end A140346.P2708184631195664998

namespace A140346

/-- `5^n*A000581(n+8)` -/
def P2708184631195664998.Spec : Prop :=
  ∀ n, P2708184631195664998.a n = A140346 n

/-- Found by the tactic `unfold_references`. -/
theorem P2708184631195664998.correct : P2708184631195664998.Spec := by
  intro n
  simp only [A140346, Nat.add_sub_cancel, A140346.P2708184631195664998.a, A140346.P1704645817214565272.a, A000581, A000581.P12083568850536544774.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A140346

/-! ## A140346.P3164507129655985254

`5^n*∑[A000580(n+7)]`
-/

namespace A140346.P3164507129655985254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000580 (n + 7)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A140346.P3164507129655985254

namespace A140346

/-- `5^n*∑[A000580(n+7)]` -/
def P3164507129655985254.Spec : Prop :=
  ∀ n, P3164507129655985254.a n = A140346 n

end A140346

/-! ## A140346.P6339217384308646688

`∑[A000580(n+7)]*A000351(n)`
-/

namespace A140346.P6339217384308646688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000580 (n + 7)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000351 n

end

end A140346.P6339217384308646688

namespace A140346

/-- `∑[A000580(n+7)]*A000351(n)` -/
def P6339217384308646688.Spec : Prop :=
  ∀ n, P6339217384308646688.a n = A140346 n

end A140346

/-! ## A140346.P7596628957860507195

`A013612(A167614(n+8)-12)`
-/

namespace A140346.P7596628957860507195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013612 (A167614 (n + 8) - 12).toNat

end

end A140346.P7596628957860507195

namespace A140346

/-- `A013612(A167614(n+8)-12)` -/
def P7596628957860507195.Spec : Prop :=
  ∀ n, P7596628957860507195.a n = A140346 n

end A140346

/-!
# A140348: Growth function for the submonoid generated by the generators of the free nil-2 group on three generators.

The programs for A140348, there is no canonical definition to state claims against.
-/

/-! ## A140348.P11062231657338583238

`A139561(A270890(n+1))`
-/

namespace A140348.P11062231657338583238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139561 (A270890 (n + 1)).toNat

end

end A140348.P11062231657338583238

/-!
# A140349: A number k is included if both (the largest divisor of k that is <= sqrt(k)) and (the smallest divisor of k that is >= sqrt(k)) are composite.

The programs for A140349, the canonical program `A140349.P7534089153039634243` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140349 has offset 1).

The definition of A140349 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1685 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140349.P8943832854898894881

`lt[A006530(n+1), A033676(n+1)]+1`
-/

namespace A140349.P8943832854898894881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A140349.P8943832854898894881

namespace A140349

/-- `lt[A006530(n+1), A033676(n+1)]+1` -/
def P8943832854898894881.Spec : Prop :=
  ∀ n, (P8943832854898894881.a n : ℤ) = A140349 (n + 1)

end A140349

/-! ## A140349.P923473614784567563

`lt[A033677(n+1), A052126(n+1)]+1`
-/

namespace A140349.P923473614784567563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052126 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A140349.P923473614784567563

namespace A140349

/-- `lt[A033677(n+1), A052126(n+1)]+1` -/
def P923473614784567563.Spec : Prop :=
  ∀ n, (P923473614784567563.a n : ℤ) = A140349 (n + 1)

end A140349

/-! ## A140349.P835522644325752389

`lt[A033677(n+1), A083716(n+1)]+1`
-/

namespace A140349.P835522644325752389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083716 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A140349.P835522644325752389

namespace A140349

/-- `lt[A033677(n+1), A083716(n+1)]+1` -/
def P835522644325752389.Spec : Prop :=
  ∀ n, (P835522644325752389.a n : ℤ) = A140349 (n + 1)

end A140349

/-! ## A140349.P7534089153039634243

`lt[A066048(n+1), A052126(n+1)]+1`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A140349

/-- `lt[A066048(n+1), A052126(n+1)]+1` -/
def P7534089153039634243.Spec : Prop :=
  ∀ n, (P7534089153039634243.a n : ℤ) = A140349 (n + 1)

theorem P7534089153039634243.correct : P7534089153039634243.Spec := by
  intro n
  simp only [A140349, Nat.add_sub_cancel]

end A140349

/-! ## A140349.P1423104352288398158

`lt[A006530(n+1)², A032742(n+1)]+1`
-/

namespace A140349.P1423104352288398158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A140349.P1423104352288398158

namespace A140349

/-- `lt[A006530(n+1)², A032742(n+1)]+1` -/
def P1423104352288398158.Spec : Prop :=
  ∀ n, (P1423104352288398158.a n : ℤ) = A140349 (n + 1)

end A140349

/-! ## A140349.P15176060051253071482

`A020725(lt[A033677(n+1), A052126(n+1)])`
-/

namespace A140349.P15176060051253071482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052126 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A140349.P15176060051253071482

namespace A140349

/-- `A020725(lt[A033677(n+1), A052126(n+1)])` -/
def P15176060051253071482.Spec : Prop :=
  ∀ n, P15176060051253071482.a n = A140349 (n + 1)

end A140349

/-! ## A140349.P11696832524420572979

`A061767(lt[A033677(n+1), A052126(n+1)])`
-/

namespace A140349.P11696832524420572979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052126 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061767 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A140349.P11696832524420572979

namespace A140349

/-- `A061767(lt[A033677(n+1), A052126(n+1)])` -/
def P11696832524420572979.Spec : Prop :=
  ∀ n, P11696832524420572979.a n = A140349 (n + 1)

end A140349

/-! ## A140349.P6551744300721045220

`A181569(lt[A033677(n+1), A052126(n+1)])`
-/

namespace A140349.P6551744300721045220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052126 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181569 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A140349.P6551744300721045220

namespace A140349

/-- `A181569(lt[A033677(n+1), A052126(n+1)])` -/
def P6551744300721045220.Spec : Prop :=
  ∀ n, P6551744300721045220.a n = A140349 (n + 1)

end A140349

/-!
# A140351: Numerator of the coefficient [x^1] of the Bernoulli twin number polynomial C(n,x).

The programs for A140351, there is no canonical definition to state claims against.
-/

/-! ## A140351.P4413380339737414628

`Δ[A229979(n)]-char[2]`
-/

namespace A140351.P4413380339737414628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229979 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

end

end A140351.P4413380339737414628

/-! ## A140351.P1325308154226091887

`Δ[A229979(n)+A094497(n)]`
-/

namespace A140351.P1325308154226091887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229979 n + A094497 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A140351.P1325308154226091887

/-! ## A140351.P8631692950987448989

`Δ[A229979(n)-A329683(n)]`
-/

namespace A140351.P8631692950987448989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229979 n - A329683 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A140351.P8631692950987448989

/-! ## A140351.P11380135820472814072

`A016232(A134735(n+1))+Δ[A229979(n)]`
-/

namespace A140351.P11380135820472814072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229979 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016232 (A134735 (n + 1)).toNat + (f1 (n + 1) - f1 n)

end

end A140351.P11380135820472814072

/-! ## A140351.P10057643848518604318

`A229979(n+1)-A050932(n)*A229979(n)`
-/

namespace A140351.P10057643848518604318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229979 (n + 1) - A050932 n * A229979 n

end

end A140351.P10057643848518604318

/-!
# A140353: a(n) = prime(n) + 9.

The programs for A140353, the canonical program `A140353.P3819678062006389091` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140353 has offset 1).

The definition of A140353 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(n+1)+9` (program `A140353.P3819678062006389091`, by `A140353.P3819678062006389091.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140353.P3819678062006389091

`A000040(n+1)+9`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A140353

/-- `A000040(n+1)+9` -/
def P3819678062006389091.Spec : Prop :=
  ∀ n, P3819678062006389091.a n = A140353 (n + 1)

theorem P3819678062006389091.correct : P3819678062006389091.Spec := by
  intro n
  simp only [A140353, Nat.add_sub_cancel]

end A140353

/-! ## A140353.P5428652406384691630

`p?[round(8*n/7)]+9`
-/

namespace A140353.P5428652406384691630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 9

end

end A140353.P5428652406384691630

namespace A140353

/-- `p?[round(8*n/7)]+9` -/
def P5428652406384691630.Spec : Prop :=
  ∀ n, P5428652406384691630.a n = A140353 (n + 1)

end A140353

/-! ## A140353.P17061417551699202415

`9+Δ[A007504(n)]`
-/

namespace A140353.P17061417551699202415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 + (f1 (n + 1) - f1 n)

end

end A140353.P17061417551699202415

namespace A140353

/-- `9+Δ[A007504(n)]` -/
def P17061417551699202415.Spec : Prop :=
  ∀ n, P17061417551699202415.a n = A140353 (n + 1)

end A140353

/-! ## A140353.P8117198633342807390

`∑[A075526(n)]+10`
-/

namespace A140353.P8117198633342807390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 10

end

end A140353.P8117198633342807390

namespace A140353

/-- `∑[A075526(n)]+10` -/
def P8117198633342807390.Spec : Prop :=
  ∀ n, P8117198633342807390.a n = A140353 (n + 1)

end A140353

/-! ## A140353.P13968868475348567493

`A175224(n+1)+1`
-/

namespace A140353.P13968868475348567493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175224 (n + 1) + 1

end

end A140353.P13968868475348567493

namespace A140353

/-- `A175224(n+1)+1` -/
def P13968868475348567493.Spec : Prop :=
  ∀ n, P13968868475348567493.a n = A140353 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13968868475348567493.correct : P13968868475348567493.Spec := by
  intro n
  simp only [A140353, Nat.add_sub_cancel, A140353.P13968868475348567493.a, A140353.P3819678062006389091.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A175224, A175224.P1386793928636688251.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A140353

/-! ## A140353.P1829757910084512567

`A175223(n+1)+2`
-/

namespace A140353.P1829757910084512567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175223 (n + 1) + 2

end

end A140353.P1829757910084512567

namespace A140353

/-- `A175223(n+1)+2` -/
def P1829757910084512567.Spec : Prop :=
  ∀ n, P1829757910084512567.a n = A140353 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1829757910084512567.correct : P1829757910084512567.Spec := by
  intro n
  simp only [A140353, Nat.add_sub_cancel, A140353.P1829757910084512567.a, A140353.P3819678062006389091.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A175223, A175223.P2338184414980826064.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A140353

/-! ## A140353.P7046645535627796670

`A175225(n+1)-1`
-/

namespace A140353.P7046645535627796670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175225 (n + 1) - 1

end

end A140353.P7046645535627796670

namespace A140353

/-- `A175225(n+1)-1` -/
def P7046645535627796670.Spec : Prop :=
  ∀ n, P7046645535627796670.a n = A140353 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7046645535627796670.correct : P7046645535627796670.Spec := by
  intro n
  simp only [A140353, Nat.add_sub_cancel, A140353.P7046645535627796670.a, A140353.P3819678062006389091.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A175225, A175225.P11130791090975499720.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A140353

/-! ## A140353.P8052295218750649934

`A139049(n+1)+3`
-/

namespace A140353.P8052295218750649934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139049 (n + 1) + 3

end

end A140353.P8052295218750649934

namespace A140353

/-- `A139049(n+1)+3` -/
def P8052295218750649934.Spec : Prop :=
  ∀ n, P8052295218750649934.a n = A140353 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8052295218750649934.correct : P8052295218750649934.Spec := by
  intro n
  simp only [A140353, Nat.add_sub_cancel, A140353.P8052295218750649934.a, A140353.P3819678062006389091.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A139049, A139049.P7343931796022599555.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A140353

/-! ## A140353.P6277732930161589682

`A175222(n+1)+4`
-/

namespace A140353.P6277732930161589682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175222 (n + 1) + 4

end

end A140353.P6277732930161589682

namespace A140353

/-- `A175222(n+1)+4` -/
def P6277732930161589682.Spec : Prop :=
  ∀ n, P6277732930161589682.a n = A140353 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6277732930161589682.correct : P6277732930161589682.Spec := by
  intro n
  simp only [A140353, Nat.add_sub_cancel, A140353.P6277732930161589682.a, A140353.P3819678062006389091.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A175222, A175222.P10933161600630644520.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A140353

/-! ## A140353.P16384059385228381342

`A175221(n+1)+5`
-/

namespace A140353.P16384059385228381342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175221 (n + 1) + 5

end

end A140353.P16384059385228381342

namespace A140353

/-- `A175221(n+1)+5` -/
def P16384059385228381342.Spec : Prop :=
  ∀ n, P16384059385228381342.a n = A140353 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16384059385228381342.correct : P16384059385228381342.Spec := by
  intro n
  simp only [A140353, Nat.add_sub_cancel, A140353.P16384059385228381342.a, A140353.P3819678062006389091.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A175221, A175221.P11226718615464862765.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A140353

/-! ## A140353.P2527937448917607406

`A113935(n+1)+6`
-/

namespace A140353.P2527937448917607406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113935 (n + 1) + 6

end

end A140353.P2527937448917607406

namespace A140353

/-- `A113935(n+1)+6` -/
def P2527937448917607406.Spec : Prop :=
  ∀ n, P2527937448917607406.a n = A140353 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2527937448917607406.correct : P2527937448917607406.Spec := by
  intro n
  simp only [A140353, Nat.add_sub_cancel, A140353.P2527937448917607406.a, A140353.P3819678062006389091.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A113935, A113935.P8490065931569907193.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A140353

/-! ## A140353.P18283588913963266841

`A052147(n+1)+7`
-/

namespace A140353.P18283588913963266841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052147 (n + 1) + 7

end

end A140353.P18283588913963266841

namespace A140353

/-- `A052147(n+1)+7` -/
def P18283588913963266841.Spec : Prop :=
  ∀ n, P18283588913963266841.a n = A140353 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18283588913963266841.correct : P18283588913963266841.Spec := by
  intro n
  simp only [A140353, Nat.add_sub_cancel, A140353.P18283588913963266841.a, A140353.P3819678062006389091.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A052147, A052147.P15217781913070555828.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A140353

/-! ## A140353.P8225584844005397613

`A008864(n+1)+8`
-/

namespace A140353.P8225584844005397613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1) + 8

end

end A140353.P8225584844005397613

namespace A140353

/-- `A008864(n+1)+8` -/
def P8225584844005397613.Spec : Prop :=
  ∀ n, P8225584844005397613.a n = A140353 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8225584844005397613.correct : P8225584844005397613.Spec := by
  intro n
  simp only [A140353, Nat.add_sub_cancel, A140353.P8225584844005397613.a, A140353.P3819678062006389091.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A140353

/-! ## A140353.P3022233906809485740

`A028815(n+1)+8`
-/

namespace A140353.P3022233906809485740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028815 (n + 1) + 8

end

end A140353.P3022233906809485740

namespace A140353

/-- `A028815(n+1)+8` -/
def P3022233906809485740.Spec : Prop :=
  ∀ n, P3022233906809485740.a n = A140353 (n + 1)

end A140353

/-! ## A140353.P12127043850769630326

`A006093(n+1)+10`
-/

namespace A140353.P12127043850769630326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) + 10

end

end A140353.P12127043850769630326

namespace A140353

/-- `A006093(n+1)+10` -/
def P12127043850769630326.Spec : Prop :=
  ∀ n, P12127043850769630326.a n = A140353 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12127043850769630326.correct : P12127043850769630326.Spec := by
  intro n
  simp only [A140353, Nat.add_sub_cancel, A140353.P12127043850769630326.a, A140353.P3819678062006389091.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A140353

/-! ## A140353.P14419328188225897471

`A040976(n+1)+11`
-/

namespace A140353.P14419328188225897471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (n + 1) + 11

end

end A140353.P14419328188225897471

namespace A140353

/-- `A040976(n+1)+11` -/
def P14419328188225897471.Spec : Prop :=
  ∀ n, P14419328188225897471.a n = A140353 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14419328188225897471.correct : P14419328188225897471.Spec := by
  intro n
  simp only [A140353, Nat.add_sub_cancel, A140353.P14419328188225897471.a, A140353.P3819678062006389091.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A140353

/-! ## A140353.P8879544396401082343

`A014686(n+1)+A010733(n)`
-/

namespace A140353.P8879544396401082343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014686 (n + 1) + A010733 n

end

end A140353.P8879544396401082343

namespace A140353

/-- `A014686(n+1)+A010733(n)` -/
def P8879544396401082343.Spec : Prop :=
  ∀ n, P8879544396401082343.a n = A140353 (n + 1)

end A140353

/-! ## A140353.P6437822405486100049

`A020723(n)+A014692(n+1)`
-/

namespace A140353.P6437822405486100049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020723 n + A014692 (n + 1)

end

end A140353.P6437822405486100049

namespace A140353

/-- `A020723(n)+A014692(n+1)` -/
def P6437822405486100049.Spec : Prop :=
  ∀ n, P6437822405486100049.a n = A140353 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6437822405486100049.correct : P6437822405486100049.Spec := by
  intro n
  simp only [A140353, Nat.add_sub_cancel, A140353.P6437822405486100049.a, A140353.P3819678062006389091.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A014692, A014692.P2004927767556050134.a, A020723, A020723.P8213579202739937003.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A140353

/-! ## A140353.P13520168046450206182

`A022964(n)+A014688(n+1)`
-/

namespace A140353.P13520168046450206182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022964 n + A014688 (n + 1)

end

end A140353.P13520168046450206182

namespace A140353

/-- `A022964(n)+A014688(n+1)` -/
def P13520168046450206182.Spec : Prop :=
  ∀ n, P13520168046450206182.a n = A140353 (n + 1)

end A140353

/-! ## A140353.P7514503031263542228

`A095116(n+1)+A022965(n)`
-/

namespace A140353.P7514503031263542228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095116 (n + 1) + A022965 n

end

end A140353.P7514503031263542228

namespace A140353

/-- `A095116(n+1)+A022965(n)` -/
def P7514503031263542228.Spec : Prop :=
  ∀ n, P7514503031263542228.a n = A140353 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7514503031263542228.correct : P7514503031263542228.Spec := by
  intro n
  simp only [A140353, Nat.add_sub_cancel, A140353.P7514503031263542228.a, A140353.P3819678062006389091.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A022965, A022965.P10341752570683700963.a, A095116, A095116.P2789422422958858773.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A140353

/-!
# A140354: a(n) = binomial(n+9,9)*2^n.

The programs for A140354, the canonical program `A140354.P15097387036834541861` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140354 has offset 0).

The definition of A140354 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(n+9, 9)*2^n` (program `A140354.P15097387036834541861`, by `A140354.P15097387036834541861.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140354.P802027897403804263

`2^n*C(n+9, 9)`
-/

namespace A140354.P802027897403804263
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * Nat.choose (n + 9) 9

end

end A140354.P802027897403804263

namespace A140354

/-- `2^n*C(n+9, 9)` -/
def P802027897403804263.Spec : Prop :=
  ∀ n, (P802027897403804263.a n : ℤ) = A140354 n

/-- Found by the tactic `unfold_ring`. -/
theorem P802027897403804263.correct : P802027897403804263.Spec := by
  intro n
  simp only [A140354, Nat.add_sub_cancel, A140354.P802027897403804263.a, A140354.P15097387036834541861.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A140354

/-! ## A140354.P15097387036834541861

`C(n+9, 9)*2^n`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140354

/-- `C(n+9, 9)*2^n` -/
def P15097387036834541861.Spec : Prop :=
  ∀ n, (P15097387036834541861.a n : ℤ) = A140354 n

theorem P15097387036834541861.correct : P15097387036834541861.Spec := by
  intro n
  simp only [A140354]

end A140354

/-! ## A140354.P14697721720665533389

`2*a(n-1)+A140325(n)` with `a(0)=1`
-/

namespace A140354.P14697721720665533389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + A140325 n

end

end A140354.P14697721720665533389

namespace A140354

/-- `2*a(n-1)+A140325(n)` -/
def P14697721720665533389.Spec : Prop :=
  ∀ n, P14697721720665533389.a n = A140354 n

end A140354

/-! ## A140354.P11090253456966117551

`C(n+9, 9)/(1/2)^n`
-/

namespace A140354.P11090253456966117551
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 9) 9 : ℚ) / ((1 : ℚ) / 2) ^ n

end

end A140354.P11090253456966117551

namespace A140354

/-- `C(n+9, 9)/(1/2)^n` -/
def P11090253456966117551.Spec : Prop :=
  ∀ n, P11090253456966117551.a n = (A140354 n : ℚ)

/-- Found by the tactic `unfold_simp`. -/
theorem P11090253456966117551.correct : P11090253456966117551.Spec := by
  intro n
  simp only [A140354, Nat.add_sub_cancel, A140354.P11090253456966117551.a, A140354.P15097387036834541861.a, SequenceMachineLib.memo_apply]
  try simp

end A140354

/-! ## A140354.P697413970845121596

`(2+18/n)*a(n-1)` with `a(0)=1`
-/

namespace A140354.P697413970845121596
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (2 + 18 / (n : ℚ)) * a (n - 1)

end

end A140354.P697413970845121596

namespace A140354

/-- `(2+18/n)*a(n-1)` -/
def P697413970845121596.Spec : Prop :=
  ∀ n, P697413970845121596.a n = (A140354 n : ℚ)

end A140354

/-! ## A140354.P9022270099832494669

`2^n*A000582(n+9)`
-/

namespace A140354.P9022270099832494669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A000582 (n + 9)

end

end A140354.P9022270099832494669

namespace A140354

/-- `2^n*A000582(n+9)` -/
def P9022270099832494669.Spec : Prop :=
  ∀ n, P9022270099832494669.a n = A140354 n

/-- Found by the tactic `unfold_references`. -/
theorem P9022270099832494669.correct : P9022270099832494669.Spec := by
  intro n
  simp only [A140354, Nat.add_sub_cancel, A140354.P9022270099832494669.a, A140354.P15097387036834541861.a, A000582, A000582.P5339973766427948568.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A140354

/-! ## A140354.P14516418857483688086

`2^n*∑[A000581(n+8)]`
-/

namespace A140354.P14516418857483688086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000581 (n + 8)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A140354.P14516418857483688086

namespace A140354

/-- `2^n*∑[A000581(n+8)]` -/
def P14516418857483688086.Spec : Prop :=
  ∀ n, P14516418857483688086.a n = A140354 n

end A140354

/-! ## A140354.P8833469236162939232

`(A035927(n)+1)*A000079(n)`
-/

namespace A140354.P8833469236162939232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A035927 n + 1) * A000079 n

end

end A140354.P8833469236162939232

namespace A140354

/-- `(A035927(n)+1)*A000079(n)` -/
def P8833469236162939232.Spec : Prop :=
  ∀ n, P8833469236162939232.a n = A140354 n

/-- Found by the tactic `unfold_references`. -/
theorem P8833469236162939232.correct : P8833469236162939232.Spec := by
  intro n
  simp only [A140354, Nat.add_sub_cancel, A140354.P8833469236162939232.a, A140354.P15097387036834541861.a, A000079, A000079.P10855139691139572931.a, A035927, A035927.P5963660235913258710.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A140354

/-! ## A140354.P13550595853826849798

`∑[A000581(n+8)]*A000079(n)`
-/

namespace A140354.P13550595853826849798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000581 (n + 8)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000079 n

end

end A140354.P13550595853826849798

namespace A140354

/-- `∑[A000581(n+8)]*A000079(n)` -/
def P13550595853826849798.Spec : Prop :=
  ∀ n, P13550595853826849798.a n = A140354 n

end A140354

/-! ## A140354.P11417245933193270293

`∑[∑[A000580(n+7)]]*A000079(n)`
-/

namespace A140354.P11417245933193270293
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000580 (n + 7)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000079 n

end

end A140354.P11417245933193270293

namespace A140354

/-- `∑[∑[A000580(n+7)]]*A000079(n)` -/
def P11417245933193270293.Spec : Prop :=
  ∀ n, P11417245933193270293.a n = A140354 n

end A140354

/-! ## A140354.P8869578160653361035

`∑[A000581(n+8)]*∑[A011782(n)]`
-/

namespace A140354.P8869578160653361035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000581 (n + 8)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A140354.P8869578160653361035

namespace A140354

/-- `∑[A000581(n+8)]*∑[A011782(n)]` -/
def P8869578160653361035.Spec : Prop :=
  ∀ n, P8869578160653361035.a n = A140354 n

end A140354

/-! ## A140354.P18216185995634916055

`∑{#}[n, A003472(#+4)*A003472(n-#+4)]`
-/

namespace A140354.P18216185995634916055
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A003472 (k + 4) * A003472 ((n : ℤ) - (k : ℤ) + 4).toNat

end

end A140354.P18216185995634916055

namespace A140354

/-- `∑{#}[n, A003472(#+4)*A003472(n-#+4)]` -/
def P18216185995634916055.Spec : Prop :=
  ∀ n, P18216185995634916055.a n = A140354 n

end A140354

/-! ## A140354.P8359100998394510183

`∑{#}[n, C(n+9, 9)*C(n, #)]`
-/

namespace A140354.P8359100998394510183
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (n + 9) 9 * Nat.choose n k

end

end A140354.P8359100998394510183

namespace A140354

/-- `∑{#}[n, C(n+9, 9)*C(n, #)]` -/
def P8359100998394510183.Spec : Prop :=
  ∀ n, (P8359100998394510183.a n : ℤ) = A140354 n

end A140354

/-! ## A140354.P5370010082766438373

`∑{#}[n, C(n, #)*A008419(#)]`
-/

namespace A140354.P5370010082766438373
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A008419 k

end

end A140354.P5370010082766438373

namespace A140354

/-- `∑{#}[n, C(n, #)*A008419(#)]` -/
def P5370010082766438373.Spec : Prop :=
  ∀ n, P5370010082766438373.a n = A140354 n

end A140354

/-! ## A140354.P3368854516513997844

`A054340(n)/A000079(n)`
-/

namespace A140354.P3368854516513997844
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054340 n : ℚ) / (A000079 n : ℚ)

end

end A140354.P3368854516513997844

namespace A140354

/-- `A054340(n)/A000079(n)` -/
def P3368854516513997844.Spec : Prop :=
  ∀ n, P3368854516513997844.a n = (A140354 n : ℚ)

end A140354

/-! ## A140354.P15532166219583850409

`A054340(n)/(A000051(n)-1)`
-/

namespace A140354.P15532166219583850409
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054340 n : ℚ) / (A000051 n - 1 : ℚ)

end

end A140354.P15532166219583850409

namespace A140354

/-- `A054340(n)/(A000051(n)-1)` -/
def P15532166219583850409.Spec : Prop :=
  ∀ n, P15532166219583850409.a n = (A140354 n : ℚ)

end A140354

/-! ## A140354.P8571246062849657345

`A173123(n)/3^n`
-/

namespace A140354.P8571246062849657345
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A173123 n : ℚ) / (3 ^ n : ℚ)

end

end A140354.P8571246062849657345

namespace A140354

/-- `A173123(n)/3^n` -/
def P8571246062849657345.Spec : Prop :=
  ∀ n, P8571246062849657345.a n = (A140354 n : ℚ)

end A140354

/-!
# A140355: Smallest integer such that the first n multiples of a(n) have a number of divisors that is strictly increasing.

The programs for A140355, there is no canonical definition to state claims against.
-/

/-! ## A140355.P9315006945028391357

`∏{p}[n!, A106037(#)]`
-/

namespace A140355.P9315006945028391357
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A106037 p

end

end A140355.P9315006945028391357

/-! ## A140355.P15700476236044990959

`A123258(∏{p}[n!, #])`
-/

namespace A140355.P15700476236044990959
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123258 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A140355.P15700476236044990959

/-! ## A140355.P3430140895866663695

`A324553(∏{p}[∑{digits}[n, #!], #])`
-/

namespace A140355.P3430140895866663695
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => Nat.factorial x).sum

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324553 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A140355.P3430140895866663695

/-!
# A140356: Triangle T(n,m) read by rows: m! if m <= floor(n/2), and (n-m)! otherwise.

The programs for A140356, there is no canonical definition to state claims against.
-/

/-! ## A140356.P15777058145426367176

`min(col(n), row(n)-col(n))!`
-/

namespace A140356.P15777058145426367176
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (min (SequenceMachineLib.triCol n : ℤ) ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))).toNat

end

end A140356.P15777058145426367176

/-! ## A140356.P11916343221767260471

`gcd((row(n)-col(n))!, col(n)!)`
-/

namespace A140356.P11916343221767260471
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (Nat.factorial ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat) (Nat.factorial (SequenceMachineLib.triCol n))

end

end A140356.P11916343221767260471

/-! ## A140356.P17529985553473962652

`val(2^(row(n)-col(n))*3^col(n), 6)!`
-/

namespace A140356.P17529985553473962652
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.valuation (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) * (3 ^ SequenceMachineLib.triCol n : ℚ))).toNat 6)

end

end A140356.P17529985553473962652

/-! ## A140356.P13990573815957517127

`A004197(n)!`
-/

namespace A140356.P13990573815957517127
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A004197 n).toNat

end

end A140356.P13990573815957517127

/-! ## A140356.P5325492539057879739

`log2(A144464(n))!`
-/

namespace A140356.P5325492539057879739
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.roundAway (Real.logb 2 (A144464 n : ℝ))).toNat

end

end A140356.P5325492539057879739

/-! ## A140356.P6207240900012572809

`val(A152714(n), 3)!`
-/

namespace A140356.P6207240900012572809
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.valuation (A152714 n).toNat 3)

end

end A140356.P6207240900012572809

/-! ## A140356.P1327168693889527631

`val(A152717(n), 5)!`
-/

namespace A140356.P1327168693889527631
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.valuation (A152717 n).toNat 5)

end

end A140356.P1327168693889527631

/-! ## A140356.P6976638968905705471

`val(A036561(n), 6)!`
-/

namespace A140356.P6976638968905705471
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.valuation (A036561 n).toNat 6)

end

end A140356.P6976638968905705471

/-! ## A140356.P11034490367604514000

`val(A175840(n), 6)!`
-/

namespace A140356.P11034490367604514000
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.valuation (A175840 n).toNat 6)

end

end A140356.P11034490367604514000

/-! ## A140356.P13769117798608164085

`(A003983(n+1)-1)!`
-/

namespace A140356.P13769117798608164085
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A003983 (n + 1) - 1).toNat

end

end A140356.P13769117798608164085

/-!
# A140357: a(1)=1; a(n)=floor(4*a(n-1)*(n-a(n-1)) / n) for n > 1.

The programs for A140357, the canonical program `A140357.P4194973612045616122` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140357 has offset 1).

The definition of A140357 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(4*a(n-1)*(n+1-a(n-1))/(n+1))` (program `A140357.P4194973612045616122`, by `A140357.P4194973612045616122.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140357.P4194973612045616122

`floor(4*a(n-1)*(n+1-a(n-1))/(n+1))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140357

/-- `floor(4*a(n-1)*(n+1-a(n-1))/(n+1))` -/
def P4194973612045616122.Spec : Prop :=
  ∀ n, P4194973612045616122.a n = A140357 (n + 1)

theorem P4194973612045616122.correct : P4194973612045616122.Spec := by
  intro n
  simp only [A140357, Nat.add_sub_cancel]

end A140357

/-! ## A140357.P11307208718135635294

`floor(4*(a(n-1)-a(n-1)²/(n+1)))` with `a(0)=1`
-/

namespace A140357.P11307208718135635294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊4 * ((a (n - 1) : ℚ) - (a (n - 1) ^ 2 : ℚ) / (n + 1 : ℚ))⌋

end

end A140357.P11307208718135635294

namespace A140357

/-- `floor(4*(a(n-1)-a(n-1)²/(n+1)))` -/
def P11307208718135635294.Spec : Prop :=
  ∀ n, P11307208718135635294.a n = A140357 (n + 1)

/-- Found by the tactic `unfold_field_simp`. -/
theorem P11307208718135635294.correct : P11307208718135635294.Spec := by
  intro n
  simp only [A140357, Nat.add_sub_cancel, A140357.P11307208718135635294.a, A140357.P4194973612045616122.a, SequenceMachineLib.memo_apply]
  try push_cast
  try field_simp
  try (first | ring1 | ring_nf)

end A140357

/-!
# A140358: Smallest nonnegative integer k such that n = +-1+-2+-...+-k for some choice of +'s and -'s.

The programs for A140358, the canonical program `A140358.P7154466592656904482` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140358 has offset 0).

The definition of A140358 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140358.P16613408093203646473

`2+a(n+1-2*row(n))` with `a(0)=0, a(1)=1`
-/

namespace A140358.P16613408093203646473
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  2 + a (n + 1 - 2 * SequenceMachineLib.triRow n)

end

end A140358.P16613408093203646473

namespace A140358

/-- `2+a(n+1-2*row(n))` -/
def P16613408093203646473.Spec : Prop :=
  ∀ n, (P16613408093203646473.a n : ℤ) = A140358 n

end A140358

/-! ## A140358.P9874635613128018366

`a(∑[(-1)^A173786(n)])+2` with `a(0)=0, a(1)=1`
-/

namespace A140358.P9874635613128018366
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A173786 n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)).toNat + 2

end

end A140358.P9874635613128018366

namespace A140358

/-- `a(∑[(-1)^A173786(n)])+2` -/
def P9874635613128018366.Spec : Prop :=
  ∀ n, (P9874635613128018366.a n : ℤ) = A140358 n

end A140358

/-! ## A140358.P7154466592656904482

`a(2-A131507(n)+n)+2` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A140358

/-- `a(2-A131507(n)+n)+2` -/
def P7154466592656904482.Spec : Prop :=
  ∀ n, (P7154466592656904482.a n : ℤ) = A140358 n

theorem P7154466592656904482.correct : P7154466592656904482.Spec := by
  intro n
  simp only [A140358]

end A140358

/-! ## A140358.P5068651658031542596

`A070939(A393797(n))%A014137(n)`
-/

namespace A140358.P5068651658031542596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070939 (A393797 n).toNat) (A014137 n)

end

end A140358.P5068651658031542596

namespace A140358

/-- `A070939(A393797(n))%A014137(n)` -/
def P5068651658031542596.Spec : Prop :=
  ∀ n, P5068651658031542596.a n = A140358 n

end A140358

/-! ## A140358.P10806344863267163833

`A051162(n)-A014017(A192722(n+1))`
-/

namespace A140358.P10806344863267163833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051162 n - A014017 (A192722 (n + 1)).toNat

end

end A140358.P10806344863267163833

namespace A140358

/-- `A051162(n)-A014017(A192722(n+1))` -/
def P10806344863267163833.Spec : Prop :=
  ∀ n, P10806344863267163833.a n = A140358 n

end A140358

/-!
# A140359: a(n) = 2*a(n-1) + a(n-2) - 2*a(n-3), with initial terms 1, 1, 6.

The programs for A140359, the canonical program `A140359.P9830115038105565221` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140359 has offset 0).

The definition of A140359 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)+a(n-2)-2*a(n-3)` (program `A140359.P9830115038105565221`, by `A140359.P9830115038105565221.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140359.P4224374976227479991

`ogf((1-x+3x^2)/(1-2x-x^2+2x^3))`
-/

namespace A140359.P4224374976227479991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 3] [1, -2, -1, 2] n

end

end A140359.P4224374976227479991

namespace A140359

/-- `ogf((1-x+3x^2)/(1-2x-x^2+2x^3))` -/
def P4224374976227479991.Spec : Prop :=
  ∀ n, P4224374976227479991.a n = A140359 n

/-- Found by the tactic `generating_function`. -/
theorem P4224374976227479991.correct : P4224374976227479991.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A140359, Nat.add_sub_cancel, A140359.P4224374976227479991.a, A140359.P9830115038105565221.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A140359

/-! ## A140359.P7718415271103767488

`a(n-1)+2*a(n-2)+3` with `a(0)=1, a(1)=1`
-/

namespace A140359.P7718415271103767488
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) + 2 * a (n - 2) + 3

end

end A140359.P7718415271103767488

namespace A140359

/-- `a(n-1)+2*a(n-2)+3` -/
def P7718415271103767488.Spec : Prop :=
  ∀ n, (P7718415271103767488.a n : ℤ) = A140359 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7718415271103767488.correct : P7718415271103767488.Spec := by
  sequence_tactic Tactics.keepers_merged [A140359] [A140359.P7718415271103767488.a, A140359.P9830115038105565221.a] []

end A140359

/-! ## A140359.P9830115038105565221

`2*a(n-1)+a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=1, a(2)=6`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140359

/-- `2*a(n-1)+a(n-2)-2*a(n-3)` -/
def P9830115038105565221.Spec : Prop :=
  ∀ n, P9830115038105565221.a n = A140359 n

theorem P9830115038105565221.correct : P9830115038105565221.Spec := by
  intro n
  simp only [A140359]

end A140359

/-! ## A140359.P5925698734877353857

`(5*2^(n+1)-9+5*(-1)^n)/6`
-/

namespace A140359.P5925698734877353857
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 2 ^ (n + 1) : ℤ) - 9 + 5 * (-1) ^ n : ℚ) / 6

end

end A140359.P5925698734877353857

namespace A140359

/-- `(5*2^(n+1)-9+5*(-1)^n)/6` -/
def P5925698734877353857.Spec : Prop :=
  ∀ n, P5925698734877353857.a n = (A140359 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P5925698734877353857.correct : P5925698734877353857.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A140359, Nat.add_sub_cancel, A140359.P5925698734877353857.a, A140359.P9830115038105565221.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A140359, Nat.add_sub_cancel, A140359.P5925698734877353857.a, A140359.P9830115038105565221.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A140359

/-! ## A140359.P14328640052875009368

`5*2^(n-2)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A140359.P14328640052875009368
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  5 * (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) + a (n - 2)

end

end A140359.P14328640052875009368

namespace A140359

/-- `5*2^(n-2)+a(n-2)` -/
def P14328640052875009368.Spec : Prop :=
  ∀ n, P14328640052875009368.a n = (A140359 n : ℚ)

end A140359

/-! ## A140359.P12540070727925684870

`3+a(n-1)+2*a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A140359.P12540070727925684870
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  3 + a (n - 1) + 2 * a (n - 2)

end

end A140359.P12540070727925684870

namespace A140359

/-- `3+a(n-1)+2*a(n-2)` -/
def P12540070727925684870.Spec : Prop :=
  ∀ n, (P12540070727925684870.a n : ℤ) = A140359 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12540070727925684870.correct : P12540070727925684870.Spec := by
  sequence_tactic Tactics.keepers_merged [A140359] [A140359.P12540070727925684870.a, A140359.P9830115038105565221.a] []

end A140359

/-! ## A140359.P7078295841175394005

`a(n-1)+a(n-2)+a(n-2)+3` with `a(0)=1, a(1)=1`
-/

namespace A140359.P7078295841175394005
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) + (a (n - 2) + (a (n - 2) + 3))

end

end A140359.P7078295841175394005

namespace A140359

/-- `a(n-1)+a(n-2)+a(n-2)+3` -/
def P7078295841175394005.Spec : Prop :=
  ∀ n, (P7078295841175394005.a n : ℤ) = A140359 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7078295841175394005.correct : P7078295841175394005.Spec := by
  sequence_tactic Tactics.keepers_merged [A140359] [A140359.P7078295841175394005.a, A140359.P9830115038105565221.a] []

end A140359

/-! ## A140359.P2901975441875385219

`∑[abs(A140360(n))]`
-/

namespace A140359.P2901975441875385219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A140360 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A140359.P2901975441875385219

namespace A140359

/-- `∑[abs(A140360(n))]` -/
def P2901975441875385219.Spec : Prop :=
  ∀ n, P2901975441875385219.a n = A140359 n

end A140359

/-! ## A140359.P16543218883668279259

`5*A005578(n)-4`
-/

namespace A140359.P16543218883668279259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A005578 n - 4

end

end A140359.P16543218883668279259

namespace A140359

/-- `5*A005578(n)-4` -/
def P16543218883668279259.Spec : Prop :=
  ∀ n, P16543218883668279259.a n = A140359 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16543218883668279259.correct : P16543218883668279259.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A140359] [A140359.P16543218883668279259.a, A140359.P9830115038105565221.a] [A005578, A005578.P2291364383458398663.a]

end A140359

/-! ## A140359.P11156707836995829738

`2^n-A083944(n)`
-/

namespace A140359.P11156707836995829738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A083944 n

end

end A140359.P11156707836995829738

namespace A140359

/-- `2^n-A083944(n)` -/
def P11156707836995829738.Spec : Prop :=
  ∀ n, P11156707836995829738.a n = A140359 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11156707836995829738.correct : P11156707836995829738.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A140359] [A140359.P11156707836995829738.a, A140359.P9830115038105565221.a] [A083944, A083944.P8877717128862183118.a]

end A140359

/-! ## A140359.P12190358189952861026

`∑{#}[floor(n/2), C(n-#, #)*A146523(#)]`
-/

namespace A140359.P12190358189952861026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose ((n : ℤ) - (k : ℤ)).toNat k : ℤ) * A146523 k

end

end A140359.P12190358189952861026

namespace A140359

/-- `∑{#}[floor(n/2), C(n-#, #)*A146523(#)]` -/
def P12190358189952861026.Spec : Prop :=
  ∀ n, P12190358189952861026.a n = A140359 n

end A140359

/-! ## A140359.P14467154073876125917

`A097072(n)+A000225(n)`
-/

namespace A140359.P14467154073876125917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097072 n + A000225 n

end

end A140359.P14467154073876125917

namespace A140359

/-- `A097072(n)+A000225(n)` -/
def P14467154073876125917.Spec : Prop :=
  ∀ n, P14467154073876125917.a n = A140359 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14467154073876125917.correct : P14467154073876125917.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A140359] [A140359.P14467154073876125917.a, A140359.P9830115038105565221.a] [A000225, A000225.P6535533121115206393.a, A097072, A097072.P11471341785754716660.a]

end A140359

/-! ## A140359.P1633643226355147606

`A099430(n)+A000975(n)`
-/

namespace A140359.P1633643226355147606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099430 n + A000975 n

end

end A140359.P1633643226355147606

namespace A140359

/-- `A099430(n)+A000975(n)` -/
def P1633643226355147606.Spec : Prop :=
  ∀ n, P1633643226355147606.a n = A140359 n

end A140359

/-! ## A140359.P15695859946265745532

`A084640(n)+A059841(n)`
-/

namespace A140359.P15695859946265745532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084640 n + A059841 n

end

end A140359.P15695859946265745532

namespace A140359

/-- `A084640(n)+A059841(n)` -/
def P15695859946265745532.Spec : Prop :=
  ∀ n, P15695859946265745532.a n = A140359 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15695859946265745532.correct : P15695859946265745532.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A140359] [A140359.P15695859946265745532.a, A140359.P9830115038105565221.a] [A059841, A059841.P7264174615531153985.a, A084640, A084640.P10377429662176258933.a]

end A140359

/-! ## A140359.P7111992451874101273

`A084639(n)+A078008(n)`
-/

namespace A140359.P7111992451874101273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084639 n + A078008 n

end

end A140359.P7111992451874101273

namespace A140359

/-- `A084639(n)+A078008(n)` -/
def P7111992451874101273.Spec : Prop :=
  ∀ n, P7111992451874101273.a n = A140359 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7111992451874101273.correct : P7111992451874101273.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A140359] [A140359.P7111992451874101273.a, A140359.P9830115038105565221.a] [A078008, A078008.P1209086084566211837.a, A084639, A084639.P1953741775173059332.a]

end A140359

/-! ## A140359.P8916122435325851086

`A380384(n)+A004442(n)`
-/

namespace A140359.P8916122435325851086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380384 n + A004442 n

end

end A140359.P8916122435325851086

namespace A140359

/-- `A380384(n)+A004442(n)` -/
def P8916122435325851086.Spec : Prop :=
  ∀ n, P8916122435325851086.a n = A140359 n

end A140359

/-! ## A140359.P2186987931842306450

`A048573(n)-A000034(n)`
-/

namespace A140359.P2186987931842306450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048573 n - A000034 n

end

end A140359.P2186987931842306450

namespace A140359

/-- `A048573(n)-A000034(n)` -/
def P2186987931842306450.Spec : Prop :=
  ∀ n, P2186987931842306450.a n = A140359 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2186987931842306450.correct : P2186987931842306450.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A140359] [A140359.P2186987931842306450.a, A140359.P9830115038105565221.a] [A000034, A000034.P10773112074177680709.a, A048573, A048573.P2715505086605759479.a]

end A140359

/-! ## A140359.P13229467304337487850

`A084170(n)-A000035(n)`
-/

namespace A140359.P13229467304337487850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084170 n - A000035 n

end

end A140359.P13229467304337487850

namespace A140359

/-- `A084170(n)-A000035(n)` -/
def P13229467304337487850.Spec : Prop :=
  ∀ n, P13229467304337487850.a n = A140359 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13229467304337487850.correct : P13229467304337487850.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A140359] [A140359.P13229467304337487850.a, A140359.P9830115038105565221.a] [A000035, A000035.P2023072528413494694.a, A084170, A084170.P3384186663672245564.a]

end A140359

/-! ## A140359.P13667746031138772773

`A171231(n)-A010684(n)`
-/

namespace A140359.P13667746031138772773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171231 n - A010684 n

end

end A140359.P13667746031138772773

namespace A140359

/-- `A171231(n)-A010684(n)` -/
def P13667746031138772773.Spec : Prop :=
  ∀ n, P13667746031138772773.a n = A140359 n

end A140359

/-! ## A140359.P2633510748218622917

`A101622(n)-A167030(n)`
-/

namespace A140359.P2633510748218622917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101622 n - A167030 n

end

end A140359.P2633510748218622917

namespace A140359

/-- `A101622(n)-A167030(n)` -/
def P2633510748218622917.Spec : Prop :=
  ∀ n, P2633510748218622917.a n = A140359 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2633510748218622917.correct : P2633510748218622917.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A140359] [A140359.P2633510748218622917.a, A140359.P9830115038105565221.a] [A101622, A101622.P5730009193948016768.a, A167030, A167030.P11582105971661307295.a]

end A140359

/-!
# A140360: Inverse binomial transform of A140359.

The programs for A140360, the canonical program `A140360.P2514951082004527429` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140360 has offset 0).

The definition of A140360 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A140360.P4812099728678969376

`ogf((1+x+3x^2)/(1+x-2x^2))`
-/

namespace A140360.P4812099728678969376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 3] [1, 1, -2] n

end

end A140360.P4812099728678969376

namespace A140360

/-- `ogf((1+x+3x^2)/(1+x-2x^2))` -/
def P4812099728678969376.Spec : Prop :=
  ∀ n, P4812099728678969376.a n = A140360 n

/-- Found by the tactic `generating_function`. -/
theorem P4812099728678969376.correct : P4812099728678969376.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A140360, Nat.add_sub_cancel, A140360.P4812099728678969376.a, A140360.P2514951082004527429.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A140360

/-! ## A140360.P2514951082004527429

`5-2*a(n-1)` with `a(0)=1, a(1)=0`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140360

/-- `5-2*a(n-1)` -/
def P2514951082004527429.Spec : Prop :=
  ∀ n, P2514951082004527429.a n = A140360 n

theorem P2514951082004527429.correct : P2514951082004527429.Spec := by
  intro n
  simp only [A140360]

end A140360

/-! ## A140360.P17198219525316896016

`5-(a(n-1)+a(n-1))` with `a(0)=1, a(1)=0`
-/

namespace A140360.P17198219525316896016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  5 - (a (n - 1) + a (n - 1))

end

end A140360.P17198219525316896016

namespace A140360

/-- `5-(a(n-1)+a(n-1))` -/
def P17198219525316896016.Spec : Prop :=
  ∀ n, P17198219525316896016.a n = A140360 n

/-- Found by the tactic `unfold_ring`. -/
theorem P17198219525316896016.correct : P17198219525316896016.Spec := by
  intro n
  simp only [A140360, Nat.add_sub_cancel, A140360.P17198219525316896016.a, A140360.P2514951082004527429.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A140360

/-! ## A140360.P17245777802498136039

`5-a(n-1)-a(n-1)` with `a(0)=1, a(1)=0`
-/

namespace A140360.P17245777802498136039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  5 - a (n - 1) - a (n - 1)

end

end A140360.P17245777802498136039

namespace A140360

/-- `5-a(n-1)-a(n-1)` -/
def P17245777802498136039.Spec : Prop :=
  ∀ n, P17245777802498136039.a n = A140360 n

/-- Found by the tactic `unfold_ring`. -/
theorem P17245777802498136039.correct : P17245777802498136039.Spec := by
  intro n
  simp only [A140360, Nat.add_sub_cancel, A140360.P17245777802498136039.a, A140360.P2514951082004527429.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A140360

/-! ## A140360.P14241104183426254763

`A140966(n)-A123344(n)`
-/

namespace A140360.P14241104183426254763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140966 n - A123344 n

end

end A140360.P14241104183426254763

namespace A140360

/-- `A140966(n)-A123344(n)` -/
def P14241104183426254763.Spec : Prop :=
  ∀ n, P14241104183426254763.a n = A140360 n

end A140360

/-! ## A140360.P10966025406059753662

`1-A062157(n)*A084214(n)`
-/

namespace A140360.P10966025406059753662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A062157 n * A084214 n

end

end A140360.P10966025406059753662

namespace A140360

/-- `1-A062157(n)*A084214(n)` -/
def P10966025406059753662.Spec : Prop :=
  ∀ n, P10966025406059753662.a n = A140360 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10966025406059753662.correct : P10966025406059753662.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A140360] [A140360.P10966025406059753662.a, A140360.P2514951082004527429.a] [A062157, A062157.P13834877263571195293.a, A084214, A084214.P17183988949145241867.a]

end A140360

/-! ## A140360.P7555750410151884050

`∑[A123344(n+1)+A123344(n)]-A123344(n)`
-/

namespace A140360.P7555750410151884050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123344 (n + 1) + A123344 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A123344 n

end

end A140360.P7555750410151884050

namespace A140360

/-- `∑[A123344(n+1)+A123344(n)]-A123344(n)` -/
def P7555750410151884050.Spec : Prop :=
  ∀ n, P7555750410151884050.a n = A140360 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7555750410151884050.correct : P7555750410151884050.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A140360] [A140360.P7555750410151884050.f1, A140360.P7555750410151884050.a, A140360.P2514951082004527429.a] [A123344, A123344.P4808185925048640944.a]

end A140360

/-! ## A140360.P14575961631845869265

`∑[ogf((1+x+3x^2)/(1+2x))]`
-/

namespace A140360.P14575961631845869265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 3] [1, 2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A140360.P14575961631845869265

namespace A140360

/-- `∑[ogf((1+x+3x^2)/(1+2x))]` -/
def P14575961631845869265.Spec : Prop :=
  ∀ n, P14575961631845869265.a n = A140360 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14575961631845869265.correct : P14575961631845869265.Spec := by
  sequence_tactic Tactics.keepers_merged [A140360] [A140360.P14575961631845869265.f1, A140360.P14575961631845869265.a, A140360.P2514951082004527429.a] []

end A140360

/-! ## A140360.P16291675163690256275

`∑[xor(A082505(n), A110164(n))]`
-/

namespace A140360.P16291675163690256275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A082505 n) (A110164 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A140360.P16291675163690256275

namespace A140360

/-- `∑[xor(A082505(n), A110164(n))]` -/
def P16291675163690256275.Spec : Prop :=
  ∀ n, P16291675163690256275.a n = A140360 n

end A140360

/-! ## A140360.P16620457000820472607

`A137208(n)-A255047(A014681(n))`
-/

namespace A140360.P16620457000820472607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137208 n - A255047 (A014681 n).toNat

end

end A140360.P16620457000820472607

namespace A140360

/-- `A137208(n)-A255047(A014681(n))` -/
def P16620457000820472607.Spec : Prop :=
  ∀ n, P16620457000820472607.a n = A140360 n

end A140360

/-! ## A140360.P15335438464773362357

`∑{#}[n, (-1)^(n-#)*C(n, #)*A140359(#)]`
-/

namespace A140360.P15335438464773362357
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A140359 k : ℚ)

end

end A140360.P15335438464773362357

namespace A140360

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A140359(#)]` -/
def P15335438464773362357.Spec : Prop :=
  ∀ n, P15335438464773362357.a n = (A140360 n : ℚ)

end A140360

/-!
# A140361: Number of additions, subtractions, or multiplications necessary to reach n starting from 1 and 2.

The programs for A140361, there is no canonical definition to state claims against.
-/

/-! ## A140361.P7226235349446667444

`A173419(round(acot(n)+n))-1`
-/

namespace A140361.P7226235349446667444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173419 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat - 1

end

end A140361.P7226235349446667444

/-! ## A140361.P8059236723370973973

`A173419(A233583(n+1))-1`
-/

namespace A140361.P8059236723370973973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173419 (A233583 (n + 1)).toNat - 1

end

end A140361.P8059236723370973973

/-! ## A140361.P301766016712456307

`floor(A173419(A028310(n))/atan(2))`
-/

namespace A140361.P301766016712456307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A173419 (A028310 n).toNat : ℝ) / Real.arctan (2 : ℝ)⌋

end

end A140361.P301766016712456307

/-! ## A140361.P1557737377117380017

`A173419(A028310(n))-A157928(n)`
-/

namespace A140361.P1557737377117380017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173419 (A028310 n).toNat - A157928 n

end

end A140361.P1557737377117380017

/-! ## A140361.P16132329091553361645

`A070198(n)%A173419(A233583(n+1))`
-/

namespace A140361.P16132329091553361645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070198 n) (A173419 (A233583 (n + 1)).toNat)

end

end A140361.P16132329091553361645

/-! ## A140361.P4453256810583958174

`A198277(n)%A173419(A233583(n+1))`
-/

namespace A140361.P4453256810583958174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A198277 n) (A173419 (A233583 (n + 1)).toNat)

end

end A140361.P4453256810583958174

/-! ## A140361.P10247034997620845868

`A072828(n+1)%A173419(A233583(n+1))`
-/

namespace A140361.P10247034997620845868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A072828 (n + 1)) (A173419 (A233583 (n + 1)).toNat)

end

end A140361.P10247034997620845868

/-! ## A140361.P1687165222678349948

`A166931(n+1)%A173419(A233583(n+1))`
-/

namespace A140361.P1687165222678349948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A166931 (n + 1)) (A173419 (A233583 (n + 1)).toNat)

end

end A140361.P1687165222678349948

/-! ## A140361.P545456826841987235

`A127229(n+5)%A173419(A233583(n+1))`
-/

namespace A140361.P545456826841987235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A127229 (n + 5)) (A173419 (A233583 (n + 1)).toNat)

end

end A140361.P545456826841987235

/-!
# A140363: Number of n X n symmetric binary matrices with every 1 adjacent horizontally (and vertically) to some other 1.

The programs for A140363, there is no canonical definition to state claims against.
-/

/-! ## A140363.P9486270491142174519

`A002330(C(∑[2*n], n))`
-/

namespace A140363.P9486270491142174519
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002330 (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) n)

end

end A140363.P9486270491142174519

/-!
# A140365: a(n) = sum of primes in {6*n-5, 6*n-1}.

The programs for A140365, the canonical program `A140365.P10973033398787177259` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140365 has offset 1).

The definition of A140365 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A140365.P10973033398787177259

`(6*(n+1)-5)*A010051(6*(n+1)-5)+(6*(n+1)-1)*A010051(6*(n+1)-1)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A140365

/-- `(6*(n+1)-5)*A010051(6*(n+1)-5)+(6*(n+1)-1)*A010051(6*(n+1)-1)` -/
def P10973033398787177259.Spec : Prop :=
  ∀ n, P10973033398787177259.a n = A140365 (n + 1)

theorem P10973033398787177259.correct : P10973033398787177259.Spec := by
  intro n
  simp only [A140365, Nat.add_sub_cancel]

end A140365

/-! ## A140365.P6588504320958442536

`Δ[A007504(A100637(A004273(n)))]`
-/

namespace A140365.P6588504320958442536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (A100637 (A004273 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A140365.P6588504320958442536

namespace A140365

/-- `Δ[A007504(A100637(A004273(n)))]` -/
def P6588504320958442536.Spec : Prop :=
  ∀ n, P6588504320958442536.a n = A140365 (n + 1)

end A140365

/-! ## A140365.P12806570630694354205

`A085090(3*n+1)+A085090(3*(n+1))`
-/

namespace A140365.P12806570630694354205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085090 (3 * n + 1) + A085090 (3 * (n + 1))

end

end A140365.P12806570630694354205

namespace A140365

/-- `A085090(3*n+1)+A085090(3*(n+1))` -/
def P12806570630694354205.Spec : Prop :=
  ∀ n, P12806570630694354205.a n = A140365 (n + 1)

end A140365

/-! ## A140365.P10032465017588553899

`Δ[A034387(3*A004277(n))]`
-/

namespace A140365.P10032465017588553899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034387 (3 * A004277 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A140365.P10032465017588553899

namespace A140365

/-- `Δ[A034387(3*A004277(n))]` -/
def P10032465017588553899.Spec : Prop :=
  ∀ n, P10032465017588553899.a n = A140365 (n + 1)

end A140365

/-! ## A140365.P17711051328521752276

`Δ[A034387(lcm(3, A008458(n)))]`
-/

namespace A140365.P17711051328521752276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034387 (Int.lcm 3 (A008458 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A140365.P17711051328521752276

namespace A140365

/-- `Δ[A034387(lcm(3, A008458(n)))]` -/
def P17711051328521752276.Spec : Prop :=
  ∀ n, P17711051328521752276.a n = A140365 (n + 1)

end A140365

/-! ## A140365.P7394698179725708661

`Δ[A034387(A269369(2*(n+1)))]`
-/

namespace A140365.P7394698179725708661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034387 (A269369 (2 * (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A140365.P7394698179725708661

namespace A140365

/-- `Δ[A034387(A269369(2*(n+1)))]` -/
def P7394698179725708661.Spec : Prop :=
  ∀ n, P7394698179725708661.a n = A140365 (n + 1)

end A140365

/-! ## A140365.P11836408077031583036

`Δ[A034387(A204502(2*(n+2)))]`
-/

namespace A140365.P11836408077031583036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034387 (A204502 (2 * (n + 2))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A140365.P11836408077031583036

namespace A140365

/-- `Δ[A034387(A204502(2*(n+2)))]` -/
def P11836408077031583036.Spec : Prop :=
  ∀ n, P11836408077031583036.a n = A140365 (n + 1)

end A140365

/-! ## A140365.P5906711827519880018

`Δ[A034387(A038179(2*n+1)+1)]`
-/

namespace A140365.P5906711827519880018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034387 (A038179 (2 * n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A140365.P5906711827519880018

namespace A140365

/-- `Δ[A034387(A038179(2*n+1)+1)]` -/
def P5906711827519880018.Spec : Prop :=
  ∀ n, P5906711827519880018.a n = A140365 (n + 1)

end A140365

/-! ## A140365.P13924426374752927771

`Δ[A034387(A008486(A004277(n)))]`
-/

namespace A140365.P13924426374752927771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034387 (A008486 (A004277 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A140365.P13924426374752927771

namespace A140365

/-- `Δ[A034387(A008486(A004277(n)))]` -/
def P13924426374752927771.Spec : Prop :=
  ∀ n, P13924426374752927771.a n = A140365 (n + 1)

end A140365

/-! ## A140365.P7719357549582042165

`Δ[A034387(A159966(A008458(n)))]`
-/

namespace A140365.P7719357549582042165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034387 (A159966 (A008458 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A140365.P7719357549582042165

namespace A140365

/-- `Δ[A034387(A159966(A008458(n)))]` -/
def P7719357549582042165.Spec : Prop :=
  ∀ n, P7719357549582042165.a n = A140365 (n + 1)

end A140365

/-!
# A140366: a(n) = isprime(6n-1) + 2*isprime(6n-5), where isprime = A010051.

The programs for A140366, the canonical program `A140366.P6586416998045081192` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140366 has offset 1).

The definition of A140366 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A010051(6*(n+1)-1)+2*A010051(6*(n+1)-5)` (program `A140366.P6586416998045081192`, by `A140366.P6586416998045081192.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140366.P6586416998045081192

`A010051(6*(n+1)-1)+2*A010051(6*(n+1)-5)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A140366

/-- `A010051(6*(n+1)-1)+2*A010051(6*(n+1)-5)` -/
def P6586416998045081192.Spec : Prop :=
  ∀ n, P6586416998045081192.a n = A140366 (n + 1)

theorem P6586416998045081192.correct : P6586416998045081192.Spec := by
  intro n
  simp only [A140366, Nat.add_sub_cancel]

end A140366

/-! ## A140366.P8261536132006370295

`A101264(3*n+2)+2*A101264(3*n)`
-/

namespace A140366.P8261536132006370295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101264 (3 * n + 2) + 2 * A101264 (3 * n)

end

end A140366.P8261536132006370295

namespace A140366

/-- `A101264(3*n+2)+2*A101264(3*n)` -/
def P8261536132006370295.Spec : Prop :=
  ∀ n, P8261536132006370295.a n = A140366 (n + 1)

end A140366

/-! ## A140366.P2225609843449735241

`A087284(A187829(n+1)-A087295(n))`
-/

namespace A140366.P2225609843449735241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087284 (A187829 (n + 1) - A087295 n).toNat

end

end A140366.P2225609843449735241

namespace A140366

/-- `A087284(A187829(n+1)-A087295(n))` -/
def P2225609843449735241.Spec : Prop :=
  ∀ n, P2225609843449735241.a n = A140366 (n + 1)

end A140366

/-! ## A140366.P13342944320807094722

`A305389(xor(A259933(n+1), A288368(n)))`
-/

namespace A140366.P13342944320807094722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305389 (Int.xor (A259933 (n + 1)) (A288368 n)).toNat

end

end A140366.P13342944320807094722

namespace A140366

/-- `A305389(xor(A259933(n+1), A288368(n)))` -/
def P13342944320807094722.Spec : Prop :=
  ∀ n, P13342944320807094722.a n = A140366 (n + 1)

end A140366

/-! ## A140366.P6810918286681520423

`A245077(A020481(3*(n+1))^A377758(3*n+4))`
-/

namespace A140366.P6810918286681520423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245077 (SequenceMachineLib.roundAway ((A020481 (3 * (n + 1)) : ℚ) ^ (A377758 (3 * n + 4) : ℤ))).toNat

end

end A140366.P6810918286681520423

namespace A140366

/-- `A245077(A020481(3*(n+1))^A377758(3*n+4))` -/
def P6810918286681520423.Spec : Prop :=
  ∀ n, P6810918286681520423.a n = A140366 (n + 1)

end A140366

/-!
# A140367: Composites of the form 26k + 5.

The programs for A140367, the canonical program `A140367.P5913392187003139529` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140367 has offset 1).

The definition of A140367 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1969 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140367.P11526238063216054394

`filter[A154609(2*n), A005171(#)]`
-/

namespace A140367.P11526238063216054394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154609 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A140367.P11526238063216054394

namespace A140367

/-- `filter[A154609(2*n), A005171(#)]` -/
def P11526238063216054394.Spec : Prop :=
  ∀ n, P11526238063216054394.a n = A140367 (n + 1)

end A140367

/-! ## A140367.P5913392187003139529

`filter[A154609(2*n), A066247(#)]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A140367

/-- `filter[A154609(2*n), A066247(#)]` -/
def P5913392187003139529.Spec : Prop :=
  ∀ n, P5913392187003139529.a n = A140367 (n + 1)

theorem P5913392187003139529.correct : P5913392187003139529.Spec := by
  intro n
  simp only [A140367, Nat.add_sub_cancel]

end A140367

/-! ## A140367.P63351478287003044

`filter[A154609(2*n), A202238(#)]`
-/

namespace A140367.P63351478287003044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154609 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A140367.P63351478287003044

namespace A140367

/-- `filter[A154609(2*n), A202238(#)]` -/
def P63351478287003044.Spec : Prop :=
  ∀ n, P63351478287003044.a n = A140367 (n + 1)

end A140367

/-! ## A140367.P11628789804981715973

`filter[A154609(2*n), A292438(#)]`
-/

namespace A140367.P11628789804981715973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154609 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A140367.P11628789804981715973

namespace A140367

/-- `filter[A154609(2*n), A292438(#)]` -/
def P11628789804981715973.Spec : Prop :=
  ∀ n, P11628789804981715973.a n = A140367 (n + 1)

end A140367

/-! ## A140367.P9451907099630465640

`filter[A154609(2*n), A323162(#)]`
-/

namespace A140367.P9451907099630465640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154609 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323162 (f1 j).toNat = 1) n)

end

end A140367.P9451907099630465640

namespace A140367

/-- `filter[A154609(2*n), A323162(#)]` -/
def P9451907099630465640.Spec : Prop :=
  ∀ n, P9451907099630465640.a n = A140367 (n + 1)

end A140367

/-! ## A140367.P702484445587782274

`filter[A063219(3*n+1), A202238(#)]`
-/

namespace A140367.P702484445587782274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063219 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A140367.P702484445587782274

namespace A140367

/-- `filter[A063219(3*n+1), A202238(#)]` -/
def P702484445587782274.Spec : Prop :=
  ∀ n, P702484445587782274.a n = A140367 (n + 1)

end A140367

/-! ## A140367.P719350188285580205

`filter[A063219(3*n+1), A292438(#)]`
-/

namespace A140367.P719350188285580205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063219 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A140367.P719350188285580205

namespace A140367

/-- `filter[A063219(3*n+1), A292438(#)]` -/
def P719350188285580205.Spec : Prop :=
  ∀ n, P719350188285580205.a n = A140367 (n + 1)

end A140367

/-! ## A140367.P6526832253851435997

`filter[A063219(3*n+1), A323162(#)]`
-/

namespace A140367.P6526832253851435997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063219 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323162 (f1 j).toNat = 1) n)

end

end A140367.P6526832253851435997

namespace A140367

/-- `filter[A063219(3*n+1), A323162(#)]` -/
def P6526832253851435997.Spec : Prop :=
  ∀ n, P6526832253851435997.a n = A140367 (n + 1)

end A140367

/-! ## A140367.P7793678162239616154

`∩[A103246(n+1), A154609(n)]`
-/

namespace A140367.P7793678162239616154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103246 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154609 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140367.P7793678162239616154

namespace A140367

/-- `∩[A103246(n+1), A154609(n)]` -/
def P7793678162239616154.Spec : Prop :=
  ∀ n, (P7793678162239616154.a n : ℤ) = A140367 (n + 1)

end A140367

/-! ## A140367.P7453118443216667282

`∩[A103246(n+1), A306285(n+1)+1]`
-/

namespace A140367.P7453118443216667282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103246 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306285 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140367.P7453118443216667282

namespace A140367

/-- `∩[A103246(n+1), A306285(n+1)+1]` -/
def P7453118443216667282.Spec : Prop :=
  ∀ n, (P7453118443216667282.a n : ℤ) = A140367 (n + 1)

end A140367

/-! ## A140367.P11783220340861982124

`∩[A082686(n+1), A154609(n)]`
-/

namespace A140367.P11783220340861982124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082686 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154609 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140367.P11783220340861982124

namespace A140367

/-- `∩[A082686(n+1), A154609(n)]` -/
def P11783220340861982124.Spec : Prop :=
  ∀ n, (P11783220340861982124.a n : ℤ) = A140367 (n + 1)

end A140367

/-! ## A140367.P9213879684515629162

`∩[12*n+5+n, A226025(n+2)]`
-/

namespace A140367.P9213879684515629162
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12 * n + 5 + n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226025 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140367.P9213879684515629162

namespace A140367

/-- `∩[12*n+5+n, A226025(n+2)]` -/
def P9213879684515629162.Spec : Prop :=
  ∀ n, (P9213879684515629162.a n : ℤ) = A140367 (n + 1)

end A140367

/-! ## A140367.P3967230519173198490

`∩[A226025(n+1), A154609(n)]`
-/

namespace A140367.P3967230519173198490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226025 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154609 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140367.P3967230519173198490

namespace A140367

/-- `∩[A226025(n+1), A154609(n)]` -/
def P3967230519173198490.Spec : Prop :=
  ∀ n, (P3967230519173198490.a n : ℤ) = A140367 (n + 1)

end A140367

/-! ## A140367.P11830482973855771325

`∩[A226025(n+1), A186113(n)-1]`
-/

namespace A140367.P11830482973855771325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226025 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186113 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140367.P11830482973855771325

namespace A140367

/-- `∩[A226025(n+1), A186113(n)-1]` -/
def P11830482973855771325.Spec : Prop :=
  ∀ n, (P11830482973855771325.a n : ℤ) = A140367 (n + 1)

end A140367

/-! ## A140367.P13892075818704738912

`∩[A226025(n+1), A306285(n+1)+1]`
-/

namespace A140367.P13892075818704738912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226025 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306285 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140367.P13892075818704738912

namespace A140367

/-- `∩[A226025(n+1), A306285(n+1)+1]` -/
def P13892075818704738912.Spec : Prop :=
  ∀ n, (P13892075818704738912.a n : ℤ) = A140367 (n + 1)

end A140367

/-! ## A140367.P12102830772938290652

`∩[12*n+5+n, A014076(n+2)]`
-/

namespace A140367.P12102830772938290652
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12 * n + 5 + n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140367.P12102830772938290652

namespace A140367

/-- `∩[12*n+5+n, A014076(n+2)]` -/
def P12102830772938290652.Spec : Prop :=
  ∀ n, (P12102830772938290652.a n : ℤ) = A140367 (n + 1)

end A140367

/-! ## A140367.P12312272662646391957

`∩[12*n+5+n, A071904(n+2)]`
-/

namespace A140367.P12312272662646391957
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12 * n + 5 + n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071904 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140367.P12312272662646391957

namespace A140367

/-- `∩[12*n+5+n, A071904(n+2)]` -/
def P12312272662646391957.Spec : Prop :=
  ∀ n, (P12312272662646391957.a n : ℤ) = A140367 (n + 1)

end A140367

/-! ## A140367.P4867724793857751560

`∩[A014076(n+1), A154609(n)]`
-/

namespace A140367.P4867724793857751560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154609 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140367.P4867724793857751560

namespace A140367

/-- `∩[A014076(n+1), A154609(n)]` -/
def P4867724793857751560.Spec : Prop :=
  ∀ n, (P4867724793857751560.a n : ℤ) = A140367 (n + 1)

end A140367

/-! ## A140367.P9670752523161260838

`∩[A071904(n+1), A154609(n)]`
-/

namespace A140367.P9670752523161260838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071904 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154609 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140367.P9670752523161260838

namespace A140367

/-- `∩[A071904(n+1), A154609(n)]` -/
def P9670752523161260838.Spec : Prop :=
  ∀ n, (P9670752523161260838.a n : ℤ) = A140367 (n + 1)

end A140367

/-! ## A140367.P15296824989609913807

`∩[A014076(n+1), A127547(n)+1]`
-/

namespace A140367.P15296824989609913807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127547 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140367.P15296824989609913807

namespace A140367

/-- `∩[A014076(n+1), A127547(n)+1]` -/
def P15296824989609913807.Spec : Prop :=
  ∀ n, (P15296824989609913807.a n : ℤ) = A140367 (n + 1)

end A140367

/-!
# A140368: Composites of the form 26k + 17.

The programs for A140368, the canonical program `A140368.P2450783989444161693` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140368 has offset 1).

The definition of A140368 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1974 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140368.P2450783989444161693

`filter[A127547(2*n+1), A005171(#)]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A140368

/-- `filter[A127547(2*n+1), A005171(#)]` -/
def P2450783989444161693.Spec : Prop :=
  ∀ n, P2450783989444161693.a n = A140368 (n + 1)

theorem P2450783989444161693.correct : P2450783989444161693.Spec := by
  intro n
  simp only [A140368, Nat.add_sub_cancel]

end A140368

/-! ## A140368.P13998505868402798648

`filter[A127547(1+n*2), A066247(#)]`
-/

namespace A140368.P13998505868402798648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127547 (1 + n * 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A140368.P13998505868402798648

namespace A140368

/-- `filter[A127547(1+n*2), A066247(#)]` -/
def P13998505868402798648.Spec : Prop :=
  ∀ n, P13998505868402798648.a n = A140368 (n + 1)

end A140368

/-! ## A140368.P15789458329421141690

`filter[A127547(1+2*n), A202238(#)]`
-/

namespace A140368.P15789458329421141690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127547 (1 + 2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A140368.P15789458329421141690

namespace A140368

/-- `filter[A127547(1+2*n), A202238(#)]` -/
def P15789458329421141690.Spec : Prop :=
  ∀ n, P15789458329421141690.a n = A140368 (n + 1)

end A140368

/-! ## A140368.P4571641056534789533

`filter[A127547(2*n+1), A292438(#)]`
-/

namespace A140368.P4571641056534789533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127547 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A140368.P4571641056534789533

namespace A140368

/-- `filter[A127547(2*n+1), A292438(#)]` -/
def P4571641056534789533.Spec : Prop :=
  ∀ n, P4571641056534789533.a n = A140368 (n + 1)

end A140368

/-! ## A140368.P16592363063861198996

`filter[A127547(2*n+1), A323162(#)]`
-/

namespace A140368.P16592363063861198996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127547 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323162 (f1 j).toNat = 1) n)

end

end A140368.P16592363063861198996

namespace A140368

/-- `filter[A127547(2*n+1), A323162(#)]` -/
def P16592363063861198996.Spec : Prop :=
  ∀ n, P16592363063861198996.a n = A140368 (n + 1)

end A140368

/-! ## A140368.P5152794733356912419

`∩[A014076(n+1), A127547(n)]`
-/

namespace A140368.P5152794733356912419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127547 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140368.P5152794733356912419

namespace A140368

/-- `∩[A014076(n+1), A127547(n)]` -/
def P5152794733356912419.Spec : Prop :=
  ∀ n, (P5152794733356912419.a n : ℤ) = A140368 (n + 1)

end A140368

/-! ## A140368.P9703041276420697687

`∩[A071904(n+1), A127547(n)]`
-/

namespace A140368.P9703041276420697687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071904 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127547 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140368.P9703041276420697687

namespace A140368

/-- `∩[A071904(n+1), A127547(n)]` -/
def P9703041276420697687.Spec : Prop :=
  ∀ n, (P9703041276420697687.a n : ℤ) = A140368 (n + 1)

end A140368

/-! ## A140368.P2183377755761937008

`∩[A014076(n+1), A154609(n)-1]`
-/

namespace A140368.P2183377755761937008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154609 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140368.P2183377755761937008

namespace A140368

/-- `∩[A014076(n+1), A154609(n)-1]` -/
def P2183377755761937008.Spec : Prop :=
  ∀ n, (P2183377755761937008.a n : ℤ) = A140368 (n + 1)

end A140368

/-! ## A140368.P15644879199276224604

`∩[A071904(n+1), A154609(n)-1]`
-/

namespace A140368.P15644879199276224604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071904 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154609 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140368.P15644879199276224604

namespace A140368

/-- `∩[A071904(n+1), A154609(n)-1]` -/
def P15644879199276224604.Spec : Prop :=
  ∀ n, (P15644879199276224604.a n : ℤ) = A140368 (n + 1)

end A140368

/-! ## A140368.P6873973634222398819

`∩[A014076(n+1), A186113(n)-2]`
-/

namespace A140368.P6873973634222398819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186113 n - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140368.P6873973634222398819

namespace A140368

/-- `∩[A014076(n+1), A186113(n)-2]` -/
def P6873973634222398819.Spec : Prop :=
  ∀ n, (P6873973634222398819.a n : ℤ) = A140368 (n + 1)

end A140368

/-! ## A140368.P9940924075970797282

`∩[A014076(n+1), A190991(n)+3]`
-/

namespace A140368.P9940924075970797282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190991 n + 3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140368.P9940924075970797282

namespace A140368

/-- `∩[A014076(n+1), A190991(n)+3]` -/
def P9940924075970797282.Spec : Prop :=
  ∀ n, (P9940924075970797282.a n : ℤ) = A140368 (n + 1)

end A140368

/-! ## A140368.P2441328164887629330

`∩[A071904(n+1), A186113(n)-2]`
-/

namespace A140368.P2441328164887629330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071904 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186113 n - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140368.P2441328164887629330

namespace A140368

/-- `∩[A071904(n+1), A186113(n)-2]` -/
def P2441328164887629330.Spec : Prop :=
  ∀ n, (P2441328164887629330.a n : ℤ) = A140368 (n + 1)

end A140368

/-! ## A140368.P308592311355790336

`∩[A014076(n+1), A131877(n)+3-n]`
-/

namespace A140368.P308592311355790336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131877 n + (3 - (n : ℤ))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140368.P308592311355790336

namespace A140368

/-- `∩[A014076(n+1), A131877(n)+3-n]` -/
def P308592311355790336.Spec : Prop :=
  ∀ n, (P308592311355790336.a n : ℤ) = A140368 (n + 1)

end A140368

/-! ## A140368.P16758710793734433965

`∩[A306285(2*(n+1))-A306285(n+2), A014076(n+2)]`
-/

namespace A140368.P16758710793734433965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306285 (2 * (n + 1)) - A306285 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140368.P16758710793734433965

namespace A140368

/-- `∩[A306285(2*(n+1))-A306285(n+2), A014076(n+2)]` -/
def P16758710793734433965.Spec : Prop :=
  ∀ n, (P16758710793734433965.a n : ℤ) = A140368 (n + 1)

end A140368

/-! ## A140368.P4548098959430109039

`∩[A306285(2*(n+1))-A306285(n+2), A071904(n+2)]`
-/

namespace A140368.P4548098959430109039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306285 (2 * (n + 1)) - A306285 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071904 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140368.P4548098959430109039

namespace A140368

/-- `∩[A306285(2*(n+1))-A306285(n+2), A071904(n+2)]` -/
def P4548098959430109039.Spec : Prop :=
  ∀ n, (P4548098959430109039.a n : ℤ) = A140368 (n + 1)

end A140368

/-!
# A140369: Composites of the form 26k + 19.

The programs for A140369, the canonical program `A140369.P7518629714154131444` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140369 has offset 1).

The definition of A140369 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3039 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140369.P570449001790532475

`record[A171435(A186113(2*n+3))]`
-/

namespace A140369.P570449001790532475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (A186113 (2 * n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140369.P570449001790532475

namespace A140369

/-- `record[A171435(A186113(2*n+3))]` -/
def P570449001790532475.Spec : Prop :=
  ∀ n, P570449001790532475.a n = A140369 (n + 1)

end A140369

/-! ## A140369.P7518629714154131444

`filter[A063233(2*(n+1)), A354108(#)]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A140369

/-- `filter[A063233(2*(n+1)), A354108(#)]` -/
def P7518629714154131444.Spec : Prop :=
  ∀ n, P7518629714154131444.a n = A140369 (n + 1)

theorem P7518629714154131444.correct : P7518629714154131444.Spec := by
  intro n
  simp only [A140369, Nat.add_sub_cancel]

end A140369

/-! ## A140369.P3131824814471568181

`filter[A186113(2*n+1), A354108(#)]`
-/

namespace A140369.P3131824814471568181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186113 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354108 (f1 j).toNat = 1) n)

end

end A140369.P3131824814471568181

namespace A140369

/-- `filter[A186113(2*n+1), A354108(#)]` -/
def P3131824814471568181.Spec : Prop :=
  ∀ n, P3131824814471568181.a n = A140369 (n + 1)

end A140369

/-! ## A140369.P3584074313730202654

`filter[A063233(2*(n+1)), A005171(#)]`
-/

namespace A140369.P3584074313730202654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063233 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A140369.P3584074313730202654

namespace A140369

/-- `filter[A063233(2*(n+1)), A005171(#)]` -/
def P3584074313730202654.Spec : Prop :=
  ∀ n, P3584074313730202654.a n = A140369 (n + 1)

end A140369

/-! ## A140369.P14318801387863549913

`filter[A063233(2*(n+1)), A066247(#)]`
-/

namespace A140369.P14318801387863549913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063233 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A140369.P14318801387863549913

namespace A140369

/-- `filter[A063233(2*(n+1)), A066247(#)]` -/
def P14318801387863549913.Spec : Prop :=
  ∀ n, P14318801387863549913.a n = A140369 (n + 1)

end A140369

/-! ## A140369.P7147546118600986611

`filter[A186113(2*n+1), A005171(#)]`
-/

namespace A140369.P7147546118600986611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186113 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A140369.P7147546118600986611

namespace A140369

/-- `filter[A186113(2*n+1), A005171(#)]` -/
def P7147546118600986611.Spec : Prop :=
  ∀ n, P7147546118600986611.a n = A140369 (n + 1)

end A140369

/-! ## A140369.P12697309364484287996

`filter[A186113(2*n+1), A066247(#)]`
-/

namespace A140369.P12697309364484287996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186113 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A140369.P12697309364484287996

namespace A140369

/-- `filter[A186113(2*n+1), A066247(#)]` -/
def P12697309364484287996.Spec : Prop :=
  ∀ n, P12697309364484287996.a n = A140369 (n + 1)

end A140369

/-! ## A140369.P6713121620601766227

`filter[A063233(2*(n+1)), A202238(#)]`
-/

namespace A140369.P6713121620601766227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063233 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A140369.P6713121620601766227

namespace A140369

/-- `filter[A063233(2*(n+1)), A202238(#)]` -/
def P6713121620601766227.Spec : Prop :=
  ∀ n, P6713121620601766227.a n = A140369 (n + 1)

end A140369

/-! ## A140369.P1269875288349619323

`filter[A063233(2*(n+1)), A292438(#)]`
-/

namespace A140369.P1269875288349619323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063233 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A140369.P1269875288349619323

namespace A140369

/-- `filter[A063233(2*(n+1)), A292438(#)]` -/
def P1269875288349619323.Spec : Prop :=
  ∀ n, P1269875288349619323.a n = A140369 (n + 1)

end A140369

/-! ## A140369.P15081902576482288802

`filter[A063233(2*(n+1)), A323162(#)]`
-/

namespace A140369.P15081902576482288802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063233 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323162 (f1 j).toNat = 1) n)

end

end A140369.P15081902576482288802

namespace A140369

/-- `filter[A063233(2*(n+1)), A323162(#)]` -/
def P15081902576482288802.Spec : Prop :=
  ∀ n, P15081902576482288802.a n = A140369 (n + 1)

end A140369

/-! ## A140369.P13715738086219418130

`filter[A186113(2*n+1), A202238(#)]`
-/

namespace A140369.P13715738086219418130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186113 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A140369.P13715738086219418130

namespace A140369

/-- `filter[A186113(2*n+1), A202238(#)]` -/
def P13715738086219418130.Spec : Prop :=
  ∀ n, P13715738086219418130.a n = A140369 (n + 1)

end A140369

/-! ## A140369.P1008574147697260780

`filter[A186113(2*n+1), A292438(#)]`
-/

namespace A140369.P1008574147697260780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186113 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A140369.P1008574147697260780

namespace A140369

/-- `filter[A186113(2*n+1), A292438(#)]` -/
def P1008574147697260780.Spec : Prop :=
  ∀ n, P1008574147697260780.a n = A140369 (n + 1)

end A140369

/-! ## A140369.P4610937612787672183

`filter[A186113(2*n+1), A323162(#)]`
-/

namespace A140369.P4610937612787672183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186113 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323162 (f1 j).toNat = 1) n)

end

end A140369.P4610937612787672183

namespace A140369

/-- `filter[A186113(2*n+1), A323162(#)]` -/
def P4610937612787672183.Spec : Prop :=
  ∀ n, P4610937612787672183.a n = A140369 (n + 1)

end A140369

/-! ## A140369.P6878120237691465340

`∩[A082686(n+1), A186113(n)]`
-/

namespace A140369.P6878120237691465340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082686 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186113 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140369.P6878120237691465340

namespace A140369

/-- `∩[A082686(n+1), A186113(n)]` -/
def P6878120237691465340.Spec : Prop :=
  ∀ n, (P6878120237691465340.a n : ℤ) = A140369 (n + 1)

end A140369

/-! ## A140369.P12084896757319319478

`∩[A061346(n+1), A186113(n)]`
-/

namespace A140369.P12084896757319319478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061346 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186113 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140369.P12084896757319319478

namespace A140369

/-- `∩[A061346(n+1), A186113(n)]` -/
def P12084896757319319478.Spec : Prop :=
  ∀ n, (P12084896757319319478.a n : ℤ) = A140369 (n + 1)

end A140369

/-! ## A140369.P456853550113215677

`∩[A226025(n+1), A186113(n)]`
-/

namespace A140369.P456853550113215677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226025 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186113 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140369.P456853550113215677

namespace A140369

/-- `∩[A226025(n+1), A186113(n)]` -/
def P456853550113215677.Spec : Prop :=
  ∀ n, (P456853550113215677.a n : ℤ) = A140369 (n + 1)

end A140369

/-! ## A140369.P11705473024268772667

`∩[A226025(n+1), A154609(n)+1]`
-/

namespace A140369.P11705473024268772667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226025 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154609 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140369.P11705473024268772667

namespace A140369

/-- `∩[A226025(n+1), A154609(n)+1]` -/
def P11705473024268772667.Spec : Prop :=
  ∀ n, (P11705473024268772667.a n : ℤ) = A140369 (n + 1)

end A140369

/-! ## A140369.P2877252841653953988

`∩[A226025(n+1), A306285(n+1)-2]`
-/

namespace A140369.P2877252841653953988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226025 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306285 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140369.P2877252841653953988

namespace A140369

/-- `∩[A226025(n+1), A306285(n+1)-2]` -/
def P2877252841653953988.Spec : Prop :=
  ∀ n, (P2877252841653953988.a n : ℤ) = A140369 (n + 1)

end A140369

/-! ## A140369.P16927505735595767038

`∩[A014076(n+1), A186113(n)]`
-/

namespace A140369.P16927505735595767038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186113 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140369.P16927505735595767038

namespace A140369

/-- `∩[A014076(n+1), A186113(n)]` -/
def P16927505735595767038.Spec : Prop :=
  ∀ n, (P16927505735595767038.a n : ℤ) = A140369 (n + 1)

end A140369

/-! ## A140369.P17348634406614092746

`∩[A071904(n+1), A186113(n)]`
-/

namespace A140369.P17348634406614092746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071904 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186113 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140369.P17348634406614092746

namespace A140369

/-- `∩[A071904(n+1), A186113(n)]` -/
def P17348634406614092746.Spec : Prop :=
  ∀ n, (P17348634406614092746.a n : ℤ) = A140369 (n + 1)

end A140369

/-!
# A140370: Composites of the form 26k + 21.

The programs for A140370, the canonical program `A140370.P1270510423395856757` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140370 has offset 1).

The definition of A140370 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3056 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140370.P1270510423395856757

`record[A171435(A306285(2*(1+n)))]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A140370

/-- `record[A171435(A306285(2*(1+n)))]` -/
def P1270510423395856757.Spec : Prop :=
  ∀ n, P1270510423395856757.a n = A140370 (n + 1)

theorem P1270510423395856757.correct : P1270510423395856757.Spec := by
  intro n
  simp only [A140370, Nat.add_sub_cancel]

end A140370

/-! ## A140370.P14578988370299576141

`record[A171435(A186113(2*n+1)+2)]`
-/

namespace A140370.P14578988370299576141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (A186113 (2 * n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140370.P14578988370299576141

namespace A140370

/-- `record[A171435(A186113(2*n+1)+2)]` -/
def P14578988370299576141.Spec : Prop :=
  ∀ n, P14578988370299576141.a n = A140370 (n + 1)

end A140370

/-! ## A140370.P9360297500249552473

`filter[A306285(2*(1+n)), A005171(#)]`
-/

namespace A140370.P9360297500249552473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306285 (2 * (1 + n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A140370.P9360297500249552473

namespace A140370

/-- `filter[A306285(2*(1+n)), A005171(#)]` -/
def P9360297500249552473.Spec : Prop :=
  ∀ n, P9360297500249552473.a n = A140370 (n + 1)

end A140370

/-! ## A140370.P7641917086220613705

`filter[A306285(2*(n+1)), A066247(#)]`
-/

namespace A140370.P7641917086220613705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306285 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A140370.P7641917086220613705

namespace A140370

/-- `filter[A306285(2*(n+1)), A066247(#)]` -/
def P7641917086220613705.Spec : Prop :=
  ∀ n, P7641917086220613705.a n = A140370 (n + 1)

end A140370

/-! ## A140370.P18279945255429636235

`filter[A306285(2*(n+1)), A202238(#)]`
-/

namespace A140370.P18279945255429636235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306285 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A140370.P18279945255429636235

namespace A140370

/-- `filter[A306285(2*(n+1)), A202238(#)]` -/
def P18279945255429636235.Spec : Prop :=
  ∀ n, P18279945255429636235.a n = A140370 (n + 1)

end A140370

/-! ## A140370.P14275690862232500092

`filter[A306285(2*(n+1)), A292438(#)]`
-/

namespace A140370.P14275690862232500092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306285 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A140370.P14275690862232500092

namespace A140370

/-- `filter[A306285(2*(n+1)), A292438(#)]` -/
def P14275690862232500092.Spec : Prop :=
  ∀ n, P14275690862232500092.a n = A140370 (n + 1)

end A140370

/-! ## A140370.P14745746336045845231

`filter[A306285(2*(n+1)), A323162(#)]`
-/

namespace A140370.P14745746336045845231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306285 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323162 (f1 j).toNat = 1) n)

end

end A140370.P14745746336045845231

namespace A140370

/-- `filter[A306285(2*(n+1)), A323162(#)]` -/
def P14745746336045845231.Spec : Prop :=
  ∀ n, P14745746336045845231.a n = A140370 (n + 1)

end A140370

/-! ## A140370.P15123507839703637810

`eq[lcm(13, A323161(n+1)), A322809(n+1)]`
-/

namespace A140370.P15123507839703637810
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 13 (A323161 (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322809 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A140370.P15123507839703637810

namespace A140370

/-- `eq[lcm(13, A323161(n+1)), A322809(n+1)]` -/
def P15123507839703637810.Spec : Prop :=
  ∀ n, (P15123507839703637810.a n : ℤ) = A140370 (n + 1)

end A140370

/-! ## A140370.P8261167068412532329

`∩[A103246(n+1), A306285(n+1)]`
-/

namespace A140370.P8261167068412532329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103246 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306285 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140370.P8261167068412532329

namespace A140370

/-- `∩[A103246(n+1), A306285(n+1)]` -/
def P8261167068412532329.Spec : Prop :=
  ∀ n, (P8261167068412532329.a n : ℤ) = A140370 (n + 1)

end A140370

/-! ## A140370.P8459520719303124848

`∩[A082686(n+1), A306285(n+1)]`
-/

namespace A140370.P8459520719303124848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082686 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306285 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140370.P8459520719303124848

namespace A140370

/-- `∩[A082686(n+1), A306285(n+1)]` -/
def P8459520719303124848.Spec : Prop :=
  ∀ n, (P8459520719303124848.a n : ℤ) = A140370 (n + 1)

end A140370

/-! ## A140370.P8393660036373241500

`∩[A226025(n+1), A306285(n+1)]`
-/

namespace A140370.P8393660036373241500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226025 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306285 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140370.P8393660036373241500

namespace A140370

/-- `∩[A226025(n+1), A306285(n+1)]` -/
def P8393660036373241500.Spec : Prop :=
  ∀ n, (P8393660036373241500.a n : ℤ) = A140370 (n + 1)

end A140370

/-! ## A140370.P12818975165395617275

`∩[A226025(n+1), A186113(n)+2]`
-/

namespace A140370.P12818975165395617275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226025 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186113 n + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140370.P12818975165395617275

namespace A140370

/-- `∩[A226025(n+1), A186113(n)+2]` -/
def P12818975165395617275.Spec : Prop :=
  ∀ n, (P12818975165395617275.a n : ℤ) = A140370 (n + 1)

end A140370

/-! ## A140370.P6460639784217576557

`∩[A014076(n+1), A306285(n+1)]`
-/

namespace A140370.P6460639784217576557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306285 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140370.P6460639784217576557

namespace A140370

/-- `∩[A014076(n+1), A306285(n+1)]` -/
def P6460639784217576557.Spec : Prop :=
  ∀ n, (P6460639784217576557.a n : ℤ) = A140370 (n + 1)

end A140370

/-! ## A140370.P8774656461809357945

`∩[A071904(n+1), A306285(n+1)]`
-/

namespace A140370.P8774656461809357945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071904 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306285 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140370.P8774656461809357945

namespace A140370

/-- `∩[A071904(n+1), A306285(n+1)]` -/
def P8774656461809357945.Spec : Prop :=
  ∀ n, (P8774656461809357945.a n : ℤ) = A140370 (n + 1)

end A140370

/-! ## A140370.P5668065901094823022

`∩[A014076(n+1), A186113(n)+2]`
-/

namespace A140370.P5668065901094823022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186113 n + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140370.P5668065901094823022

namespace A140370

/-- `∩[A014076(n+1), A186113(n)+2]` -/
def P5668065901094823022.Spec : Prop :=
  ∀ n, (P5668065901094823022.a n : ℤ) = A140370 (n + 1)

end A140370

/-! ## A140370.P13263171569279216178

`∩[A071904(n+1), A186113(n)+2]`
-/

namespace A140370.P13263171569279216178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071904 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186113 n + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140370.P13263171569279216178

namespace A140370

/-- `∩[A071904(n+1), A186113(n)+2]` -/
def P13263171569279216178.Spec : Prop :=
  ∀ n, (P13263171569279216178.a n : ℤ) = A140370 (n + 1)

end A140370

/-! ## A140370.P7741610412161887583

`∩[A100764(2*(n+1))+n, A014076(n+2)]`
-/

namespace A140370.P7741610412161887583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100764 (2 * (n + 1)) + (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140370.P7741610412161887583

namespace A140370

/-- `∩[A100764(2*(n+1))+n, A014076(n+2)]` -/
def P7741610412161887583.Spec : Prop :=
  ∀ n, (P7741610412161887583.a n : ℤ) = A140370 (n + 1)

end A140370

/-! ## A140370.P14159307750473776336

`∩[A016993(2*n+1)-n, A014076(n+2)]`
-/

namespace A140370.P14159307750473776336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016993 (2 * n + 1) - (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140370.P14159307750473776336

namespace A140370

/-- `∩[A016993(2*n+1)-n, A014076(n+2)]` -/
def P14159307750473776336.Spec : Prop :=
  ∀ n, (P14159307750473776336.a n : ℤ) = A140370 (n + 1)

end A140370

/-! ## A140370.P17712240738020198057

`∩[A026476(2*(n+1))-n, A071904(n+2)]`
-/

namespace A140370.P17712240738020198057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026476 (2 * (n + 1)) - (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071904 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140370.P17712240738020198057

namespace A140370

/-- `∩[A026476(2*(n+1))-n, A071904(n+2)]` -/
def P17712240738020198057.Spec : Prop :=
  ∀ n, (P17712240738020198057.a n : ℤ) = A140370 (n + 1)

end A140370

/-! ## A140370.P10571859155744469128

`record[A171435(A004273(A269100(n)))]`
-/

namespace A140370.P10571859155744469128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (A004273 (A269100 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140370.P10571859155744469128

namespace A140370

/-- `record[A171435(A004273(A269100(n)))]` -/
def P10571859155744469128.Spec : Prop :=
  ∀ n, P10571859155744469128.a n = A140370 (n + 1)

end A140370

/-!
# A140371: Primes of the form 26k + 7.

The programs for A140371, the canonical program `A140371.P8695306409615514492` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140371 has offset 1).

The definition of A140371 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A140371.anchor (n : ℕ) (hn : 1 ≤ n) : A140371 n = (Nat.nth (fun p => p.Prime ∧ p % 26 ∈ ({7} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A140.A140371`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140371.P8695306409615514492

`∪[A142163(n+1), A142171(n+1)]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A140371

/-- `∪[A142163(n+1), A142171(n+1)]` -/
def P8695306409615514492.Spec : Prop :=
  ∀ n, (P8695306409615514492.a n : ℤ) = A140371 (n + 1)

theorem P8695306409615514492.correct : P8695306409615514492.Spec := by
  intro n
  simp only [A140371, Nat.add_sub_cancel]

end A140371

/-! ## A140371.P6995820507034355180

`∪[A142511(n+1), A142523(n+1)]`
-/

namespace A140371.P6995820507034355180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142511 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142523 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A140371.P6995820507034355180

namespace A140371

/-- `∪[A142511(n+1), A142523(n+1)]` -/
def P6995820507034355180.Spec : Prop :=
  ∀ n, (P6995820507034355180.a n : ℤ) = A140371 (n + 1)

end A140371

/-! ## A140371.P5509764702097083159

`p?[13*n-6]`
-/

namespace A140371.P5509764702097083159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (13 * n : ℤ) - 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A140371.P5509764702097083159

namespace A140371

/-- `p?[13*n-6]` -/
def P5509764702097083159.Spec : Prop :=
  ∀ n, P5509764702097083159.a n = A140371 (n + 1)

end A140371

/-! ## A140371.P13670066124678340742

`or(1, p?[26*n+7])`
-/

namespace A140371.P13670066124678340742
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  26 * n + 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A140371.P13670066124678340742

namespace A140371

/-- `or(1, p?[26*n+7])` -/
def P13670066124678340742.Spec : Prop :=
  ∀ n, (P13670066124678340742.a n : ℤ) = A140371 (n + 1)

end A140371

/-! ## A140371.P12861341038972782381

`lcm(p?[26*n+7], A010892(A008486(n)))`
-/

namespace A140371.P12861341038972782381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  26 * n + 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) (A010892 (A008486 n).toNat)

end

end A140371.P12861341038972782381

namespace A140371

/-- `lcm(p?[26*n+7], A010892(A008486(n)))` -/
def P12861341038972782381.Spec : Prop :=
  ∀ n, (P12861341038972782381.a n : ℤ) = A140371 (n + 1)

end A140371

/-! ## A140371.P6384964448784789292

`∩[A009087(n+1), A269044(n)]`
-/

namespace A140371.P6384964448784789292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009087 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269044 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140371.P6384964448784789292

namespace A140371

/-- `∩[A009087(n+1), A269044(n)]` -/
def P6384964448784789292.Spec : Prop :=
  ∀ n, (P6384964448784789292.a n : ℤ) = A140371 (n + 1)

end A140371

/-! ## A140371.P11336361146904928979

`∩[A038884(n+1), A269044(n)]`
-/

namespace A140371.P11336361146904928979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038884 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269044 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140371.P11336361146904928979

namespace A140371

/-- `∩[A038884(n+1), A269044(n)]` -/
def P11336361146904928979.Spec : Prop :=
  ∀ n, (P11336361146904928979.a n : ℤ) = A140371 (n + 1)

end A140371

/-! ## A140371.P11419333527272348799

`∩[A040127(n+1), A269044(n)]`
-/

namespace A140371.P11419333527272348799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040127 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269044 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140371.P11419333527272348799

namespace A140371

/-- `∩[A040127(n+1), A269044(n)]` -/
def P11419333527272348799.Spec : Prop :=
  ∀ n, (P11419333527272348799.a n : ℤ) = A140371 (n + 1)

end A140371

/-! ## A140371.P1650089718776819063

`∩[A120330(n+1), A269044(n)]`
-/

namespace A140371.P1650089718776819063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269044 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140371.P1650089718776819063

namespace A140371

/-- `∩[A120330(n+1), A269044(n)]` -/
def P1650089718776819063.Spec : Prop :=
  ∀ n, (P1650089718776819063.a n : ℤ) = A140371 (n + 1)

end A140371

/-! ## A140371.P17991191508000578128

`∩[A167119(n+1), A269044(n)]`
-/

namespace A140371.P17991191508000578128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167119 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269044 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140371.P17991191508000578128

namespace A140371

/-- `∩[A167119(n+1), A269044(n)]` -/
def P17991191508000578128.Spec : Prop :=
  ∀ n, (P17991191508000578128.a n : ℤ) = A140371 (n + 1)

end A140371

/-! ## A140371.P2890465708193447897

`∩[A215155(n+1), A269044(n)]`
-/

namespace A140371.P2890465708193447897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215155 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269044 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140371.P2890465708193447897

namespace A140371

/-- `∩[A215155(n+1), A269044(n)]` -/
def P2890465708193447897.Spec : Prop :=
  ∀ n, (P2890465708193447897.a n : ℤ) = A140371 (n + 1)

end A140371

/-! ## A140371.P5026934723309950121

`∩[A215207(n+1), A269044(n)]`
-/

namespace A140371.P5026934723309950121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215207 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269044 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140371.P5026934723309950121

namespace A140371

/-- `∩[A215207(n+1), A269044(n)]` -/
def P5026934723309950121.Spec : Prop :=
  ∀ n, (P5026934723309950121.a n : ℤ) = A140371 (n + 1)

end A140371

/-! ## A140371.P1194951069519791712

`∩[A215211(n+1), A269044(n)]`
-/

namespace A140371.P1194951069519791712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215211 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269044 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140371.P1194951069519791712

namespace A140371

/-- `∩[A215211(n+1), A269044(n)]` -/
def P1194951069519791712.Spec : Prop :=
  ∀ n, (P1194951069519791712.a n : ℤ) = A140371 (n + 1)

end A140371

/-! ## A140371.P6211773824216913929

`∩[A038884(n+1), A186113(n)+1]`
-/

namespace A140371.P6211773824216913929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038884 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186113 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140371.P6211773824216913929

namespace A140371

/-- `∩[A038884(n+1), A186113(n)+1]` -/
def P6211773824216913929.Spec : Prop :=
  ∀ n, (P6211773824216913929.a n : ℤ) = A140371 (n + 1)

end A140371

/-! ## A140371.P6641013027485950272

`∩[A040127(n+1), A186113(n)+1]`
-/

namespace A140371.P6641013027485950272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040127 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186113 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140371.P6641013027485950272

namespace A140371

/-- `∩[A040127(n+1), A186113(n)+1]` -/
def P6641013027485950272.Spec : Prop :=
  ∀ n, (P6641013027485950272.a n : ℤ) = A140371 (n + 1)

end A140371

/-! ## A140371.P1337006779516472067

`∩[A038884(n+1), A154609(n)+2]`
-/

namespace A140371.P1337006779516472067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038884 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154609 n + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140371.P1337006779516472067

namespace A140371

/-- `∩[A038884(n+1), A154609(n)+2]` -/
def P1337006779516472067.Spec : Prop :=
  ∀ n, (P1337006779516472067.a n : ℤ) = A140371 (n + 1)

end A140371

/-! ## A140371.P7136896773221292411

`∩[A040127(n+1), A154609(n)+2]`
-/

namespace A140371.P7136896773221292411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040127 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154609 n + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140371.P7136896773221292411

namespace A140371

/-- `∩[A040127(n+1), A154609(n)+2]` -/
def P7136896773221292411.Spec : Prop :=
  ∀ n, (P7136896773221292411.a n : ℤ) = A140371 (n + 1)

end A140371

/-! ## A140371.P5960777800555365202

`∩[A049545(n+1), A269044(n)]`
-/

namespace A140371.P5960777800555365202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049545 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269044 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140371.P5960777800555365202

namespace A140371

/-- `∩[A049545(n+1), A269044(n)]` -/
def P5960777800555365202.Spec : Prop :=
  ∀ n, (P5960777800555365202.a n : ℤ) = A140371 (n + 1)

end A140371

/-! ## A140371.P4696324705018919025

`∩[A070303(n+1), A269044(n)]`
-/

namespace A140371.P4696324705018919025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070303 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269044 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140371.P4696324705018919025

namespace A140371

/-- `∩[A070303(n+1), A269044(n)]` -/
def P4696324705018919025.Spec : Prop :=
  ∀ n, (P4696324705018919025.a n : ℤ) = A140371 (n + 1)

end A140371

/-! ## A140371.P3255026982830099435

`∩[A216285(n+1), A269044(n)]`
-/

namespace A140371.P3255026982830099435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216285 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269044 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140371.P3255026982830099435

namespace A140371

/-- `∩[A216285(n+1), A269044(n)]` -/
def P3255026982830099435.Spec : Prop :=
  ∀ n, (P3255026982830099435.a n : ℤ) = A140371 (n + 1)

end A140371

/-!
# A140372: Primes of the form 26k + 9.

The programs for A140372, the canonical program `A140372.P4605066223831443741` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140372 has offset 1).

The definition of A140372 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A140372.anchor (n : ℕ) (hn : 1 ≤ n) : A140372 n = (Nat.nth (fun p => p.Prime ∧ p % 26 ∈ ({9} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A140.A140372`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140372.P4605066223831443741

`∪[A142172(n+1), A142180(n+1)]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A140372

/-- `∪[A142172(n+1), A142180(n+1)]` -/
def P4605066223831443741.Spec : Prop :=
  ∀ n, (P4605066223831443741.a n : ℤ) = A140372 (n + 1)

theorem P4605066223831443741.correct : P4605066223831443741.Spec := by
  intro n
  simp only [A140372, Nat.add_sub_cancel]

end A140372

/-! ## A140372.P14409552511937944625

`∪[A142512(n+1), A142524(n+1)]`
-/

namespace A140372.P14409552511937944625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142512 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142524 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A140372.P14409552511937944625

namespace A140372

/-- `∪[A142512(n+1), A142524(n+1)]` -/
def P14409552511937944625.Spec : Prop :=
  ∀ n, (P14409552511937944625.a n : ℤ) = A140372 (n + 1)

end A140372

/-! ## A140372.P6189695487027934574

`p?[13*n-4]`
-/

namespace A140372.P6189695487027934574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (13 * n : ℤ) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A140372.P6189695487027934574

namespace A140372

/-- `p?[13*n-4]` -/
def P6189695487027934574.Spec : Prop :=
  ∀ n, P6189695487027934574.a n = A140372 (n + 1)

end A140372

/-! ## A140372.P11747551335474840879

`or(1, p?[13*n+9])`
-/

namespace A140372.P11747551335474840879
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13 * n + 9

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A140372.P11747551335474840879

namespace A140372

/-- `or(1, p?[13*n+9])` -/
def P11747551335474840879.Spec : Prop :=
  ∀ n, (P11747551335474840879.a n : ℤ) = A140372 (n + 1)

end A140372

/-! ## A140372.P9097709642379211941

`∩[A049545(n+1), A269100(n)-2]`
-/

namespace A140372.P9097709642379211941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049545 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140372.P9097709642379211941

namespace A140372

/-- `∩[A049545(n+1), A269100(n)-2]` -/
def P9097709642379211941.Spec : Prop :=
  ∀ n, (P9097709642379211941.a n : ℤ) = A140372 (n + 1)

end A140372

/-! ## A140372.P15322256164054951338

`∩[A070957(n+1), A269100(n)-2]`
-/

namespace A140372.P15322256164054951338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070957 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140372.P15322256164054951338

namespace A140372

/-- `∩[A070957(n+1), A269100(n)-2]` -/
def P15322256164054951338.Spec : Prop :=
  ∀ n, (P15322256164054951338.a n : ℤ) = A140372 (n + 1)

end A140372

/-! ## A140372.P18165855323098499652

`∩[12*n+9+n, A008578(n+2)]`
-/

namespace A140372.P18165855323098499652
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12 * n + 9 + n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140372.P18165855323098499652

namespace A140372

/-- `∩[12*n+9+n, A008578(n+2)]` -/
def P18165855323098499652.Spec : Prop :=
  ∀ n, (P18165855323098499652.a n : ℤ) = A140372 (n + 1)

end A140372

/-! ## A140372.P1068385961982859904

`∩[A000040(n+1), A269100(n)-2]`
-/

namespace A140372.P1068385961982859904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140372.P1068385961982859904

namespace A140372

/-- `∩[A000040(n+1), A269100(n)-2]` -/
def P1068385961982859904.Spec : Prop :=
  ∀ n, (P1068385961982859904.a n : ℤ) = A140372 (n + 1)

end A140372

/-! ## A140372.P19893124792170793

`∩[A004139(n+1), A269100(n)-2]`
-/

namespace A140372.P19893124792170793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140372.P19893124792170793

namespace A140372

/-- `∩[A004139(n+1), A269100(n)-2]` -/
def P19893124792170793.Spec : Prop :=
  ∀ n, (P19893124792170793.a n : ℤ) = A140372 (n + 1)

end A140372

/-! ## A140372.P4042108993615651978

`∩[A006005(n+1), A269100(n)-2]`
-/

namespace A140372.P4042108993615651978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140372.P4042108993615651978

namespace A140372

/-- `∩[A006005(n+1), A269100(n)-2]` -/
def P4042108993615651978.Spec : Prop :=
  ∀ n, (P4042108993615651978.a n : ℤ) = A140372 (n + 1)

end A140372

/-! ## A140372.P2593295857887957224

`∩[A008578(n+1), A269100(n)-2]`
-/

namespace A140372.P2593295857887957224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140372.P2593295857887957224

namespace A140372

/-- `∩[A008578(n+1), A269100(n)-2]` -/
def P2593295857887957224.Spec : Prop :=
  ∀ n, (P2593295857887957224.a n : ℤ) = A140372 (n + 1)

end A140372

/-! ## A140372.P8788109298525309945

`∩[A045319(n+1), A269100(n)-2]`
-/

namespace A140372.P8788109298525309945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140372.P8788109298525309945

namespace A140372

/-- `∩[A045319(n+1), A269100(n)-2]` -/
def P8788109298525309945.Spec : Prop :=
  ∀ n, (P8788109298525309945.a n : ℤ) = A140372 (n + 1)

end A140372

/-! ## A140372.P5394309597948384698

`∩[A045344(n+1), A269100(n)-2]`
-/

namespace A140372.P5394309597948384698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140372.P5394309597948384698

namespace A140372

/-- `∩[A045344(n+1), A269100(n)-2]` -/
def P5394309597948384698.Spec : Prop :=
  ∀ n, (P5394309597948384698.a n : ℤ) = A140372 (n + 1)

end A140372

/-! ## A140372.P14381646580602301418

`∩[A269100(n)+11, A033946(n+2)]`
-/

namespace A140372.P14381646580602301418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n + 11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140372.P14381646580602301418

namespace A140372

/-- `∩[A269100(n)+11, A033946(n+2)]` -/
def P14381646580602301418.Spec : Prop :=
  ∀ n, (P14381646580602301418.a n : ℤ) = A140372 (n + 1)

end A140372

/-! ## A140372.P17284070155436722399

`A000265(p?[26*n+9])`
-/

namespace A140372.P17284070155436722399
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  26 * n + 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A140372.P17284070155436722399

namespace A140372

/-- `A000265(p?[26*n+9])` -/
def P17284070155436722399.Spec : Prop :=
  ∀ n, P17284070155436722399.a n = A140372 (n + 1)

end A140372

/-! ## A140372.P15022894007831648623

`filter[9+n*13, A001222(#)]`
-/

namespace A140372.P15022894007831648623
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 + n * 13

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001222 (f1 j) = 1) n)

end

end A140372.P15022894007831648623

namespace A140372

/-- `filter[9+n*13, A001222(#)]` -/
def P15022894007831648623.Spec : Prop :=
  ∀ n, (P15022894007831648623.a n : ℤ) = A140372 (n + 1)

end A140372

/-! ## A140372.P781669942350394561

`A000040(A000720(p?[26*n+9]))`
-/

namespace A140372.P781669942350394561
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  26 * n + 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A000720 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))).toNat

end

end A140372.P781669942350394561

namespace A140372

/-- `A000040(A000720(p?[26*n+9]))` -/
def P781669942350394561.Spec : Prop :=
  ∀ n, P781669942350394561.a n = A140372 (n + 1)

end A140372

/-! ## A140372.P6972185289233414463

`filter[A092464(2*(n+1)), A010051(#)]`
-/

namespace A140372.P6972185289233414463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092464 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A140372.P6972185289233414463

namespace A140372

/-- `filter[A092464(2*(n+1)), A010051(#)]` -/
def P6972185289233414463.Spec : Prop :=
  ∀ n, P6972185289233414463.a n = A140372 (n + 1)

end A140372

/-! ## A140372.P12511930390298650396

`filter[A092464(2*(n+1)), A323153(#)]`
-/

namespace A140372.P12511930390298650396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092464 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A140372.P12511930390298650396

namespace A140372

/-- `filter[A092464(2*(n+1)), A323153(#)]` -/
def P12511930390298650396.Spec : Prop :=
  ∀ n, P12511930390298650396.a n = A140372 (n + 1)

end A140372

/-! ## A140372.P13482406215754644857

`filter[A315965(2*n), A010051(#)]`
-/

namespace A140372.P13482406215754644857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A315965 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A140372.P13482406215754644857

namespace A140372

/-- `filter[A315965(2*n), A010051(#)]` -/
def P13482406215754644857.Spec : Prop :=
  ∀ n, P13482406215754644857.a n = A140372 (n + 1)

end A140372

/-!
# A140373: Primes of the form 26*n+11.

The programs for A140373, the canonical program `A140373.P1707321820406862748` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140373 has offset 1).

The definition of A140373 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A140373.anchor (n : ℕ) (hn : 1 ≤ n) : A140373 n = (Nat.nth (fun p => p.Prime ∧ p % 26 ∈ ({11} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A140.A140373`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140373.P1707321820406862748

`∪[A142166(n+1), A142181(n+1)]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A140373

/-- `∪[A142166(n+1), A142181(n+1)]` -/
def P1707321820406862748.Spec : Prop :=
  ∀ n, (P1707321820406862748.a n : ℤ) = A140373 (n + 1)

theorem P1707321820406862748.correct : P1707321820406862748.Spec := by
  intro n
  simp only [A140373, Nat.add_sub_cancel]

end A140373

/-! ## A140373.P11196182272121338998

`∪[A142513(n+1), A142525(n+1)]`
-/

namespace A140373.P11196182272121338998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142513 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142525 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A140373.P11196182272121338998

namespace A140373

/-- `∪[A142513(n+1), A142525(n+1)]` -/
def P11196182272121338998.Spec : Prop :=
  ∀ n, (P11196182272121338998.a n : ℤ) = A140373 (n + 1)

end A140373

/-! ## A140373.P15997527517604850863

`p?[13*n-2]`
-/

namespace A140373.P15997527517604850863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (13 * n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A140373.P15997527517604850863

namespace A140373

/-- `p?[13*n-2]` -/
def P15997527517604850863.Spec : Prop :=
  ∀ n, P15997527517604850863.a n = A140373 (n + 1)

end A140373

/-! ## A140373.P15893543251541873964

`or(1, p?[a(n-1)+13])` with `a(0)=11`
-/

namespace A140373.P15893543251541873964
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [11] fun n f1 =>
  f1 (n - 1) + 13

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A140373.P15893543251541873964

namespace A140373

/-- `or(1, p?[a(n-1)+13])` -/
def P15893543251541873964.Spec : Prop :=
  ∀ n, (P15893543251541873964.a n : ℤ) = A140373 (n + 1)

end A140373

/-! ## A140373.P16248482498215849755

`A269100(A111369(n+1))`
-/

namespace A140373.P16248482498215849755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 (A111369 (n + 1)).toNat

end

end A140373.P16248482498215849755

namespace A140373

/-- `A269100(A111369(n+1))` -/
def P16248482498215849755.Spec : Prop :=
  ∀ n, P16248482498215849755.a n = A140373 (n + 1)

end A140373

/-! ## A140373.P621417930765789535

`∩[A009087(n+1), A269100(n)]`
-/

namespace A140373.P621417930765789535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009087 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140373.P621417930765789535

namespace A140373

/-- `∩[A009087(n+1), A269100(n)]` -/
def P621417930765789535.Spec : Prop :=
  ∀ n, (P621417930765789535.a n : ℤ) = A140373 (n + 1)

end A140373

/-! ## A140373.P16901074520955090334

`∩[A038884(n+1), A269100(n)]`
-/

namespace A140373.P16901074520955090334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038884 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140373.P16901074520955090334

namespace A140373

/-- `∩[A038884(n+1), A269100(n)]` -/
def P16901074520955090334.Spec : Prop :=
  ∀ n, (P16901074520955090334.a n : ℤ) = A140373 (n + 1)

end A140373

/-! ## A140373.P14302094466512857423

`∩[A040127(n+1), A269100(n)]`
-/

namespace A140373.P14302094466512857423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040127 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140373.P14302094466512857423

namespace A140373

/-- `∩[A040127(n+1), A269100(n)]` -/
def P14302094466512857423.Spec : Prop :=
  ∀ n, (P14302094466512857423.a n : ℤ) = A140373 (n + 1)

end A140373

/-! ## A140373.P6519246431598429540

`∩[A120330(n+1), A269100(n)]`
-/

namespace A140373.P6519246431598429540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140373.P6519246431598429540

namespace A140373

/-- `∩[A120330(n+1), A269100(n)]` -/
def P6519246431598429540.Spec : Prop :=
  ∀ n, (P6519246431598429540.a n : ℤ) = A140373 (n + 1)

end A140373

/-! ## A140373.P631123199747103830

`∩[A140561(n+1), A269100(n)]`
-/

namespace A140373.P631123199747103830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140561 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140373.P631123199747103830

namespace A140373

/-- `∩[A140561(n+1), A269100(n)]` -/
def P631123199747103830.Spec : Prop :=
  ∀ n, (P631123199747103830.a n : ℤ) = A140373 (n + 1)

end A140373

/-! ## A140373.P8700141384590897779

`∩[A167119(n+1), A269100(n)]`
-/

namespace A140373.P8700141384590897779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167119 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140373.P8700141384590897779

namespace A140373

/-- `∩[A167119(n+1), A269100(n)]` -/
def P8700141384590897779.Spec : Prop :=
  ∀ n, (P8700141384590897779.a n : ℤ) = A140373 (n + 1)

end A140373

/-! ## A140373.P15374375515986915657

`∩[A049545(n+1), A269100(n)]`
-/

namespace A140373.P15374375515986915657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049545 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140373.P15374375515986915657

namespace A140373

/-- `∩[A049545(n+1), A269100(n)]` -/
def P15374375515986915657.Spec : Prop :=
  ∀ n, (P15374375515986915657.a n : ℤ) = A140373 (n + 1)

end A140373

/-! ## A140373.P8804382838287608733

`∩[A216285(n+1), A269100(n)]`
-/

namespace A140373.P8804382838287608733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216285 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140373.P8804382838287608733

namespace A140373

/-- `∩[A216285(n+1), A269100(n)]` -/
def P8804382838287608733.Spec : Prop :=
  ∀ n, (P8804382838287608733.a n : ℤ) = A140373 (n + 1)

end A140373

/-! ## A140373.P7386733203636652340

`∩[A070957(n+1), A269100(n)]`
-/

namespace A140373.P7386733203636652340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070957 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140373.P7386733203636652340

namespace A140373

/-- `∩[A070957(n+1), A269100(n)]` -/
def P7386733203636652340.Spec : Prop :=
  ∀ n, (P7386733203636652340.a n : ℤ) = A140373 (n + 1)

end A140373

/-! ## A140373.P17857131242365106856

`∩[A087490(n+1), A269100(n)]`
-/

namespace A140373.P17857131242365106856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087490 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140373.P17857131242365106856

namespace A140373

/-- `∩[A087490(n+1), A269100(n)]` -/
def P17857131242365106856.Spec : Prop :=
  ∀ n, (P17857131242365106856.a n : ℤ) = A140373 (n + 1)

end A140373

/-! ## A140373.P6343720415362349681

`∩[A000040(n+1), A269100(n)]`
-/

namespace A140373.P6343720415362349681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140373.P6343720415362349681

namespace A140373

/-- `∩[A000040(n+1), A269100(n)]` -/
def P6343720415362349681.Spec : Prop :=
  ∀ n, (P6343720415362349681.a n : ℤ) = A140373 (n + 1)

end A140373

/-! ## A140373.P3569927340644079203

`∩[A004139(n+1), A269100(n)]`
-/

namespace A140373.P3569927340644079203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140373.P3569927340644079203

namespace A140373

/-- `∩[A004139(n+1), A269100(n)]` -/
def P3569927340644079203.Spec : Prop :=
  ∀ n, (P3569927340644079203.a n : ℤ) = A140373 (n + 1)

end A140373

/-! ## A140373.P12140084259624815599

`∩[A006005(n+1), A269100(n)]`
-/

namespace A140373.P12140084259624815599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140373.P12140084259624815599

namespace A140373

/-- `∩[A006005(n+1), A269100(n)]` -/
def P12140084259624815599.Spec : Prop :=
  ∀ n, (P12140084259624815599.a n : ℤ) = A140373 (n + 1)

end A140373

/-! ## A140373.P10274221304530204502

`∩[A008578(n+1), A269100(n)]`
-/

namespace A140373.P10274221304530204502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140373.P10274221304530204502

namespace A140373

/-- `∩[A008578(n+1), A269100(n)]` -/
def P10274221304530204502.Spec : Prop :=
  ∀ n, (P10274221304530204502.a n : ℤ) = A140373 (n + 1)

end A140373

/-! ## A140373.P1827287396902396796

`∩[A033946(n+1), A269100(n)]`
-/

namespace A140373.P1827287396902396796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140373.P1827287396902396796

namespace A140373

/-- `∩[A033946(n+1), A269100(n)]` -/
def P1827287396902396796.Spec : Prop :=
  ∀ n, (P1827287396902396796.a n : ℤ) = A140373 (n + 1)

end A140373

/-!
# A140374: Primes of the form 26k + 15.

The programs for A140374, the canonical program `A140374.P8397756464974821000` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140374 has offset 1).

The definition of A140374 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A140374.anchor (n : ℕ) (hn : 1 ≤ n) : A140374 n = (Nat.nth (fun p => p.Prime ∧ p % 26 ∈ ({15} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A140.A140374`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140374.P8397756464974821000

`∪[A142514(n+1), A142526(n+1)]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A140374

/-- `∪[A142514(n+1), A142526(n+1)]` -/
def P8397756464974821000.Spec : Prop :=
  ∀ n, (P8397756464974821000.a n : ℤ) = A140374 (n + 1)

theorem P8397756464974821000.correct : P8397756464974821000.Spec := by
  intro n
  simp only [A140374, Nat.add_sub_cancel]

end A140374

/-! ## A140374.P5440451350960726864

`A141858(2+n)`
-/

namespace A140374.P5440451350960726864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141858 (2 + n)

end

end A140374.P5440451350960726864

namespace A140374

/-- `A141858(2+n)` -/
def P5440451350960726864.Spec : Prop :=
  ∀ n, P5440451350960726864.a n = A140374 (n + 1)

end A140374

/-! ## A140374.P13215191309249092769

`p?[13*n+15]`
-/

namespace A140374.P13215191309249092769
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13 * n + 15

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A140374.P13215191309249092769

namespace A140374

/-- `p?[13*n+15]` -/
def P13215191309249092769.Spec : Prop :=
  ∀ n, (P13215191309249092769.a n : ℤ) = A140374 (n + 1)

end A140374

/-! ## A140374.P17347964066904242096

`or(1, p?[a(n-1)+13])` with `a(0)=15`
-/

namespace A140374.P17347964066904242096
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [15] fun n f1 =>
  f1 (n - 1) + 13

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A140374.P17347964066904242096

namespace A140374

/-- `or(1, p?[a(n-1)+13])` -/
def P17347964066904242096.Spec : Prop :=
  ∀ n, (P17347964066904242096.a n : ℤ) = A140374 (n + 1)

end A140374

/-! ## A140374.P611629652332085442

`record[p?[a(n-2)+26]]` with `a(0)=41, a(1)=2`
-/

namespace A140374.P611629652332085442
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [41, 2] fun n f2 =>
  f2 (n - 2) + 26

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140374.P611629652332085442

namespace A140374

/-- `record[p?[a(n-2)+26]]` -/
def P611629652332085442.Spec : Prop :=
  ∀ n, (P611629652332085442.a n : ℤ) = A140374 (n + 1)

end A140374

/-! ## A140374.P10760469564442337723

`∩[A214889(n+1), A215168(n+2)]`
-/

namespace A140374.P10760469564442337723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214889 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215168 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140374.P10760469564442337723

namespace A140374

/-- `∩[A214889(n+1), A215168(n+2)]` -/
def P10760469564442337723.Spec : Prop :=
  ∀ n, (P10760469564442337723.a n : ℤ) = A140374 (n + 1)

end A140374

/-! ## A140374.P15394627862877339568

`∩[A214889(n+1), A215391(n+2)]`
-/

namespace A140374.P15394627862877339568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214889 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215391 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140374.P15394627862877339568

namespace A140374

/-- `∩[A214889(n+1), A215391(n+2)]` -/
def P15394627862877339568.Spec : Prop :=
  ∀ n, (P15394627862877339568.a n : ℤ) = A140374 (n + 1)

end A140374

/-! ## A140374.P9792894078410395623

`∩[A214889(n+1), A215207(n+2)]`
-/

namespace A140374.P9792894078410395623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214889 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215207 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140374.P9792894078410395623

namespace A140374

/-- `∩[A214889(n+1), A215207(n+2)]` -/
def P9792894078410395623.Spec : Prop :=
  ∀ n, (P9792894078410395623.a n : ℤ) = A140374 (n + 1)

end A140374

/-! ## A140374.P10994060539141550736

`∩[A214889(n+1), A215211(n+2)]`
-/

namespace A140374.P10994060539141550736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214889 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215211 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140374.P10994060539141550736

namespace A140374

/-- `∩[A214889(n+1), A215211(n+2)]` -/
def P10994060539141550736.Spec : Prop :=
  ∀ n, (P10994060539141550736.a n : ℤ) = A140374 (n + 1)

end A140374

/-! ## A140374.P3143639030066002975

`∩[A215135(n+2), A215168(n+2)]`
-/

namespace A140374.P3143639030066002975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215135 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215168 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140374.P3143639030066002975

namespace A140374

/-- `∩[A215135(n+2), A215168(n+2)]` -/
def P3143639030066002975.Spec : Prop :=
  ∀ n, (P3143639030066002975.a n : ℤ) = A140374 (n + 1)

end A140374

/-! ## A140374.P16246266539131582476

`∩[A215103(n+1), A215207(n+2)]`
-/

namespace A140374.P16246266539131582476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215103 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215207 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140374.P16246266539131582476

namespace A140374

/-- `∩[A215103(n+1), A215207(n+2)]` -/
def P16246266539131582476.Spec : Prop :=
  ∀ n, (P16246266539131582476.a n : ℤ) = A140374 (n + 1)

end A140374

/-! ## A140374.P2346725632236686246

`∩[A214889(n+1), A215215(n+2)]`
-/

namespace A140374.P2346725632236686246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214889 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215215 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140374.P2346725632236686246

namespace A140374

/-- `∩[A214889(n+1), A215215(n+2)]` -/
def P2346725632236686246.Spec : Prop :=
  ∀ n, (P2346725632236686246.a n : ℤ) = A140374 (n + 1)

end A140374

/-! ## A140374.P7457877024193433905

`∩[A214889(n+1), A215276(n+2)]`
-/

namespace A140374.P7457877024193433905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214889 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215276 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140374.P7457877024193433905

namespace A140374

/-- `∩[A214889(n+1), A215276(n+2)]` -/
def P7457877024193433905.Spec : Prop :=
  ∀ n, (P7457877024193433905.a n : ℤ) = A140374 (n + 1)

end A140374

/-! ## A140374.P3585354064096108523

`∩[A214889(n+1), A215428(n+2)]`
-/

namespace A140374.P3585354064096108523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214889 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215428 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140374.P3585354064096108523

namespace A140374

/-- `∩[A214889(n+1), A215428(n+2)]` -/
def P3585354064096108523.Spec : Prop :=
  ∀ n, (P3585354064096108523.a n : ℤ) = A140374 (n + 1)

end A140374

/-! ## A140374.P11205882176840561623

`∩[A214889(n+1), A215424(n+2)]`
-/

namespace A140374.P11205882176840561623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214889 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215424 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140374.P11205882176840561623

namespace A140374

/-- `∩[A214889(n+1), A215424(n+2)]` -/
def P11205882176840561623.Spec : Prop :=
  ∀ n, (P11205882176840561623.a n : ℤ) = A140374 (n + 1)

end A140374

/-! ## A140374.P2616589034374552357

`∩[A167119(n+1), A215391(n+2)]`
-/

namespace A140374.P2616589034374552357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167119 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215391 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140374.P2616589034374552357

namespace A140374

/-- `∩[A167119(n+1), A215391(n+2)]` -/
def P2616589034374552357.Spec : Prop :=
  ∀ n, (P2616589034374552357.a n : ℤ) = A140374 (n + 1)

end A140374

/-! ## A140374.P991186027284944050

`∩[A040127(n+1), A153080(n)]`
-/

namespace A140374.P991186027284944050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040127 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153080 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140374.P991186027284944050

namespace A140374

/-- `∩[A040127(n+1), A153080(n)]` -/
def P991186027284944050.Spec : Prop :=
  ∀ n, (P991186027284944050.a n : ℤ) = A140374 (n + 1)

end A140374

/-! ## A140374.P8011061640234440006

`∩[A190991(n+1)+1, A215135(n+2)]`
-/

namespace A140374.P8011061640234440006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190991 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215135 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140374.P8011061640234440006

namespace A140374

/-- `∩[A190991(n+1)+1, A215135(n+2)]` -/
def P8011061640234440006.Spec : Prop :=
  ∀ n, (P8011061640234440006.a n : ℤ) = A140374 (n + 1)

end A140374

/-! ## A140374.P2344160168428429918

`∩[A004139(n+1), A153080(n)]`
-/

namespace A140374.P2344160168428429918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153080 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140374.P2344160168428429918

namespace A140374

/-- `∩[A004139(n+1), A153080(n)]` -/
def P2344160168428429918.Spec : Prop :=
  ∀ n, (P2344160168428429918.a n : ℤ) = A140374 (n + 1)

end A140374

/-! ## A140374.P136004698373906379

`∩[A065091(n+1), A153080(n)]`
-/

namespace A140374.P136004698373906379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153080 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140374.P136004698373906379

namespace A140374

/-- `∩[A065091(n+1), A153080(n)]` -/
def P136004698373906379.Spec : Prop :=
  ∀ n, (P136004698373906379.a n : ℤ) = A140374 (n + 1)

end A140374

/-!
# A140375: Primes of the form 26n+23.

The programs for A140375, the canonical program `A140375.P5255106742283819564` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140375 has offset 1).

The definition of A140375 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A140375.anchor (n : ℕ) (hn : 1 ≤ n) : A140375 n = (Nat.nth (fun p => p.Prime ∧ p % 26 ∈ ({23} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A140.A140375`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140375.P5255106742283819564

`∪[A142165(n+1), A142173(n+1)]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A140375

/-- `∪[A142165(n+1), A142173(n+1)]` -/
def P5255106742283819564.Spec : Prop :=
  ∀ n, (P5255106742283819564.a n : ℤ) = A140375 (n + 1)

theorem P5255106742283819564.correct : P5255106742283819564.Spec := by
  intro n
  simp only [A140375, Nat.add_sub_cancel]

end A140375

/-! ## A140375.P392346730953062596

`∪[A142518(n+1), A142530(n+1)]`
-/

namespace A140375.P392346730953062596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142518 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142530 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A140375.P392346730953062596

namespace A140375

/-- `∪[A142518(n+1), A142530(n+1)]` -/
def P392346730953062596.Spec : Prop :=
  ∀ n, (P392346730953062596.a n : ℤ) = A140375 (n + 1)

end A140375

/-! ## A140375.P15011946213157330011

`or(1, p?[13*n-3])`
-/

namespace A140375.P15011946213157330011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (13 * n : ℤ) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A140375.P15011946213157330011

namespace A140375

/-- `or(1, p?[13*n-3])` -/
def P15011946213157330011.Spec : Prop :=
  ∀ n, P15011946213157330011.a n = A140375 (n + 1)

end A140375

/-! ## A140375.P14966842096678004048

`p?[a(n-1)+13]` with `a(0)=10`
-/

namespace A140375.P14966842096678004048
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [10] fun n f1 =>
  f1 (n - 1) + 13

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A140375.P14966842096678004048

namespace A140375

/-- `p?[a(n-1)+13]` -/
def P14966842096678004048.Spec : Prop :=
  ∀ n, (P14966842096678004048.a n : ℤ) = A140375 (n + 1)

end A140375

/-! ## A140375.P6015384739086829375

`p?[12*n-3+n]`
-/

namespace A140375.P6015384739086829375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (12 * n : ℤ) - 3 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A140375.P6015384739086829375

namespace A140375

/-- `p?[12*n-3+n]` -/
def P6015384739086829375.Spec : Prop :=
  ∀ n, P6015384739086829375.a n = A140375 (n + 1)

end A140375

/-! ## A140375.P3072337293153377135

`∑{d}[p?[13*n-3], #]-1`
-/

namespace A140375.P3072337293153377135
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (13 * n : ℤ) - 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n).natAbs, d : ℕ) : ℤ) - 1

end

end A140375.P3072337293153377135

namespace A140375

/-- `∑{d}[p?[13*n-3], #]-1` -/
def P3072337293153377135.Spec : Prop :=
  ∀ n, P3072337293153377135.a n = A140375 (n + 1)

end A140375

/-! ## A140375.P6224581959136080453

`∩[A049545(n+1), A269100(n)-1]`
-/

namespace A140375.P6224581959136080453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049545 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140375.P6224581959136080453

namespace A140375

/-- `∩[A049545(n+1), A269100(n)-1]` -/
def P6224581959136080453.Spec : Prop :=
  ∀ n, (P6224581959136080453.a n : ℤ) = A140375 (n + 1)

end A140375

/-! ## A140375.P1895359080461734289

`∩[A049545(n+1), A306285(n+1)+2]`
-/

namespace A140375.P1895359080461734289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049545 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306285 (n + 1) + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140375.P1895359080461734289

namespace A140375

/-- `∩[A049545(n+1), A306285(n+1)+2]` -/
def P1895359080461734289.Spec : Prop :=
  ∀ n, (P1895359080461734289.a n : ℤ) = A140375 (n + 1)

end A140375

/-! ## A140375.P15670661897284287928

`∩[A000040(n+1), A269100(n)-1]`
-/

namespace A140375.P15670661897284287928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140375.P15670661897284287928

namespace A140375

/-- `∩[A000040(n+1), A269100(n)-1]` -/
def P15670661897284287928.Spec : Prop :=
  ∀ n, (P15670661897284287928.a n : ℤ) = A140375 (n + 1)

end A140375

/-! ## A140375.P9069848071536483181

`∩[A004139(n+1), A269100(n)-1]`
-/

namespace A140375.P9069848071536483181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140375.P9069848071536483181

namespace A140375

/-- `∩[A004139(n+1), A269100(n)-1]` -/
def P9069848071536483181.Spec : Prop :=
  ∀ n, (P9069848071536483181.a n : ℤ) = A140375 (n + 1)

end A140375

/-! ## A140375.P6154345618542498409

`∩[A006005(n+1), A269100(n)-1]`
-/

namespace A140375.P6154345618542498409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140375.P6154345618542498409

namespace A140375

/-- `∩[A006005(n+1), A269100(n)-1]` -/
def P6154345618542498409.Spec : Prop :=
  ∀ n, (P6154345618542498409.a n : ℤ) = A140375 (n + 1)

end A140375

/-! ## A140375.P14357568525879721739

`∩[A008578(n+1), A269100(n)-1]`
-/

namespace A140375.P14357568525879721739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140375.P14357568525879721739

namespace A140375

/-- `∩[A008578(n+1), A269100(n)-1]` -/
def P14357568525879721739.Spec : Prop :=
  ∀ n, (P14357568525879721739.a n : ℤ) = A140375 (n + 1)

end A140375

/-! ## A140375.P3282264187155029990

`∩[A033946(n+1), A269100(n)-1]`
-/

namespace A140375.P3282264187155029990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140375.P3282264187155029990

namespace A140375

/-- `∩[A033946(n+1), A269100(n)-1]` -/
def P3282264187155029990.Spec : Prop :=
  ∀ n, (P3282264187155029990.a n : ℤ) = A140375 (n + 1)

end A140375

/-! ## A140375.P15480868284359792413

`∩[A045319(n+1), A269100(n)-1]`
-/

namespace A140375.P15480868284359792413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140375.P15480868284359792413

namespace A140375

/-- `∩[A045319(n+1), A269100(n)-1]` -/
def P15480868284359792413.Spec : Prop :=
  ∀ n, (P15480868284359792413.a n : ℤ) = A140375 (n + 1)

end A140375

/-! ## A140375.P7085826798782028824

`∩[A045344(n+1), A269100(n)-1]`
-/

namespace A140375.P7085826798782028824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140375.P7085826798782028824

namespace A140375

/-- `∩[A045344(n+1), A269100(n)-1]` -/
def P7085826798782028824.Spec : Prop :=
  ∀ n, (P7085826798782028824.a n : ℤ) = A140375 (n + 1)

end A140375

/-! ## A140375.P4979888402005185280

`∩[A067126(n+1), A269100(n)-1]`
-/

namespace A140375.P4979888402005185280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269100 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140375.P4979888402005185280

namespace A140375

/-- `∩[A067126(n+1), A269100(n)-1]` -/
def P4979888402005185280.Spec : Prop :=
  ∀ n, (P4979888402005185280.a n : ℤ) = A140375 (n + 1)

end A140375

/-! ## A140375.P3581582720947499460

`∩[A000040(n+1), A306285(n+1)+2]`
-/

namespace A140375.P3581582720947499460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306285 (n + 1) + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140375.P3581582720947499460

namespace A140375

/-- `∩[A000040(n+1), A306285(n+1)+2]` -/
def P3581582720947499460.Spec : Prop :=
  ∀ n, (P3581582720947499460.a n : ℤ) = A140375 (n + 1)

end A140375

/-! ## A140375.P7004363227727082567

`∩[A004139(n+1), A306285(n+1)+2]`
-/

namespace A140375.P7004363227727082567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306285 (n + 1) + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140375.P7004363227727082567

namespace A140375

/-- `∩[A004139(n+1), A306285(n+1)+2]` -/
def P7004363227727082567.Spec : Prop :=
  ∀ n, (P7004363227727082567.a n : ℤ) = A140375 (n + 1)

end A140375

/-! ## A140375.P1930371851138739771

`record[A006530(26*(n+1)-3)]`
-/

namespace A140375.P1930371851138739771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (26 * (n + 1) - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140375.P1930371851138739771

namespace A140375

/-- `record[A006530(26*(n+1)-3)]` -/
def P1930371851138739771.Spec : Prop :=
  ∀ n, P1930371851138739771.a n = A140375 (n + 1)

end A140375

/-! ## A140375.P3223421555519113632

`record[A020639(26*(n+1)-3)]`
-/

namespace A140375.P3223421555519113632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (26 * (n + 1) - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140375.P3223421555519113632

namespace A140375

/-- `record[A020639(26*(n+1)-3)]` -/
def P3223421555519113632.Spec : Prop :=
  ∀ n, P3223421555519113632.a n = A140375 (n + 1)

end A140375

/-!
# A140376: Nonprimes of the form 26n+1.

The programs for A140376, the canonical program `A140376.P14382105918377167922` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140376 has offset 1).

The definition of A140376 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3049 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140376.P14382105918377167922

`record[A171435(A190991(2*n))]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A140376

/-- `record[A171435(A190991(2*n))]` -/
def P14382105918377167922.Spec : Prop :=
  ∀ n, P14382105918377167922.a n = A140376 (n + 1)

theorem P14382105918377167922.correct : P14382105918377167922.Spec := by
  intro n
  simp only [A140376, Nat.add_sub_cancel]

end A140376

/-! ## A140376.P278601564767634484

`record[A171435(A008595(2*n)+1)]`
-/

namespace A140376.P278601564767634484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (A008595 (2 * n) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140376.P278601564767634484

namespace A140376

/-- `record[A171435(A008595(2*n)+1)]` -/
def P278601564767634484.Spec : Prop :=
  ∀ n, P278601564767634484.a n = A140376 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P278601564767634484.correct : P278601564767634484.Spec := by
  intro n
  simp only [A140376, Nat.add_sub_cancel, A140376.P278601564767634484.f1, A140376.P278601564767634484.a, A140376.P14382105918377167922.f1, A140376.P14382105918377167922.a, A008595, A008595.P16021929412859907016.a, A171435, A171435.P10205191891954420849.f1, A171435.P10205191891954420849.a, A190991, A190991.P11410187498899268460.a, A000265, A000265.P16482698636471710744.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A140376

/-! ## A140376.P10427688778394972571

`record[A171435(A139608(n)-A020742(n))]`
-/

namespace A140376.P10427688778394972571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (A139608 n - A020742 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140376.P10427688778394972571

namespace A140376

/-- `record[A171435(A139608(n)-A020742(n))]` -/
def P10427688778394972571.Spec : Prop :=
  ∀ n, P10427688778394972571.a n = A140376 (n + 1)

end A140376

/-! ## A140376.P10780057185736098858

`filter[2*(12*n+n)+1, A005171(#)]`
-/

namespace A140376.P10780057185736098858
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (12 * n + n) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j) = 1) n)

end

end A140376.P10780057185736098858

namespace A140376

/-- `filter[2*(12*n+n)+1, A005171(#)]` -/
def P10780057185736098858.Spec : Prop :=
  ∀ n, (P10780057185736098858.a n : ℤ) = A140376 (n + 1)

end A140376

/-! ## A140376.P9498149423039910241

`filter[A190991(2*n), A292438(#)]`
-/

namespace A140376.P9498149423039910241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190991 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A140376.P9498149423039910241

namespace A140376

/-- `filter[A190991(2*n), A292438(#)]` -/
def P9498149423039910241.Spec : Prop :=
  ∀ n, P9498149423039910241.a n = A140376 (n + 1)

end A140376

/-! ## A140376.P17452371422611835008

`∩[A014076(n+1), A190991(n)]`
-/

namespace A140376.P17452371422611835008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190991 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140376.P17452371422611835008

namespace A140376

/-- `∩[A014076(n+1), A190991(n)]` -/
def P17452371422611835008.Spec : Prop :=
  ∀ n, (P17452371422611835008.a n : ℤ) = A140376 (n + 1)

end A140376

/-! ## A140376.P540385524125111355

`∩[A014076(n+1), A131877(n)-n]`
-/

namespace A140376.P540385524125111355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131877 n - (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140376.P540385524125111355

namespace A140376

/-- `∩[A014076(n+1), A131877(n)-n]` -/
def P540385524125111355.Spec : Prop :=
  ∀ n, (P540385524125111355.a n : ℤ) = A140376 (n + 1)

end A140376

/-! ## A140376.P8444657734137065693

`record[A171435(A005408(A008595(n)))]`
-/

namespace A140376.P8444657734137065693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (A005408 (A008595 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140376.P8444657734137065693

namespace A140376

/-- `record[A171435(A005408(A008595(n)))]` -/
def P8444657734137065693.Spec : Prop :=
  ∀ n, P8444657734137065693.a n = A140376 (n + 1)

end A140376

/-! ## A140376.P8794362737497320464

`record[A191558(A093178(A190991(n)))]`
-/

namespace A140376.P8794362737497320464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191558 (A093178 (A190991 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140376.P8794362737497320464

namespace A140376

/-- `record[A191558(A093178(A190991(n)))]` -/
def P8794362737497320464.Spec : Prop :=
  ∀ n, P8794362737497320464.a n = A140376 (n + 1)

end A140376

/-! ## A140376.P929704286283071843

`record[A191558(A112653(A266662(n)))]`
-/

namespace A140376.P929704286283071843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191558 (A112653 (A266662 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140376.P929704286283071843

namespace A140376

/-- `record[A191558(A112653(A266662(n)))]` -/
def P929704286283071843.Spec : Prop :=
  ∀ n, P929704286283071843.a n = A140376 (n + 1)

end A140376

/-! ## A140376.P15327929593390168018

`record[A191558(A139608(n)-A020742(n))]`
-/

namespace A140376.P15327929593390168018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191558 (A139608 n - A020742 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140376.P15327929593390168018

namespace A140376

/-- `record[A191558(A139608(n)-A020742(n))]` -/
def P15327929593390168018.Spec : Prop :=
  ∀ n, P15327929593390168018.a n = A140376 (n + 1)

end A140376

/-! ## A140376.P5743464409983810019

`record[A191558(A112653(2*n+1)+A112653(2*n))]`
-/

namespace A140376.P5743464409983810019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191558 (A112653 (2 * n + 1) + A112653 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140376.P5743464409983810019

namespace A140376

/-- `record[A191558(A112653(2*n+1)+A112653(2*n))]` -/
def P5743464409983810019.Spec : Prop :=
  ∀ n, P5743464409983810019.a n = A140376 (n + 1)

end A140376

/-!
# A140377: Composites of the form 26k + 3.

The programs for A140377, the canonical program `A140377.P3161253007430627546` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140377 has offset 1).

The definition of A140377 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1976 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140377.P3161253007430627546

`filter[26+a(n-1), A202238(#)]` with `a(0)=3`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A140377

/-- `filter[26+a(n-1), A202238(#)]` -/
def P3161253007430627546.Spec : Prop :=
  ∀ n, (P3161253007430627546.a n : ℤ) = A140377 (n + 1)

theorem P3161253007430627546.correct : P3161253007430627546.Spec := by
  intro n
  simp only [A140377, Nat.add_sub_cancel]

end A140377

/-! ## A140377.P8679194704057854348

`∩[A014076(n+1), A127547(n)-1]`
-/

namespace A140377.P8679194704057854348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127547 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140377.P8679194704057854348

namespace A140377

/-- `∩[A014076(n+1), A127547(n)-1]` -/
def P8679194704057854348.Spec : Prop :=
  ∀ n, (P8679194704057854348.a n : ℤ) = A140377 (n + 1)

end A140377

/-! ## A140377.P72909929296489467

`∩[A071904(n+1), A127547(n)-1]`
-/

namespace A140377.P72909929296489467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071904 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127547 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140377.P72909929296489467

namespace A140377

/-- `∩[A071904(n+1), A127547(n)-1]` -/
def P72909929296489467.Spec : Prop :=
  ∀ n, (P72909929296489467.a n : ℤ) = A140377 (n + 1)

end A140377

/-! ## A140377.P5231483060022349436

`∩[A014076(n+1), A190991(n)+2]`
-/

namespace A140377.P5231483060022349436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190991 n + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140377.P5231483060022349436

namespace A140377

/-- `∩[A014076(n+1), A190991(n)+2]` -/
def P5231483060022349436.Spec : Prop :=
  ∀ n, (P5231483060022349436.a n : ℤ) = A140377 (n + 1)

end A140377

/-! ## A140377.P11908104649591106916

`∩[A014076(n+1), A154609(n)-2]`
-/

namespace A140377.P11908104649591106916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154609 n - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140377.P11908104649591106916

namespace A140377

/-- `∩[A014076(n+1), A154609(n)-2]` -/
def P11908104649591106916.Spec : Prop :=
  ∀ n, (P11908104649591106916.a n : ℤ) = A140377 (n + 1)

end A140377

/-! ## A140377.P16735605667133818779

`∩[A071904(n+1), A154609(n)-2]`
-/

namespace A140377.P16735605667133818779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071904 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154609 n - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140377.P16735605667133818779

namespace A140377

/-- `∩[A071904(n+1), A154609(n)-2]` -/
def P16735605667133818779.Spec : Prop :=
  ∀ n, (P16735605667133818779.a n : ℤ) = A140377 (n + 1)

end A140377

/-! ## A140377.P8648918498620564840

`∩[A186113(n)-3, A014076(n+2)]`
-/

namespace A140377.P8648918498620564840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186113 n - 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140377.P8648918498620564840

namespace A140377

/-- `∩[A186113(n)-3, A014076(n+2)]` -/
def P8648918498620564840.Spec : Prop :=
  ∀ n, (P8648918498620564840.a n : ℤ) = A140377 (n + 1)

end A140377

/-! ## A140377.P12893445514322240393

`∩[A186113(n)-3, A071904(n+2)]`
-/

namespace A140377.P12893445514322240393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186113 n - 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071904 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140377.P12893445514322240393

namespace A140377

/-- `∩[A186113(n)-3, A071904(n+2)]` -/
def P12893445514322240393.Spec : Prop :=
  ∀ n, (P12893445514322240393.a n : ℤ) = A140377 (n + 1)

end A140377

/-! ## A140377.P12141739799873920088

`∩[A014076(n+1), A306285(n+1)-1]`
-/

namespace A140377.P12141739799873920088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306285 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140377.P12141739799873920088

namespace A140377

/-- `∩[A014076(n+1), A306285(n+1)-1]` -/
def P12141739799873920088.Spec : Prop :=
  ∀ n, (P12141739799873920088.a n : ℤ) = A140377 (n + 1)

end A140377

/-! ## A140377.P12864597781934936089

`∩[A071904(n+1), A306285(n+1)-1]`
-/

namespace A140377.P12864597781934936089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071904 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306285 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140377.P12864597781934936089

namespace A140377

/-- `∩[A071904(n+1), A306285(n+1)-1]` -/
def P12864597781934936089.Spec : Prop :=
  ∀ n, (P12864597781934936089.a n : ℤ) = A140377 (n + 1)

end A140377

/-! ## A140377.P9675676963454348278

`∩[A014076(n+1), A131877(n)+2-n]`
-/

namespace A140377.P9675676963454348278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131877 n + (2 - (n : ℤ))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140377.P9675676963454348278

namespace A140377

/-- `∩[A014076(n+1), A131877(n)+2-n]` -/
def P9675676963454348278.Spec : Prop :=
  ∀ n, (P9675676963454348278.a n : ℤ) = A140377 (n + 1)

end A140377

/-! ## A140377.P7549721719050519267

`∩[A017017(2*n)-n, A014076(n+2)]`
-/

namespace A140377.P7549721719050519267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017017 (2 * n) - (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140377.P7549721719050519267

namespace A140377

/-- `∩[A017017(2*n)-n, A014076(n+2)]` -/
def P7549721719050519267.Spec : Prop :=
  ∀ n, (P7549721719050519267.a n : ℤ) = A140377 (n + 1)

end A140377

/-! ## A140377.P8489474343837480789

`∩[A017017(2*n)-n, A071904(n+2)]`
-/

namespace A140377.P8489474343837480789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017017 (2 * n) - (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071904 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140377.P8489474343837480789

namespace A140377

/-- `∩[A017017(2*n)-n, A071904(n+2)]` -/
def P8489474343837480789.Spec : Prop :=
  ∀ n, (P8489474343837480789.a n : ℤ) = A140377 (n + 1)

end A140377

/-! ## A140377.P5154247190800847222

`∩[A127547(2*n)-1, A270574(n+2)]`
-/

namespace A140377.P5154247190800847222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127547 (2 * n) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270574 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140377.P5154247190800847222

namespace A140377

/-- `∩[A127547(2*n)-1, A270574(n+2)]` -/
def P5154247190800847222.Spec : Prop :=
  ∀ n, (P5154247190800847222.a n : ℤ) = A140377 (n + 1)

end A140377

/-! ## A140377.P12515867294987730520

`∩[A306285(2*n+1)-1, A270574(n+2)]`
-/

namespace A140377.P12515867294987730520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306285 (2 * n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270574 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140377.P12515867294987730520

namespace A140377

/-- `∩[A306285(2*n+1)-1, A270574(n+2)]` -/
def P12515867294987730520.Spec : Prop :=
  ∀ n, (P12515867294987730520.a n : ℤ) = A140377 (n + 1)

end A140377

/-!
# A140378: Lengths of runs of consecutive primes and nonprimes in A007775.

The programs for A140378, the canonical program `A140378.P10701093916109382421` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140378 has offset 1).

The definition of A140378 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140378.P10701093916109382421

`runs[A010051(A007775(1+n))]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A140378

/-- `runs[A010051(A007775(1+n))]` -/
def P10701093916109382421.Spec : Prop :=
  ∀ n, (P10701093916109382421.a n : ℤ) = A140378 (n + 1)

theorem P10701093916109382421.correct : P10701093916109382421.Spec := by
  intro n
  simp only [A140378, Nat.add_sub_cancel]

end A140378

/-! ## A140378.P14949325942670889149

`runs[A001222(A007775(n+1)²)]`
-/

namespace A140378.P14949325942670889149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A007775 (n + 1) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A140378.P14949325942670889149

namespace A140378

/-- `runs[A001222(A007775(n+1)²)]` -/
def P14949325942670889149.Spec : Prop :=
  ∀ n, (P14949325942670889149.a n : ℤ) = A140378 (n + 1)

end A140378

/-!
# A140379: Nonprimes of the form 14k+1.

The programs for A140379, the canonical program `A140379.P7196169135484527645` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140379 has offset 1).

The definition of A140379 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5550 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140379.P7196169135484527645

`record[A171435(1+2*7*n)]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A140379

/-- `record[A171435(1+2*7*n)]` -/
def P7196169135484527645.Spec : Prop :=
  ∀ n, P7196169135484527645.a n = A140379 (n + 1)

theorem P7196169135484527645.correct : P7196169135484527645.Spec := by
  intro n
  simp only [A140379, Nat.add_sub_cancel]

end A140379

/-! ## A140379.P1921072040449730044

`record[A171435(A016993(n))²/A016993(n)]`
-/

namespace A140379.P1921072040449730044
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A171435 (A016993 n).toNat ^ 2 : ℚ) / (A016993 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140379.P1921072040449730044

namespace A140379

/-- `record[A171435(A016993(n))²/A016993(n)]` -/
def P1921072040449730044.Spec : Prop :=
  ∀ n, P1921072040449730044.a n = (A140379 (n + 1) : ℚ)

end A140379

/-! ## A140379.P810184705966176851

`filter[1+14*n, A005171(#)]`
-/

namespace A140379.P810184705966176851
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 14 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j) = 1) n)

end

end A140379.P810184705966176851

namespace A140379

/-- `filter[1+14*n, A005171(#)]` -/
def P810184705966176851.Spec : Prop :=
  ∀ n, (P810184705966176851.a n : ℤ) = A140379 (n + 1)

end A140379

/-! ## A140379.P9600054346596571459

`filter[2*7*n+1, A292438(#)]`
-/

namespace A140379.P9600054346596571459
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (7 * n) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j) = 1) n)

end

end A140379.P9600054346596571459

namespace A140379

/-- `filter[2*7*n+1, A292438(#)]` -/
def P9600054346596571459.Spec : Prop :=
  ∀ n, (P9600054346596571459.a n : ℤ) = A140379 (n + 1)

end A140379

/-! ## A140379.P11291809995627792572

`∩[A014076(n+1), A016993(n)]`
-/

namespace A140379.P11291809995627792572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016993 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140379.P11291809995627792572

namespace A140379

/-- `∩[A014076(n+1), A016993(n)]` -/
def P11291809995627792572.Spec : Prop :=
  ∀ n, (P11291809995627792572.a n : ℤ) = A140379 (n + 1)

end A140379

/-! ## A140379.P1841429244393291905

`∩[A014076(n+1), A131877(n)]`
-/

namespace A140379.P1841429244393291905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131877 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140379.P1841429244393291905

namespace A140379

/-- `∩[A014076(n+1), A131877(n)]` -/
def P1841429244393291905.Spec : Prop :=
  ∀ n, (P1841429244393291905.a n : ℤ) = A140379 (n + 1)

end A140379

/-! ## A140379.P16016628792605824495

`∩[A014076(n+1), A026474(n+1)]`
-/

namespace A140379.P16016628792605824495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026474 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140379.P16016628792605824495

namespace A140379

/-- `∩[A014076(n+1), A026474(n+1)]` -/
def P16016628792605824495.Spec : Prop :=
  ∀ n, (P16016628792605824495.a n : ℤ) = A140379 (n + 1)

end A140379

/-! ## A140379.P9995043326789992749

`∩[A014076(n+1), A017005(n)-1]`
-/

namespace A140379.P9995043326789992749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017005 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140379.P9995043326789992749

namespace A140379

/-- `∩[A014076(n+1), A017005(n)-1]` -/
def P9995043326789992749.Spec : Prop :=
  ∀ n, (P9995043326789992749.a n : ℤ) = A140379 (n + 1)

end A140379

/-! ## A140379.P16573671221895770180

`∩[A014076(n+1), A017017(n)-2]`
-/

namespace A140379.P16573671221895770180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017017 n - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140379.P16573671221895770180

namespace A140379

/-- `∩[A014076(n+1), A017017(n)-2]` -/
def P16573671221895770180.Spec : Prop :=
  ∀ n, (P16573671221895770180.a n : ℤ) = A140379 (n + 1)

end A140379

/-! ## A140379.P13631785344598056362

`∩[A014076(n+1), A016921(n)+n]`
-/

namespace A140379.P13631785344598056362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016921 n + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140379.P13631785344598056362

namespace A140379

/-- `∩[A014076(n+1), A016921(n)+n]` -/
def P13631785344598056362.Spec : Prop :=
  ∀ n, (P13631785344598056362.a n : ℤ) = A140379 (n + 1)

end A140379

/-! ## A140379.P12749779698976384601

`∩[A014076(n+1), A190991(n)+n]`
-/

namespace A140379.P12749779698976384601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190991 n + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140379.P12749779698976384601

namespace A140379

/-- `∩[A014076(n+1), A190991(n)+n]` -/
def P12749779698976384601.Spec : Prop :=
  ∀ n, (P12749779698976384601.a n : ℤ) = A140379 (n + 1)

end A140379

/-! ## A140379.P15724737255412127590

`∩[A014076(n+1), A308196(n)+n]`
-/

namespace A140379.P15724737255412127590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308196 n + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140379.P15724737255412127590

namespace A140379

/-- `∩[A014076(n+1), A308196(n)+n]` -/
def P15724737255412127590.Spec : Prop :=
  ∀ n, (P15724737255412127590.a n : ℤ) = A140379 (n + 1)

end A140379

/-! ## A140379.P6245731528070753381

`∩[A264828(n+1), A131877(n)]`
-/

namespace A140379.P6245731528070753381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264828 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131877 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140379.P6245731528070753381

namespace A140379

/-- `∩[A264828(n+1), A131877(n)]` -/
def P6245731528070753381.Spec : Prop :=
  ∀ n, (P6245731528070753381.a n : ℤ) = A140379 (n + 1)

end A140379

/-! ## A140379.P4187969022409414935

`∩[A018252(n+1), A131877(n)]`
-/

namespace A140379.P4187969022409414935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131877 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140379.P4187969022409414935

namespace A140379

/-- `∩[A018252(n+1), A131877(n)]` -/
def P4187969022409414935.Spec : Prop :=
  ∀ n, (P4187969022409414935.a n : ℤ) = A140379 (n + 1)

end A140379

/-! ## A140379.P14232393351349940209

`∩[A131877(n), A141468(n+1)]`
-/

namespace A140379.P14232393351349940209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131877 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140379.P14232393351349940209

namespace A140379

/-- `∩[A131877(n), A141468(n+1)]` -/
def P14232393351349940209.Spec : Prop :=
  ∀ n, (P14232393351349940209.a n : ℤ) = A140379 (n + 1)

end A140379

/-! ## A140379.P9882185772879366186

`∩[A131877(n), A325037(n+1)]`
-/

namespace A140379.P9882185772879366186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131877 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325037 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140379.P9882185772879366186

namespace A140379

/-- `∩[A131877(n), A325037(n+1)]` -/
def P9882185772879366186.Spec : Prop :=
  ∀ n, (P9882185772879366186.a n : ℤ) = A140379 (n + 1)

end A140379

/-! ## A140379.P1381541476267924835

`∩[A131877(n), A347202(n+1)]`
-/

namespace A140379.P1381541476267924835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131877 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347202 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140379.P1381541476267924835

namespace A140379

/-- `∩[A131877(n), A347202(n+1)]` -/
def P1381541476267924835.Spec : Prop :=
  ∀ n, (P1381541476267924835.a n : ℤ) = A140379 (n + 1)

end A140379

/-! ## A140379.P1533789739726068496

`∩[A131877(n), A164276(n+1)]`
-/

namespace A140379.P1533789739726068496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131877 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164276 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140379.P1533789739726068496

namespace A140379

/-- `∩[A131877(n), A164276(n+1)]` -/
def P1533789739726068496.Spec : Prop :=
  ∀ n, (P1533789739726068496.a n : ℤ) = A140379 (n + 1)

end A140379

/-! ## A140379.P11166418664346593870

`∩[A056653(n+1), A131877(n)]`
-/

namespace A140379.P11166418664346593870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056653 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131877 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140379.P11166418664346593870

namespace A140379

/-- `∩[A056653(n+1), A131877(n)]` -/
def P11166418664346593870.Spec : Prop :=
  ∀ n, (P11166418664346593870.a n : ℤ) = A140379 (n + 1)

end A140379

/-! ## A140379.P6902562146319352231

`∩[A065090(n+1), A131877(n)]`
-/

namespace A140379.P6902562146319352231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131877 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140379.P6902562146319352231

namespace A140379

/-- `∩[A065090(n+1), A131877(n)]` -/
def P6902562146319352231.Spec : Prop :=
  ∀ n, (P6902562146319352231.a n : ℤ) = A140379 (n + 1)

end A140379

/-!
# A140380: Composites of the form 14k + 3.

The programs for A140380, the canonical program `A140380.P9925212392103667500` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140380 has offset 1).

The definition of A140380 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5530 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140380.P9925212392103667500

`record[A171435(7*n+45)]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A140380

/-- `record[A171435(7*n+45)]` -/
def P9925212392103667500.Spec : Prop :=
  ∀ n, P9925212392103667500.a n = A140380 (n + 1)

theorem P9925212392103667500.correct : P9925212392103667500.Spec := by
  intro n
  simp only [A140380, Nat.add_sub_cancel]

end A140380

/-! ## A140380.P13177921269144163864

`A017017(2*A153307(1+n))`
-/

namespace A140380.P13177921269144163864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017017 (2 * A153307 (1 + n)).toNat

end

end A140380.P13177921269144163864

namespace A140380

/-- `A017017(2*A153307(1+n))` -/
def P13177921269144163864.Spec : Prop :=
  ∀ n, P13177921269144163864.a n = A140380 (n + 1)

end A140380

/-! ## A140380.P491034589017488048

`A017005(2*A153307(n+1))+1`
-/

namespace A140380.P491034589017488048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017005 (2 * A153307 (n + 1)).toNat + 1

end

end A140380.P491034589017488048

namespace A140380

/-- `A017005(2*A153307(n+1))+1` -/
def P491034589017488048.Spec : Prop :=
  ∀ n, P491034589017488048.a n = A140380 (n + 1)

end A140380

/-! ## A140380.P3934118672561576394

`A008589(2*A153307(n+1))+3`
-/

namespace A140380.P3934118672561576394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008589 (2 * A153307 (n + 1)).toNat + 3

end

end A140380.P3934118672561576394

namespace A140380

/-- `A008589(2*A153307(n+1))+3` -/
def P3934118672561576394.Spec : Prop :=
  ∀ n, P3934118672561576394.a n = A140380 (n + 1)

end A140380

/-! ## A140380.P3982285529234797631

`A017041(2*A153307(n+1))-2`
-/

namespace A140380.P3982285529234797631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017041 (2 * A153307 (n + 1)).toNat - 2

end

end A140380.P3982285529234797631

namespace A140380

/-- `A017041(2*A153307(n+1))-2` -/
def P3982285529234797631.Spec : Prop :=
  ∀ n, P3982285529234797631.a n = A140380 (n + 1)

end A140380

/-! ## A140380.P2694171642089743520

`filter[3+14*n, A005171(#)]`
-/

namespace A140380.P2694171642089743520
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + 14 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j) = 1) n)

end

end A140380.P2694171642089743520

namespace A140380

/-- `filter[3+14*n, A005171(#)]` -/
def P2694171642089743520.Spec : Prop :=
  ∀ n, (P2694171642089743520.a n : ℤ) = A140380 (n + 1)

end A140380

/-! ## A140380.P11935359051544872741

`filter[a(n-1)+14, A107393(#)]` with `a(0)=3`
-/

namespace A140380.P11935359051544872741
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) + 14

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A107393 (f1 j) = 1) n)

end

end A140380.P11935359051544872741

namespace A140380

/-- `filter[a(n-1)+14, A107393(#)]` -/
def P11935359051544872741.Spec : Prop :=
  ∀ n, (P11935359051544872741.a n : ℤ) = A140380 (n + 1)

end A140380

/-! ## A140380.P9182594206711840022

`filter[(2*n+1)*7+10, A066247(#)]`
-/

namespace A140380.P9182594206711840022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * 7 + 10

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j) = 1) n)

end

end A140380.P9182594206711840022

namespace A140380

/-- `filter[(2*n+1)*7+10, A066247(#)]` -/
def P9182594206711840022.Spec : Prop :=
  ∀ n, (P9182594206711840022.a n : ℤ) = A140380 (n + 1)

end A140380

/-! ## A140380.P17003752938445707068

`filter[A017017(2*n), A202238(#)]`
-/

namespace A140380.P17003752938445707068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017017 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A140380.P17003752938445707068

namespace A140380

/-- `filter[A017017(2*n), A202238(#)]` -/
def P17003752938445707068.Spec : Prop :=
  ∀ n, P17003752938445707068.a n = A140380 (n + 1)

end A140380

/-! ## A140380.P9931867005032396332

`filter[A017017(2*n), A292438(#)]`
-/

namespace A140380.P9931867005032396332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017017 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A140380.P9931867005032396332

namespace A140380

/-- `filter[A017017(2*n), A292438(#)]` -/
def P9931867005032396332.Spec : Prop :=
  ∀ n, P9931867005032396332.a n = A140380 (n + 1)

end A140380

/-! ## A140380.P1533951826820996956

`filter[A017017(2*n), A323162(#)]`
-/

namespace A140380.P1533951826820996956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017017 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323162 (f1 j).toNat = 1) n)

end

end A140380.P1533951826820996956

namespace A140380

/-- `filter[A017017(2*n), A323162(#)]` -/
def P1533951826820996956.Spec : Prop :=
  ∀ n, P1533951826820996956.a n = A140380 (n + 1)

end A140380

/-! ## A140380.P15669909649098132605

`filter[A063237(2*n+1), A202238(#)]`
-/

namespace A140380.P15669909649098132605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063237 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A140380.P15669909649098132605

namespace A140380

/-- `filter[A063237(2*n+1), A202238(#)]` -/
def P15669909649098132605.Spec : Prop :=
  ∀ n, P15669909649098132605.a n = A140380 (n + 1)

end A140380

/-! ## A140380.P13789824456758099191

`filter[A113803(2*n+1), A202238(#)]`
-/

namespace A140380.P13789824456758099191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113803 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A140380.P13789824456758099191

namespace A140380

/-- `filter[A113803(2*n+1), A202238(#)]` -/
def P13789824456758099191.Spec : Prop :=
  ∀ n, P13789824456758099191.a n = A140380 (n + 1)

end A140380

/-! ## A140380.P14731378886686894676

`filter[A063237(2*n+1), A292438(#)]`
-/

namespace A140380.P14731378886686894676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063237 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A140380.P14731378886686894676

namespace A140380

/-- `filter[A063237(2*n+1), A292438(#)]` -/
def P14731378886686894676.Spec : Prop :=
  ∀ n, P14731378886686894676.a n = A140380 (n + 1)

end A140380

/-! ## A140380.P6902317674023599990

`filter[A063237(2*n+1), A323162(#)]`
-/

namespace A140380.P6902317674023599990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063237 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323162 (f1 j).toNat = 1) n)

end

end A140380.P6902317674023599990

namespace A140380

/-- `filter[A063237(2*n+1), A323162(#)]` -/
def P6902317674023599990.Spec : Prop :=
  ∀ n, P6902317674023599990.a n = A140380 (n + 1)

end A140380

/-! ## A140380.P15848971727251214865

`filter[A113803(2*n+1), A292438(#)]`
-/

namespace A140380.P15848971727251214865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113803 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A140380.P15848971727251214865

namespace A140380

/-- `filter[A113803(2*n+1), A292438(#)]` -/
def P15848971727251214865.Spec : Prop :=
  ∀ n, P15848971727251214865.a n = A140380 (n + 1)

end A140380

/-! ## A140380.P1983022444245233213

`filter[A113803(2*n+1), A323162(#)]`
-/

namespace A140380.P1983022444245233213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113803 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323162 (f1 j).toNat = 1) n)

end

end A140380.P1983022444245233213

namespace A140380

/-- `filter[A113803(2*n+1), A323162(#)]` -/
def P1983022444245233213.Spec : Prop :=
  ∀ n, P1983022444245233213.a n = A140380 (n + 1)

end A140380

/-! ## A140380.P1681083460668116083

`∩[A017017(n), A374476(n+1)]`
-/

namespace A140380.P1681083460668116083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017017 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374476 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140380.P1681083460668116083

namespace A140380

/-- `∩[A017017(n), A374476(n+1)]` -/
def P1681083460668116083.Spec : Prop :=
  ∀ n, (P1681083460668116083.a n : ℤ) = A140380 (n + 1)

end A140380

/-! ## A140380.P16433849985507971569

`∩[A017017(n), A082686(n+1)]`
-/

namespace A140380.P16433849985507971569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017017 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140380.P16433849985507971569

namespace A140380

/-- `∩[A017017(n), A082686(n+1)]` -/
def P16433849985507971569.Spec : Prop :=
  ∀ n, (P16433849985507971569.a n : ℤ) = A140380 (n + 1)

end A140380

/-! ## A140380.P10046393515070063046

`∩[A017017(n), A226025(n+1)]`
-/

namespace A140380.P10046393515070063046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017017 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226025 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140380.P10046393515070063046

namespace A140380

/-- `∩[A017017(n), A226025(n+1)]` -/
def P10046393515070063046.Spec : Prop :=
  ∀ n, (P10046393515070063046.a n : ℤ) = A140380 (n + 1)

end A140380

/-!
# A140381: Composites of the form 14k + 9.

The programs for A140381, the canonical program `A140381.P691839873967529129` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140381 has offset 1).

The definition of A140381 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3844 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140381.P691839873967529129

`record[A171435(A017005(1+2*n))]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A140381

/-- `record[A171435(A017005(1+2*n))]` -/
def P691839873967529129.Spec : Prop :=
  ∀ n, P691839873967529129.a n = A140381 (n + 1)

theorem P691839873967529129.correct : P691839873967529129.Spec := by
  intro n
  simp only [A140381, Nat.add_sub_cancel]

end A140381

/-! ## A140381.P6697249677910903170

`record[A171435(A016993(2*n+1)+1)]`
-/

namespace A140381.P6697249677910903170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (A016993 (2 * n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140381.P6697249677910903170

namespace A140381

/-- `record[A171435(A016993(2*n+1)+1)]` -/
def P6697249677910903170.Spec : Prop :=
  ∀ n, P6697249677910903170.a n = A140381 (n + 1)

end A140381

/-! ## A140381.P8747575313565104057

`record[A171435(A017017(2*n+1)-1)]`
-/

namespace A140381.P8747575313565104057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (A017017 (2 * n + 1) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140381.P8747575313565104057

namespace A140381

/-- `record[A171435(A017017(2*n+1)-1)]` -/
def P8747575313565104057.Spec : Prop :=
  ∀ n, P8747575313565104057.a n = A140381 (n + 1)

end A140381

/-! ## A140381.P11507473102628065604

`record[A171435(A017029(2*n+1)-2)]`
-/

namespace A140381.P11507473102628065604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (A017029 (2 * n + 1) - 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140381.P11507473102628065604

namespace A140381

/-- `record[A171435(A017029(2*n+1)-2)]` -/
def P11507473102628065604.Spec : Prop :=
  ∀ n, P11507473102628065604.a n = A140381 (n + 1)

end A140381

/-! ## A140381.P8744876542423924066

`filter[7*(2*n+1)+2, A066247(#)]`
-/

namespace A140381.P8744876542423924066
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * (2 * n + 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j) = 1) n)

end

end A140381.P8744876542423924066

namespace A140381

/-- `filter[7*(2*n+1)+2, A066247(#)]` -/
def P8744876542423924066.Spec : Prop :=
  ∀ n, (P8744876542423924066.a n : ℤ) = A140381 (n + 1)

end A140381

/-! ## A140381.P16559275990421564566

`filter[A017005(2*n+1), A005171(#)]`
-/

namespace A140381.P16559275990421564566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017005 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A140381.P16559275990421564566

namespace A140381

/-- `filter[A017005(2*n+1), A005171(#)]` -/
def P16559275990421564566.Spec : Prop :=
  ∀ n, P16559275990421564566.a n = A140381 (n + 1)

end A140381

/-! ## A140381.P18119508064663867273

`filter[A026476(2*(n+1)), A005171(#)]`
-/

namespace A140381.P18119508064663867273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026476 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A140381.P18119508064663867273

namespace A140381

/-- `filter[A026476(2*(n+1)), A005171(#)]` -/
def P18119508064663867273.Spec : Prop :=
  ∀ n, P18119508064663867273.a n = A140381 (n + 1)

end A140381

/-! ## A140381.P2603963621454611060

`filter[A063094(2*(n+1)), A005171(#)]`
-/

namespace A140381.P2603963621454611060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063094 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A140381.P2603963621454611060

namespace A140381

/-- `filter[A063094(2*(n+1)), A005171(#)]` -/
def P2603963621454611060.Spec : Prop :=
  ∀ n, P2603963621454611060.a n = A140381 (n + 1)

end A140381

/-! ## A140381.P3015393768474747644

`filter[A113805(2*(n+1)), A005171(#)]`
-/

namespace A140381.P3015393768474747644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113805 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A140381.P3015393768474747644

namespace A140381

/-- `filter[A113805(2*(n+1)), A005171(#)]` -/
def P3015393768474747644.Spec : Prop :=
  ∀ n, P3015393768474747644.a n = A140381 (n + 1)

end A140381

/-! ## A140381.P17667208769224593018

`filter[A017005(2*n+1), A202238(#)]`
-/

namespace A140381.P17667208769224593018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017005 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A140381.P17667208769224593018

namespace A140381

/-- `filter[A017005(2*n+1), A202238(#)]` -/
def P17667208769224593018.Spec : Prop :=
  ∀ n, P17667208769224593018.a n = A140381 (n + 1)

end A140381

/-! ## A140381.P17891186934037879680

`filter[A026476(2*(n+1)), A202238(#)]`
-/

namespace A140381.P17891186934037879680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026476 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A140381.P17891186934037879680

namespace A140381

/-- `filter[A026476(2*(n+1)), A202238(#)]` -/
def P17891186934037879680.Spec : Prop :=
  ∀ n, P17891186934037879680.a n = A140381 (n + 1)

end A140381

/-! ## A140381.P4125953321243345715

`filter[A063094(2*(n+1)), A202238(#)]`
-/

namespace A140381.P4125953321243345715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063094 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A140381.P4125953321243345715

namespace A140381

/-- `filter[A063094(2*(n+1)), A202238(#)]` -/
def P4125953321243345715.Spec : Prop :=
  ∀ n, P4125953321243345715.a n = A140381 (n + 1)

end A140381

/-! ## A140381.P17775194511279868249

`filter[A017005(2*n+1), A292438(#)]`
-/

namespace A140381.P17775194511279868249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017005 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A140381.P17775194511279868249

namespace A140381

/-- `filter[A017005(2*n+1), A292438(#)]` -/
def P17775194511279868249.Spec : Prop :=
  ∀ n, P17775194511279868249.a n = A140381 (n + 1)

end A140381

/-! ## A140381.P7296087429588999072

`filter[A113805(2*(n+1)), A202238(#)]`
-/

namespace A140381.P7296087429588999072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113805 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A140381.P7296087429588999072

namespace A140381

/-- `filter[A113805(2*(n+1)), A202238(#)]` -/
def P7296087429588999072.Spec : Prop :=
  ∀ n, P7296087429588999072.a n = A140381 (n + 1)

end A140381

/-! ## A140381.P7912819921357004308

`filter[A026476(2*(n+1)), A292438(#)]`
-/

namespace A140381.P7912819921357004308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026476 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A140381.P7912819921357004308

namespace A140381

/-- `filter[A026476(2*(n+1)), A292438(#)]` -/
def P7912819921357004308.Spec : Prop :=
  ∀ n, P7912819921357004308.a n = A140381 (n + 1)

end A140381

/-! ## A140381.P11609436161053831470

`filter[A017005(2*n+1), A323162(#)]`
-/

namespace A140381.P11609436161053831470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017005 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323162 (f1 j).toNat = 1) n)

end

end A140381.P11609436161053831470

namespace A140381

/-- `filter[A017005(2*n+1), A323162(#)]` -/
def P11609436161053831470.Spec : Prop :=
  ∀ n, P11609436161053831470.a n = A140381 (n + 1)

end A140381

/-! ## A140381.P3056673716586669219

`filter[A026476(2*(n+1)), A323162(#)]`
-/

namespace A140381.P3056673716586669219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026476 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323162 (f1 j).toNat = 1) n)

end

end A140381.P3056673716586669219

namespace A140381

/-- `filter[A026476(2*(n+1)), A323162(#)]` -/
def P3056673716586669219.Spec : Prop :=
  ∀ n, P3056673716586669219.a n = A140381 (n + 1)

end A140381

/-! ## A140381.P3422603985787531115

`∩[A014076(n+1), A017005(n)]`
-/

namespace A140381.P3422603985787531115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017005 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140381.P3422603985787531115

namespace A140381

/-- `∩[A014076(n+1), A017005(n)]` -/
def P3422603985787531115.Spec : Prop :=
  ∀ n, (P3422603985787531115.a n : ℤ) = A140381 (n + 1)

end A140381

/-! ## A140381.P433358434918633786

`∩[A017005(n), A071904(n+1)]`
-/

namespace A140381.P433358434918633786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017005 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071904 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140381.P433358434918633786

namespace A140381

/-- `∩[A017005(n), A071904(n+1)]` -/
def P433358434918633786.Spec : Prop :=
  ∀ n, (P433358434918633786.a n : ℤ) = A140381 (n + 1)

end A140381

/-! ## A140381.P5296845460781855460

`∩[A026476(n+1), A071904(n+1)]`
-/

namespace A140381.P5296845460781855460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026476 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071904 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140381.P5296845460781855460

namespace A140381

/-- `∩[A026476(n+1), A071904(n+1)]` -/
def P5296845460781855460.Spec : Prop :=
  ∀ n, (P5296845460781855460.a n : ℤ) = A140381 (n + 1)

end A140381

/-!
# A140383: Prime triples of the form p, 2^p-1, 2^(2^p)+1 derived from a single prime p.

The programs for A140383, there is no canonical definition to state claims against.
-/

/-! ## A140383.P7973457524813904736

`A176994(lcm(2*n, a(n-1)))` with `a(0)=2`
-/

namespace A140383.P7973457524813904736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A176994 (Int.lcm (2 * n : ℤ) (a (n - 1)))

end

end A140383.P7973457524813904736

/-!
# A140388: Composites of the form (3*x*y-y-6)/(3*x+1), where x=composite and y=prime.

The programs for A140388, there is no canonical definition to state claims against.
-/

/-! ## A140388.P9838677745308707298

`A091300(eq[1, A233206(n+1)])`
-/

namespace A140388.P9838677745308707298
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233206 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091300 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A140388.P9838677745308707298

/-!
# A140390: Nonprimes of the form 21k+1.

The programs for A140390, the canonical program `A140390.P7340953508459173366` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140390 has offset 1).

The definition of A140390 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3975 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140390.P7340953508459173366

`filter[7*n+1, A373977(#)]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A140390

/-- `filter[7*n+1, A373977(#)]` -/
def P7340953508459173366.Spec : Prop :=
  ∀ n, (P7340953508459173366.a n : ℤ) = A140390 (n + 1)

theorem P7340953508459173366.correct : P7340953508459173366.Spec := by
  intro n
  simp only [A140390, Nat.add_sub_cancel]

end A140390

/-! ## A140390.P3901939677117216794

`filter[21*n+1, A005171(#)]`
-/

namespace A140390.P3901939677117216794
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  21 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j) = 1) n)

end

end A140390.P3901939677117216794

namespace A140390

/-- `filter[21*n+1, A005171(#)]` -/
def P3901939677117216794.Spec : Prop :=
  ∀ n, (P3901939677117216794.a n : ℤ) = A140390 (n + 1)

end A140390

/-! ## A140390.P418205247283474232

`filter[A215146(n), A292438(#)]`
-/

namespace A140390.P418205247283474232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215146 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A140390.P418205247283474232

namespace A140390

/-- `filter[A215146(n), A292438(#)]` -/
def P418205247283474232.Spec : Prop :=
  ∀ n, P418205247283474232.a n = A140390 (n + 1)

end A140390

/-! ## A140390.P9066992144937118586

`filter[A016993(3*n), A292438(#)]`
-/

namespace A140390.P9066992144937118586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016993 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A140390.P9066992144937118586

namespace A140390

/-- `filter[A016993(3*n), A292438(#)]` -/
def P9066992144937118586.Spec : Prop :=
  ∀ n, P9066992144937118586.a n = A140390 (n + 1)

end A140390

/-! ## A140390.P5613932628862952889

`∩[A016993(n), A291745(n+1)]`
-/

namespace A140390.P5613932628862952889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016993 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291745 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140390.P5613932628862952889

namespace A140390

/-- `∩[A016993(n), A291745(n+1)]` -/
def P5613932628862952889.Spec : Prop :=
  ∀ n, (P5613932628862952889.a n : ℤ) = A140390 (n + 1)

end A140390

/-! ## A140390.P2125240147700088483

`∩[A215146(n), A291745(n+1)]`
-/

namespace A140390.P2125240147700088483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215146 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291745 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140390.P2125240147700088483

namespace A140390

/-- `∩[A215146(n), A291745(n+1)]` -/
def P2125240147700088483.Spec : Prop :=
  ∀ n, (P2125240147700088483.a n : ℤ) = A140390 (n + 1)

end A140390

/-! ## A140390.P4883710878657899367

`∩[A018252(n+1), A215146(n)]`
-/

namespace A140390.P4883710878657899367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215146 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140390.P4883710878657899367

namespace A140390

/-- `∩[A018252(n+1), A215146(n)]` -/
def P4883710878657899367.Spec : Prop :=
  ∀ n, (P4883710878657899367.a n : ℤ) = A140390 (n + 1)

end A140390

/-! ## A140390.P13840803941078710983

`∩[A141468(n+1), A215146(n)]`
-/

namespace A140390.P13840803941078710983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215146 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140390.P13840803941078710983

namespace A140390

/-- `∩[A141468(n+1), A215146(n)]` -/
def P13840803941078710983.Spec : Prop :=
  ∀ n, (P13840803941078710983.a n : ℤ) = A140390 (n + 1)

end A140390

/-! ## A140390.P4082203342394016627

`∩[A171993(n+1), A215146(n)]`
-/

namespace A140390.P4082203342394016627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171993 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215146 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140390.P4082203342394016627

namespace A140390

/-- `∩[A171993(n+1), A215146(n)]` -/
def P4082203342394016627.Spec : Prop :=
  ∀ n, (P4082203342394016627.a n : ℤ) = A140390 (n + 1)

end A140390

/-! ## A140390.P15671428034827652934

`∩[A215146(n), A257586(n+1)]`
-/

namespace A140390.P15671428034827652934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215146 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257586 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140390.P15671428034827652934

namespace A140390

/-- `∩[A215146(n), A257586(n+1)]` -/
def P15671428034827652934.Spec : Prop :=
  ∀ n, (P15671428034827652934.a n : ℤ) = A140390 (n + 1)

end A140390

/-! ## A140390.P2459854448075096217

`∩[A164276(n+1), A215146(n)]`
-/

namespace A140390.P2459854448075096217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164276 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215146 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140390.P2459854448075096217

namespace A140390

/-- `∩[A164276(n+1), A215146(n)]` -/
def P2459854448075096217.Spec : Prop :=
  ∀ n, (P2459854448075096217.a n : ℤ) = A140390 (n + 1)

end A140390

/-! ## A140390.P16232825785738443959

`∩[A056653(n+1), A215146(n)]`
-/

namespace A140390.P16232825785738443959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056653 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215146 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140390.P16232825785738443959

namespace A140390

/-- `∩[A056653(n+1), A215146(n)]` -/
def P16232825785738443959.Spec : Prop :=
  ∀ n, (P16232825785738443959.a n : ℤ) = A140390 (n + 1)

end A140390

/-! ## A140390.P16041179526301652605

`∩[A065090(n+1), A215146(n)]`
-/

namespace A140390.P16041179526301652605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215146 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140390.P16041179526301652605

namespace A140390

/-- `∩[A065090(n+1), A215146(n)]` -/
def P16041179526301652605.Spec : Prop :=
  ∀ n, (P16041179526301652605.a n : ℤ) = A140390 (n + 1)

end A140390

/-! ## A140390.P10566682650764421278

`∩[A171581(n+1), A215146(n)]`
-/

namespace A140390.P10566682650764421278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171581 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215146 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140390.P10566682650764421278

namespace A140390

/-- `∩[A171581(n+1), A215146(n)]` -/
def P10566682650764421278.Spec : Prop :=
  ∀ n, (P10566682650764421278.a n : ℤ) = A140390 (n + 1)

end A140390

/-! ## A140390.P8082500418455328456

`∩[A173905(n+1), A215146(n)]`
-/

namespace A140390.P8082500418455328456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173905 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215146 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140390.P8082500418455328456

namespace A140390

/-- `∩[A173905(n+1), A215146(n)]` -/
def P8082500418455328456.Spec : Prop :=
  ∀ n, (P8082500418455328456.a n : ℤ) = A140390 (n + 1)

end A140390

/-! ## A140390.P3602178593189872785

`record[A191558(3*7*n+1)]`
-/

namespace A140390.P3602178593189872785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191558 (3 * (7 * n) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140390.P3602178593189872785

namespace A140390

/-- `record[A191558(3*7*n+1)]` -/
def P3602178593189872785.Spec : Prop :=
  ∀ n, P3602178593189872785.a n = A140390 (n + 1)

end A140390

/-!
# A140392: Triples of height (a prime p), base length x and side length y=z of isosceles triangles.

The programs for A140392, there is no canonical definition to state claims against.
-/

/-! ## A140392.P9196819466520044879

`A022998(A370760(n+2))`
-/

namespace A140392.P9196819466520044879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022998 (A370760 (n + 2)).toNat

end

end A140392.P9196819466520044879

/-! ## A140392.P4598862909302360688

`A131534(n)*A370760(n+2)`
-/

namespace A140392.P4598862909302360688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131534 n * A370760 (n + 2)

end

end A140392.P4598862909302360688

/-! ## A140392.P17060864586449847323

`A370760(n+2)*A373126(A370760(n+5))`
-/

namespace A140392.P17060864586449847323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370760 (n + 2) * A373126 (A370760 (n + 5)).toNat

end

end A140392.P17060864586449847323

/-!
# A140397: a(n) = floor(3*phi*n) - 3*floor(phi*n) where phi = (1+sqrt(5))/2.

The programs for A140397, the canonical program `A140397.P5700944154215610043` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140397 has offset 1).

The definition of A140397 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(3*ϕ*(n+1))-3*floor(ϕ*(n+1))` (program `A140397.P5700944154215610043`, by `A140397.P5700944154215610043.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140397.P5700944154215610043

`floor(3*ϕ*(n+1))-3*floor(ϕ*(n+1))`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140397

/-- `floor(3*ϕ*(n+1))-3*floor(ϕ*(n+1))` -/
def P5700944154215610043.Spec : Prop :=
  ∀ n, P5700944154215610043.a n = A140397 (n + 1)

theorem P5700944154215610043.correct : P5700944154215610043.Spec := by
  intro n
  simp only [A140397, Nat.add_sub_cancel]

end A140397

/-! ## A140397.P12329157551480743796

`floor(∑[3*(n+ϕ)])%3`
-/

namespace A140397.P12329157551480743796
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  3 * ((n : ℝ) + Real.goldenRatio)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋ 3

end

end A140397.P12329157551480743796

namespace A140397

/-- `floor(∑[3*(n+ϕ)])%3` -/
def P12329157551480743796.Spec : Prop :=
  ∀ n, P12329157551480743796.a n = A140397 (n + 1)

end A140397

/-! ## A140397.P11815339930575584003

`floor(3*∑[ϕ-A001468(n)])`
-/

namespace A140397.P11815339930575584003
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.goldenRatio - (A001468 n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊3 * (∑ j ∈ Finset.range (n + 1), f1 j)⌋

end

end A140397.P11815339930575584003

namespace A140397

/-- `floor(3*∑[ϕ-A001468(n)])` -/
def P11815339930575584003.Spec : Prop :=
  ∀ n, P11815339930575584003.a n = A140397 (n + 1)

end A140397

/-! ## A140397.P10865414933913406552

`floor((3*n+1)/A024568(n+1))`
-/

namespace A140397.P10865414933913406552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 * n + 1 : ℚ) / (A024568 (n + 1) : ℚ)⌋

end

end A140397.P10865414933913406552

namespace A140397

/-- `floor((3*n+1)/A024568(n+1))` -/
def P10865414933913406552.Spec : Prop :=
  ∀ n, P10865414933913406552.a n = A140397 (n + 1)

end A140397

/-! ## A140397.P14721261346986156771

`A010872(A005206(2*n+n+2))`
-/

namespace A140397.P14721261346986156771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010872 (A005206 (2 * n + (n + 2))).toNat

end

end A140397.P14721261346986156771

namespace A140397

/-- `A010872(A005206(2*n+n+2))` -/
def P14721261346986156771.Spec : Prop :=
  ∀ n, P14721261346986156771.a n = A140397 (n + 1)

end A140397

/-! ## A140397.P7523845178447180235

`A393579(3*(n+1))`
-/

namespace A140397.P7523845178447180235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393579 (3 * (n + 1))

end

end A140397.P7523845178447180235

namespace A140397

/-- `A393579(3*(n+1))` -/
def P7523845178447180235.Spec : Prop :=
  ∀ n, P7523845178447180235.a n = A140397 (n + 1)

end A140397

/-! ## A140397.P15599376748077367672

`A284749(A004956(3*(n+1))+n)`
-/

namespace A140397.P15599376748077367672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284749 (A004956 (3 * (n + 1)) + (n : ℤ)).toNat

end

end A140397.P15599376748077367672

namespace A140397

/-- `A284749(A004956(3*(n+1))+n)` -/
def P15599376748077367672.Spec : Prop :=
  ∀ n, P15599376748077367672.a n = A140397 (n + 1)

end A140397

/-! ## A140397.P9453100011884221958

`A189463(A004919(n+1))`
-/

namespace A140397.P9453100011884221958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189463 (A004919 (n + 1)).toNat

end

end A140397.P9453100011884221958

namespace A140397

/-- `A189463(A004919(n+1))` -/
def P9453100011884221958.Spec : Prop :=
  ∀ n, P9453100011884221958.a n = A140397 (n + 1)

end A140397

/-! ## A140397.P4855881289412221123

`A159917(A004919(n+1))`
-/

namespace A140397.P4855881289412221123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159917 (A004919 (n + 1)).toNat

end

end A140397.P4855881289412221123

namespace A140397

/-- `A159917(A004919(n+1))` -/
def P4855881289412221123.Spec : Prop :=
  ∀ n, P4855881289412221123.a n = A140397 (n + 1)

end A140397

/-! ## A140397.P16178968865936127196

`A010872(A292639(n+1))`
-/

namespace A140397.P16178968865936127196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010872 (A292639 (n + 1)).toNat

end

end A140397.P16178968865936127196

namespace A140397

/-- `A010872(A292639(n+1))` -/
def P16178968865936127196.Spec : Prop :=
  ∀ n, P16178968865936127196.a n = A140397 (n + 1)

end A140397

/-!
# A140398: Numbers n such that A140397(n) = 0.

The programs for A140398, the canonical program `A140398.P5444328004615797917` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140398 has offset 1).

The definition of A140398 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140398.P5444328004615797917

`eq[1, ceil(3*n/ϕ)%3]`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140398

/-- `eq[1, ceil(3*n/ϕ)%3]` -/
def P5444328004615797917.Spec : Prop :=
  ∀ n, (P5444328004615797917.a n : ℤ) = A140398 (n + 1)

theorem P5444328004615797917.correct : P5444328004615797917.Spec := by
  intro n
  simp only [A140398, Nat.add_sub_cancel]

end A140398

/-! ## A140398.P15539317907951953600

`lt[1, ceil(2*ceil(n*3/ϕ)%3/ϕ)%3]`
-/

namespace A140398.P15539317907951953600
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌈2 * ((Int.tmod ⌈(n : ℝ) * (3 / Real.goldenRatio)⌉ 3 : ℝ) / Real.goldenRatio)⌉ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A140398.P15539317907951953600

namespace A140398

/-- `lt[1, ceil(2*ceil(n*3/ϕ)%3/ϕ)%3]` -/
def P15539317907951953600.Spec : Prop :=
  ∀ n, (P15539317907951953600.a n : ℤ) = A140398 (n + 1)

end A140398

/-! ## A140398.P7288884496812647333

`ceil(A190435(1+n)/ϕ)`
-/

namespace A140398.P7288884496812647333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A190435 (1 + n) : ℝ) / Real.goldenRatio⌉

end

end A140398.P7288884496812647333

namespace A140398

/-- `ceil(A190435(1+n)/ϕ)` -/
def P7288884496812647333.Spec : Prop :=
  ∀ n, P7288884496812647333.a n = A140398 (n + 1)

end A140398

/-! ## A140398.P10882025105207178547

`A190432(n+1)-A190435(n+1)`
-/

namespace A140398.P10882025105207178547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190432 (n + 1) - A190435 (n + 1)

end

end A140398.P10882025105207178547

namespace A140398

/-- `A190432(n+1)-A190435(n+1)` -/
def P10882025105207178547.Spec : Prop :=
  ∀ n, P10882025105207178547.a n = A140398 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10882025105207178547.correct : P10882025105207178547.Spec := by
  intro n
  simp only [A140398, Nat.add_sub_cancel, A140398.P10882025105207178547.a, A140398.P5444328004615797917.f1, A140398.P5444328004615797917.f2, A140398.P5444328004615797917.a, A190432, A190432.P422911984236821990.a, A190435, A190435.P4495769777369891294.f1, A190435.P4495769777369891294.a, A184659, A184659.P18094353049432743810.a, A327174, A327174.P2217078710281402132.a, A096270, A096270.P2264202797001532424.f1, A096270.P2264202797001532424.a, A187944, A187944.P13840225638985330360.f2, A187944.P13840225638985330360.f1, A187944.P13840225638985330360.a, A187945, A187945.P5960428020690763838.f1, A187945.P5960428020690763838.f2, A187945.P5960428020690763838.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A140398

/-! ## A140398.P2867227366119015781

`A302253(n+1)%A190435(n+1)`
-/

namespace A140398.P2867227366119015781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A302253 (n + 1)) (A190435 (n + 1))

end

end A140398.P2867227366119015781

namespace A140398

/-- `A302253(n+1)%A190435(n+1)` -/
def P2867227366119015781.Spec : Prop :=
  ∀ n, P2867227366119015781.a n = A140398 (n + 1)

end A140398

/-! ## A140398.P2586513417840712496

`2*A190432(n+1)-A302253(n+1)`
-/

namespace A140398.P2586513417840712496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A190432 (n + 1) - A302253 (n + 1)

end

end A140398.P2586513417840712496

namespace A140398

/-- `2*A190432(n+1)-A302253(n+1)` -/
def P2586513417840712496.Spec : Prop :=
  ∀ n, P2586513417840712496.a n = A140398 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2586513417840712496.correct : P2586513417840712496.Spec := by
  intro n
  simp only [A140398, Nat.add_sub_cancel, A140398.P2586513417840712496.a, A140398.P5444328004615797917.f1, A140398.P5444328004615797917.f2, A140398.P5444328004615797917.a, A190432, A190432.P422911984236821990.a, A302253, A302253.P10939319436702998548.a, A190435, A190435.P4495769777369891294.f1, A190435.P4495769777369891294.a, A184659, A184659.P18094353049432743810.a, A327174, A327174.P2217078710281402132.a, A096270, A096270.P2264202797001532424.f1, A096270.P2264202797001532424.a, A187944, A187944.P13840225638985330360.f2, A187944.P13840225638985330360.f1, A187944.P13840225638985330360.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A140398

/-! ## A140398.P2160423797333143588

`∩[A001950(n+1), A181713(n+1)]`
-/

namespace A140398.P2160423797333143588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001950 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181713 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140398.P2160423797333143588

namespace A140398

/-- `∩[A001950(n+1), A181713(n+1)]` -/
def P2160423797333143588.Spec : Prop :=
  ∀ n, (P2160423797333143588.a n : ℤ) = A140398 (n + 1)

end A140398

/-! ## A140398.P12244952794507952936

`∩[A005653(n+1), A181713(n+1)]`
-/

namespace A140398.P12244952794507952936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005653 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181713 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140398.P12244952794507952936

namespace A140398

/-- `∩[A005653(n+1), A181713(n+1)]` -/
def P12244952794507952936.Spec : Prop :=
  ∀ n, (P12244952794507952936.a n : ℤ) = A140398 (n + 1)

end A140398

/-! ## A140398.P17950030961300099056

`∩[A181713(n+1), A188016(n+1)]`
-/

namespace A140398.P17950030961300099056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181713 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188016 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140398.P17950030961300099056

namespace A140398

/-- `∩[A181713(n+1), A188016(n+1)]` -/
def P17950030961300099056.Spec : Prop :=
  ∀ n, (P17950030961300099056.a n : ℤ) = A140398 (n + 1)

end A140398

/-! ## A140398.P4427532064607005632

`∩[A181713(n+1), A188036(n+1)]`
-/

namespace A140398.P4427532064607005632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181713 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188036 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140398.P4427532064607005632

namespace A140398

/-- `∩[A181713(n+1), A188036(n+1)]` -/
def P4427532064607005632.Spec : Prop :=
  ∀ n, (P4427532064607005632.a n : ℤ) = A140398 (n + 1)

end A140398

/-! ## A140398.P7390214526162199194

`∩[A181713(n+1), A188468(n+1)]`
-/

namespace A140398.P7390214526162199194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181713 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140398.P7390214526162199194

namespace A140398

/-- `∩[A181713(n+1), A188468(n+1)]` -/
def P7390214526162199194.Spec : Prop :=
  ∀ n, (P7390214526162199194.a n : ℤ) = A140398 (n + 1)

end A140398

/-! ## A140398.P16112308292393866352

`∩[A181713(n+1), A327203(n+1)]`
-/

namespace A140398.P16112308292393866352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181713 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327203 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140398.P16112308292393866352

namespace A140398

/-- `∩[A181713(n+1), A327203(n+1)]` -/
def P16112308292393866352.Spec : Prop :=
  ∀ n, (P16112308292393866352.a n : ℤ) = A140398 (n + 1)

end A140398

/-! ## A140398.P6967578584035439945

`∩[A003258(n+1), A181713(n+1)]`
-/

namespace A140398.P6967578584035439945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003258 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181713 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140398.P6967578584035439945

namespace A140398

/-- `∩[A003258(n+1), A181713(n+1)]` -/
def P6967578584035439945.Spec : Prop :=
  ∀ n, (P6967578584035439945.a n : ℤ) = A140398 (n + 1)

end A140398

/-! ## A140398.P3183547940301184979

`∩[A022342(n+1), A181713(n+1)]`
-/

namespace A140398.P3183547940301184979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022342 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181713 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140398.P3183547940301184979

namespace A140398

/-- `∩[A022342(n+1), A181713(n+1)]` -/
def P3183547940301184979.Spec : Prop :=
  ∀ n, (P3183547940301184979.a n : ℤ) = A140398 (n + 1)

end A140398

/-! ## A140398.P14678930668969052146

`A005206(A190435(n+1))`
-/

namespace A140398.P14678930668969052146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005206 (A190435 (n + 1)).toNat

end

end A140398.P14678930668969052146

namespace A140398

/-- `A005206(A190435(n+1))` -/
def P14678930668969052146.Spec : Prop :=
  ∀ n, P14678930668969052146.a n = A140398 (n + 1)

end A140398

/-! ## A140398.P13652623981592991262

`filter[A181713(n+1), A005614(#)]`
-/

namespace A140398.P13652623981592991262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181713 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005614 (f1 j).toNat = 1) n)

end

end A140398.P13652623981592991262

namespace A140398

/-- `filter[A181713(n+1), A005614(#)]` -/
def P13652623981592991262.Spec : Prop :=
  ∀ n, P13652623981592991262.a n = A140398 (n + 1)

end A140398

/-! ## A140398.P17557925777355837262

`filter[A181713(n+2), A131309(#)]`
-/

namespace A140398.P17557925777355837262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181713 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A131309 (f1 j).toNat = 1) n)

end

end A140398.P17557925777355837262

namespace A140398

/-- `filter[A181713(n+2), A131309(#)]` -/
def P17557925777355837262.Spec : Prop :=
  ∀ n, P17557925777355837262.a n = A140398 (n + 1)

end A140398

/-! ## A140398.P10488708603365926499

`eq[0, A140397(n+1)]+1`
-/

namespace A140398.P10488708603365926499
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140397 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A140398.P10488708603365926499

namespace A140398

/-- `eq[0, A140397(n+1)]+1` -/
def P10488708603365926499.Spec : Prop :=
  ∀ n, (P10488708603365926499.a n : ℤ) = A140398 (n + 1)

end A140398

/-! ## A140398.P14649139363983311896

`lt[A140397(1+n), 1]+1`
-/

namespace A140398.P14649139363983311896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140397 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A140398.P14649139363983311896

namespace A140398

/-- `lt[A140397(1+n), 1]+1` -/
def P14649139363983311896.Spec : Prop :=
  ∀ n, (P14649139363983311896.a n : ℤ) = A140398 (n + 1)

end A140398

/-! ## A140398.P2900403646536440930

`lt[2, A024569(n+1)]+1`
-/

namespace A140398.P2900403646536440930
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024569 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A140398.P2900403646536440930

namespace A140398

/-- `lt[2, A024569(n+1)]+1` -/
def P2900403646536440930.Spec : Prop :=
  ∀ n, (P2900403646536440930.a n : ℤ) = A140398 (n + 1)

end A140398

/-!
# A140399: Numbers n such that A140397(n) = 1.

The programs for A140399, the canonical program `A140399.P12379699031545914695` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140399 has offset 1).

The definition of A140399 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140399.P12379699031545914695

`eq[1, floor(3*n/ϕ)%3]`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140399

/-- `eq[1, floor(3*n/ϕ)%3]` -/
def P12379699031545914695.Spec : Prop :=
  ∀ n, (P12379699031545914695.a n : ℤ) = A140399 (n + 1)

theorem P12379699031545914695.correct : P12379699031545914695.Spec := by
  intro n
  simp only [A140399, Nat.add_sub_cancel]

end A140399

/-! ## A140399.P11155345803429229616

`lt[1, ceil(3*n/ϕ)%3]`
-/

namespace A140399.P11155345803429229616
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌈3 * ((n : ℝ) / Real.goldenRatio)⌉ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A140399.P11155345803429229616

namespace A140399

/-- `lt[1, ceil(3*n/ϕ)%3]` -/
def P11155345803429229616.Spec : Prop :=
  ∀ n, (P11155345803429229616.a n : ℤ) = A140399 (n + 1)

end A140399

/-! ## A140399.P6490280857126067101

`eq[1, A140397(1+n)]+1`
-/

namespace A140399.P6490280857126067101
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140397 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A140399.P6490280857126067101

namespace A140399

/-- `eq[1, A140397(1+n)]+1` -/
def P6490280857126067101.Spec : Prop :=
  ∀ n, (P6490280857126067101.a n : ℤ) = A140399 (n + 1)

end A140399

/-! ## A140399.P547734338157559140

`eq[0, abs(a(A140397(n)))]` with `a(0)=1, a(1)=0`
-/

namespace A140399.P547734338157559140
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f2 =>
  f2 (A140397 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A140399.P547734338157559140

namespace A140399

/-- `eq[0, abs(a(A140397(n)))]` -/
def P547734338157559140.Spec : Prop :=
  ∀ n, (P547734338157559140.a n : ℤ) = A140399 (n + 1)

end A140399

/-! ## A140399.P16340818636893773723

`eq[1, A000032(a(A140397(n)))]` with `a(0)=0, a(1)=1`
-/

namespace A140399.P16340818636893773723
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  A000032 (f2 (A140397 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A140399.P16340818636893773723

namespace A140399

/-- `eq[1, A000032(a(A140397(n)))]` -/
def P16340818636893773723.Spec : Prop :=
  ∀ n, (P16340818636893773723.a n : ℤ) = A140399 (n + 1)

end A140399

/-! ## A140399.P7432716266678356923

`eq[1, A000045(a(A140397(n)))]` with `a(0)=0, a(1)=1`
-/

namespace A140399.P7432716266678356923
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  A000045 (f2 (A140397 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A140399.P7432716266678356923

namespace A140399

/-- `eq[1, A000045(a(A140397(n)))]` -/
def P7432716266678356923.Spec : Prop :=
  ∀ n, (P7432716266678356923.a n : ℤ) = A140399 (n + 1)

end A140399

/-! ## A140399.P6064873907327158091

`eq[1, A000203(a(A140397(n)))]` with `a(0)=2, a(1)=1`
-/

namespace A140399.P6064873907327158091
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n f2 =>
  A000203 (f2 (A140397 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A140399.P6064873907327158091

namespace A140399

/-- `eq[1, A000203(a(A140397(n)))]` -/
def P6064873907327158091.Spec : Prop :=
  ∀ n, (P6064873907327158091.a n : ℤ) = A140399 (n + 1)

end A140399

/-! ## A140399.P1315614835953801071

`eq[1, A018252(a(A140397(n)))]` with `a(0)=2, a(1)=1, a(2)=2`
-/

namespace A140399.P1315614835953801071
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 1, 2] fun n f2 =>
  A018252 (f2 (A140397 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A140399.P1315614835953801071

namespace A140399

/-- `eq[1, A018252(a(A140397(n)))]` -/
def P1315614835953801071.Spec : Prop :=
  ∀ n, (P1315614835953801071.a n : ℤ) = A140399 (n + 1)

end A140399

/-! ## A140399.P14656708875534645073

`lt[4, A004956(3*n)%3+3]`
-/

namespace A140399.P14656708875534645073
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004956 (3 * n)) 3 + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A140399.P14656708875534645073

namespace A140399

/-- `lt[4, A004956(3*n)%3+3]` -/
def P14656708875534645073.Spec : Prop :=
  ∀ n, (P14656708875534645073.a n : ℤ) = A140399 (n + 1)

end A140399

/-! ## A140399.P5142831200949631608

`eq[1, A001950(3*(n+1))%3]+1`
-/

namespace A140399.P5142831200949631608
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001950 (3 * (n + 1))) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A140399.P5142831200949631608

namespace A140399

/-- `eq[1, A001950(3*(n+1))%3]+1` -/
def P5142831200949631608.Spec : Prop :=
  ∀ n, (P5142831200949631608.a n : ℤ) = A140399 (n + 1)

end A140399

/-! ## A140399.P8268042870528634417

`lt[A022342(3*(n+1))%3, 1]+1`
-/

namespace A140399.P8268042870528634417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A022342 (3 * (n + 1))) 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A140399.P8268042870528634417

namespace A140399

/-- `lt[A022342(3*(n+1))%3, 1]+1` -/
def P8268042870528634417.Spec : Prop :=
  ∀ n, (P8268042870528634417.a n : ℤ) = A140399 (n + 1)

end A140399

/-! ## A140399.P9867362908442366453

`eq[1, A003849(A004919(n))]`
-/

namespace A140399.P9867362908442366453
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003849 (A004919 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A140399.P9867362908442366453

namespace A140399

/-- `eq[1, A003849(A004919(n))]` -/
def P9867362908442366453.Spec : Prop :=
  ∀ n, (P9867362908442366453.a n : ℤ) = A140399 (n + 1)

end A140399

